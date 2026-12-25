//! The proofs about a machine: by induction, from its states and for a few actions.

use std::{
    sync::PoisonError,
    time::Duration,
};

use formal_core::{
    lean_spec::{
        Broken,
        Helped,
        InductiveProof,
        LeanSpec,
        Ranking,
        Search,
        read_finite,
        read_helped,
        read_ranking,
        remembering,
    },
    lean_text::blank_comments,
};
use formal_lean::verifier::LeanResult;

use super::{
    Checker,
    outcome::{
        Outcome,
        Settled,
        answered,
        refused,
    },
    recover::AUTO_TACTIC_TIMEOUT,
    verifier::Verifier,
};

/// The goals the memory of `formal_first` keeps, the latest ones.
pub const MEMORY_GOALS: usize = 2000;

pub(crate) const FINITE_SIZES: [u32; 2] = [2, 4];

pub(super) const FINITE_TIMEOUT: Duration = Duration::from_secs(10);

const INVARIANT_TIMEOUT: Duration = Duration::from_secs(6);

const SYMBOLIC_STEPS: u32 = 3;

const SYMBOLIC_TIMEOUT: Duration = Duration::from_secs(10);

/// The proof by induction of the properties `ids`, and the spec it follows.
#[derive(Clone, Debug)]
pub struct Together<'a> {
    /// The spec the proof follows.
    pub spec: &'a LeanSpec,
    /// The properties the proof proves.
    pub ids: Vec<String>,
    /// The proof.
    pub proof: InductiveProof,
    /// How long Lean may take, when that is less than the invariants get.
    pub limit: Option<Duration>,
}

impl Together<'_> {
    fn ids(&self) -> Vec<&str> {
        self.ids.iter().map(String::as_str).collect()
    }
}

/// The proof by induction of the `.always` of each of `invariants`.
#[must_use]
pub fn inductive_together<'a>(spec: &'a LeanSpec, invariants: &[&str]) -> Together<'a> {
    Together {
        spec,
        ids: invariants.iter().map(|name| spec.always(name)).collect(),
        proof: spec.inductive_proof(invariants, invariants.len()),
        limit: None,
    }
}

fn unbroken(search: &Search, end: u32, result: &LeanResult) -> Vec<String> {
    let broken: Vec<u32> = result
        .errors
        .iter()
        .filter_map(|error| error.position().0)
        .collect();
    let next = |at: usize| search.lines.get(at + 1).map_or(end, |(_, line)| *line);
    search
        .lines
        .iter()
        .enumerate()
        .filter(|(at, (_, start))| !broken.iter().any(|line| line >= start && *line < next(*at)))
        .map(|(_, (name, _))| name.clone())
        .collect()
}

fn induction_timeout(invariants: usize) -> Duration {
    AUTO_TACTIC_TIMEOUT + INVARIANT_TIMEOUT * u32::try_from(invariants).unwrap_or(u32::MAX)
}

impl<V: Verifier> Checker<'_, V> {
    /// Start from the branch `formal_first` took on each goal in an earlier run.
    pub fn recall(&self, memory: Vec<(u64, usize)>) {
        *self.memory.lock().unwrap_or_else(PoisonError::into_inner) = memory;
    }

    /// The branch `formal_first` took on each goal, the latest last, at most [`MEMORY_GOALS`].
    #[must_use]
    pub fn memory(&self) -> Vec<(u64, usize)> {
        let memory = self.memory.lock().unwrap_or_else(PoisonError::into_inner);
        memory[memory.len().saturating_sub(MEMORY_GOALS)..].to_vec()
    }

    pub(super) fn closing(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        let table: Vec<String> = self
            .memory()
            .iter()
            .map(|(key, branch)| format!("{key}:{branch}"))
            .collect();
        let result = self
            .verifier
            .verify(&remembering(lean_code, &table.join(",")), timeout);
        let mut memory = self.memory.lock().unwrap_or_else(PoisonError::into_inner);
        for line in result.printed() {
            let Some((key, branch)) = line
                .strip_prefix("formal_first ")
                .and_then(|taken| taken.split_once(':'))
            else {
                continue;
            };
            let (Ok(key), Ok(branch)) = (key.parse(), branch.trim_end().parse()) else {
                continue;
            };
            memory.retain(|(known, _)| *known != key);
            memory.push((key, branch));
        }
        result
    }

    /// The states that `file` lists under `id`, when the machine has at most
    /// [`formal_core::lean_spec::RANKED_STATES`] of them. For a liveness property they carry ranks,
    /// and there are none when a loop that avoids the goal meets each of its fairness conditions.
    #[must_use]
    pub fn ranking(&self, file: &str, id: &str, limit: Duration) -> Settled<Option<Ranking>> {
        let result = self.verifier.verify(file, Some(limit));
        let printed = result.printed();
        let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
        Settled {
            by_lean: result.success || answered(&result),
            found: read_ranking(id, &printed),
        }
    }

    /// What the search of `file` guesses for `id`: who brings a waiting thread closer to its goal,
    /// and how far away the goal is.
    #[must_use]
    pub fn helped(&self, file: &str, id: &str, limit: Duration) -> Settled<Option<Helped>> {
        let result = self.verifier.verify(file, Some(limit));
        let printed = result.printed();
        let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
        Settled {
            by_lean: result.success || answered(&result),
            found: read_helped(id, &printed),
        }
    }

    /// Whether Lean proves within `limit` that the property in `file` does not hold.
    #[must_use]
    pub fn unserved(&self, file: &str, limit: Duration) -> Settled<bool> {
        let result = self.verifier.verify(file, Some(limit));
        Settled {
            by_lean: result.success || answered(&result),
            found: result.success,
        }
    }

    /// How many actions, whatever their arguments, the invariant `name` provably survives.
    #[must_use]
    pub fn symbolic(&self, spec: &LeanSpec, name: &str) -> Settled<u32> {
        let layered = self.layered(spec, name);
        if layered.found > SYMBOLIC_STEPS {
            return layered;
        }
        let unrolled = self.unrolled(spec, name);
        Settled {
            found: layered.found.max(unrolled.found),
            by_lean: layered.by_lean && unrolled.by_lean,
        }
    }

    pub(crate) fn unrolled(&self, spec: &LeanSpec, name: &str) -> Settled<u32> {
        let mut survived = 0;
        for steps in 0..=SYMBOLIC_STEPS {
            let result = self.closing(&spec.symbolic(name, steps), Some(SYMBOLIC_TIMEOUT));
            if !result.success {
                return Settled {
                    found: survived,
                    by_lean: answered(&result),
                };
            }
            survived = steps;
        }
        Settled {
            found: survived,
            by_lean: true,
        }
    }

    /// The invariants that a step keeps together, after dropping those Lean rejects.
    #[must_use]
    pub fn kept<'s>(
        &self,
        spec: &LeanSpec,
        invariants: &[&str],
        together: &dyn Fn(&[&str]) -> Option<Together<'s>>,
    ) -> Settled<Vec<String>> {
        let mut kept: Vec<String> = invariants.iter().map(ToString::to_string).collect();
        let mut starting = true;
        while !kept.is_empty() {
            if self.learning_stopped() {
                return Settled {
                    found: Vec::new(),
                    by_lean: false,
                };
            }
            let names: Vec<&str> = kept.iter().map(String::as_str).collect();
            let (search, end, result) = if let Some(proof) =
                (!starting).then(|| together(&names)).flatten()
            {
                self.confirming(&names, proof)
            } else {
                let search = if starting {
                    spec.starts(&names)
                } else {
                    spec.steps(&names)
                };
                let result = self.closing(&search.lean_code, Some(induction_timeout(names.len())));
                (search, u32::MAX, result)
            };
            let still = unbroken(&search, end, &result);
            if still.len() == kept.len() && !result.success {
                return Settled {
                    found: Vec::new(),
                    by_lean: answered(&result),
                };
            }
            if still.len() == kept.len() && !starting {
                break;
            }
            kept = still;
            starting = false;
        }
        Settled {
            found: kept,
            by_lean: true,
        }
    }

    fn confirming(&self, names: &[&str], proof: Together) -> (Search, u32, LeanResult) {
        let (code, result) = self.together(&proof);
        if result.success {
            self.kept_runs
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .insert(code, result.clone());
        }
        let lines = names
            .iter()
            .map(ToString::to_string)
            .zip(proof.proof.starts)
            .collect();
        let search = Search {
            lean_code: proof.proof.lean_code,
            lines,
        };
        (search, proof.proof.results, result)
    }

    /// The trace that Lean proves the invariant `name` breaks on. Nothing, and not by Lean, when
    /// `stop` ends the search.
    #[must_use]
    pub fn broken(
        &self,
        spec: &LeanSpec,
        name: &str,
        stop: &dyn Fn() -> bool,
    ) -> Settled<Option<Broken>> {
        let mut by_lean = true;
        for size in FINITE_SIZES {
            let Some(search) = spec.finite(name, size) else {
                break;
            };
            if stop() {
                by_lean = false;
                break;
            }
            let result = self
                .verifier
                .verify_until(&search, Some(FINITE_TIMEOUT), stop);
            let printed = result.printed();
            let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
            let read = read_finite(name, &printed);
            by_lean &= read.is_some() || answered(&result);
            let Some(Some(broken)) = read else {
                continue;
            };
            let proof = spec.refuted_by(name, &broken);
            let proved = self.verifier.verify(&proof, Some(FINITE_TIMEOUT));
            if proved.success {
                return Settled {
                    found: Some(broken),
                    by_lean: true,
                };
            }
            by_lean &= answered(&proved);
        }
        Settled {
            found: None,
            by_lean,
        }
    }

    /// Whether Lean proves that one of `invariants` does not hold in `state`.
    pub(crate) fn ruled_out(
        &self,
        spec: &LeanSpec,
        invariants: &[&str],
        state: &str,
    ) -> Settled<bool> {
        let Some(file) = spec.ruled_out(invariants, state) else {
            return Settled {
                found: false,
                by_lean: true,
            };
        };
        let proved = self.verifier.verify(&file, Some(FINITE_TIMEOUT));
        Settled {
            found: proved.success,
            by_lean: proved.success || answered(&proved),
        }
    }

    /// Check one proof that proves each property in `ids`.
    #[must_use]
    pub fn prove_together(&self, together: &Together) -> Vec<Outcome> {
        let (_, result) = self.together(together);
        together
            .ids()
            .into_iter()
            .map(|id| self.to_outcome(id, &together.proof.lean_code, &result, true))
            .collect()
    }

    fn together(&self, together: &Together) -> (String, LeanResult) {
        let proof = &together.proof.lean_code;
        let from = together.proof.starts.len();
        let composed = together
            .spec
            .compose_all(&together.ids(), &blank_comments(proof));
        let kept = self
            .kept_runs
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .remove(&composed.lean_code);
        let result = refused(proof).or(kept).unwrap_or_else(|| {
            self.closing(
                &composed.lean_code,
                Some(together.limit.unwrap_or_else(|| induction_timeout(from))),
            )
            .map_lines(|line| composed.proof_line(line))
        });
        (composed.lean_code, result)
    }
}
