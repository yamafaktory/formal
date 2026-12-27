//! What formal says about an invariant that stays open.

use std::{
    thread,
    time::{
        Duration,
        Instant,
    },
};

use formal_core::lean_spec::{
    Breaking,
    Broken,
    LeanSpec,
    Refutation,
};
use formal_lean::lanes::in_parallel;

use super::{
    Session,
    induct::NotInductive,
    learn::{
        LEARNING_BUDGET,
        Learning,
        Symbolic,
        learning,
        search_beside_learning,
        survived,
    },
    memory::{
        remembered,
        unsettled,
        versioned,
    },
    walk::walked_in_full,
};
use crate::{
    cache::ProofCache,
    checker::{
        Checker,
        Outcome,
        Verifier,
    },
};

const BREAKING_BUDGET: Duration = Duration::from_secs(30);

pub(super) struct Settling {
    pub(super) proved: Vec<Outcome>,
    pub(super) refuted: Vec<Refutation>,
    pub(super) learned: Vec<String>,
    pub(super) symbolic: Vec<Symbolic>,
    pub(super) breaking: Vec<NotInductive>,
    pub(super) ruled_out: Vec<String>,
}

/// What breaks each invariant in `open`, from the cache or from the native program and Lean.
fn breaking<V: Verifier>(
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    spec: &LeanSpec,
    invariants: &[&str],
    open: &[&str],
    until: Instant,
) -> Vec<(String, Breaking)> {
    if open.is_empty() {
        return Vec::new();
    }
    let asked = format!("{} / {}", invariants.join(" "), open.join(" "));
    let key = versioned(spec, "breaking", &asked);
    let until = until.max(Instant::now() + BREAKING_BUDGET);
    remembered(cache, &key, || {
        checker.breaking(spec, invariants, open, until)
    })
}

impl Session {
    /// Each invariant in `waiting` whose drawn step starts at a state that Lean proves another of
    /// `standing` excludes.
    pub(super) fn ruled_out<V: Verifier>(
        &self,
        checker: &Checker<'_, V>,
        cache: &ProofCache,
        spec: &LeanSpec,
        standing: &[&str],
        waiting: &[&str],
    ) -> Vec<String> {
        waiting
            .iter()
            .filter_map(|name| {
                let id = spec.always(name);
                let drawn = self.not_inductive.iter().find(|step| step.id == id)?;
                let others: Vec<&str> = standing
                    .iter()
                    .copied()
                    .filter(|other| other != name)
                    .collect();
                let asked = format!("{} / {}", others.join(" "), drawn.state);
                let key = versioned(spec, "ruled out", &asked);
                remembered(cache, &key, || {
                    checker.ruled_out(spec, &others, &drawn.state)
                })
                .then_some(id)
            })
            .collect()
    }

    pub(super) fn settle<'n, V: Verifier>(
        &self,
        checker: &Checker<'_, V>,
        cache: &ProofCache,
        spec: &LeanSpec,
        candidates: &[&'n str],
        open: &[&'n str],
    ) -> Settling {
        let (explored, unexplored): (Vec<&str>, Vec<&str>) = open
            .iter()
            .partition(|name| walked_in_full(&self.bounded, &self.stopped, &spec.always(name)));
        let (refuted, guessed, waited) =
            search_beside_learning(checker, cache, spec, &unexplored, candidates, open);
        let stands = |names: &[&'n str]| -> Vec<&'n str> {
            let stands = |name: &&str| refuted.iter().all(|(broken, _)| broken != name);
            names.iter().copied().filter(stands).collect()
        };
        let standing = stands(candidates);
        let Learning {
            proved,
            learned,
            waiting,
            until,
            skipped,
        } = if refuted.is_empty() {
            Learning {
                until: guessed.until + waited,
                ..guessed
            }
        } else {
            checker.resume_learning();
            learning(
                checker,
                cache,
                spec,
                &standing,
                &stands(open),
                LEARNING_BUDGET,
                checker.verifier().lanes(),
            )
        };
        for key in &skipped {
            unsettled(cache, key);
        }
        let (found, symbolic) = thread::scope(|scope| {
            let found = scope.spawn(|| breaking(checker, cache, spec, &standing, &waiting, until));
            let bounded: Vec<&str> = waiting
                .iter()
                .copied()
                .filter(|name| !explored.contains(name))
                .collect();
            let symbolic: Vec<Symbolic> = in_parallel(
                &bounded,
                checker.verifier().lanes().saturating_sub(1),
                |name| survived(checker, cache, spec, name, until),
            )
            .into_iter()
            .flatten()
            .collect();
            let found = found
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            (found, symbolic)
        });
        let mut runs: Vec<(String, Broken)> = refuted
            .into_iter()
            .map(|(name, found)| (name.to_string(), found))
            .collect();
        let mut steps = Vec::new();
        for (name, found) in found {
            match found {
                Breaking::Run(found) => runs.push((name, found)),
                Breaking::Step(found) => steps.push(NotInductive {
                    id: spec.always(&name),
                    state: found.state,
                    action: found.action,
                    next: found.next,
                }),
            }
        }
        let standing: Vec<&str> = standing
            .into_iter()
            .filter(|name| runs.iter().all(|(broken, _)| broken != name))
            .collect();
        let ruled_out = self.ruled_out(checker, cache, spec, &standing, &waiting);
        let refuted: Vec<Refutation> = runs
            .into_iter()
            .map(|(name, found)| Refutation {
                id: spec.always(&name),
                counterexample: vec![format!("actions := {}", found.trace)],
                issue: "Lean proves that the invariant does not hold after these actions"
                    .to_string(),
            })
            .collect();
        let symbolic = symbolic
            .into_iter()
            .filter(|bound| refuted.iter().all(|found| found.id != bound.id))
            .collect();
        Settling {
            proved,
            refuted,
            learned,
            symbolic,
            breaking: steps,
            ruled_out,
        }
    }
}
