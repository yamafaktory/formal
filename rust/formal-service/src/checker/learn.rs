//! The facts formal learns to prove an invariant.

use std::{
    sync::{
        PoisonError,
        atomic::{
            AtomicBool,
            Ordering,
        },
        mpsc,
    },
    thread,
    time::{
        Duration,
        Instant,
    },
};

use formal_core::lean_spec::{
    Breaking,
    Clauses,
    InductiveProof,
    LeanSpec,
    read_breaking,
    read_learned,
};

use super::{
    Checker,
    machine::{
        FINITE_TIMEOUT,
        Together,
    },
    outcome::{
        Settled,
        answered,
    },
    verifier::Verifier,
};

const LEARN_SIZE: u32 = 3;

const CHOOSE_SIZES: [u32; 2] = [2, 3];

/// The same, for [`Clauses::Equal`].
const DEEP_SIZES: [u32; 2] = [3, 4];

const LEARN_TIMEOUT: Duration = Duration::from_mins(1);

#[derive(Debug)]
pub(super) struct Assumed {
    facts: Settled<Vec<String>>,
    tried_again: bool,
}

/// The proof by induction of the `.always` of each of `invariants`, with the definitions of
/// the clauses `learned` in it.
#[must_use]
pub fn learned_together<'a>(
    spec: &'a LeanSpec,
    invariants: &[&str],
    learned: &[String],
) -> Option<Together<'a>> {
    let (extended, definitions) = spec.with_learned(learned)?;
    let names = learned_names(&extended, invariants, learned);
    let proof = extended.inductive_proof(&names, invariants.len());
    let shift = u32::try_from(definitions.lines().count() + 1).unwrap_or(u32::MAX);
    Some(Together {
        spec,
        ids: invariants.iter().map(|name| spec.always(name)).collect(),
        proof: InductiveProof {
            lean_code: proof
                .lean_code
                .replacen("\n\n", &format!("\n\n{definitions}\n\n"), 1),
            starts: proof
                .starts
                .iter()
                .map(|at| at.saturating_add(shift))
                .collect(),
            results: proof.results.saturating_add(shift),
        },
        limit: None,
    })
}

fn learned_names<'a>(
    extended: &'a LeanSpec,
    invariants: &[&'a str],
    learned: &[String],
) -> Vec<&'a str> {
    let every = extended.invariants();
    let from = every.len() - learned.len();
    invariants
        .iter()
        .copied()
        .chain(every.into_iter().skip(from))
        .collect()
}

impl<V: Verifier> Checker<'_, V> {
    /// Stop any learning in progress at its next stage, and any learning after it.
    pub(crate) fn stop_learning(&self) {
        self.stopped.store(true, Ordering::Relaxed);
    }

    /// Let learning run again.
    pub(crate) fn resume_learning(&self) {
        self.stopped.store(false, Ordering::Relaxed);
    }

    /// Whether learning was stopped.
    pub(crate) fn learning_stopped(&self) -> bool {
        self.stopped.load(Ordering::Relaxed)
    }

    /// What breaks each invariant in `open`: a run, or a step from a state close to a reachable one
    /// where all of `invariants` hold. Lean proves each of them. Nothing when the machine does not
    /// run as a native program.
    pub(crate) fn breaking(
        &self,
        spec: &LeanSpec,
        invariants: &[&str],
        open: &[&str],
        until: Instant,
    ) -> Settled<Vec<(String, Breaking)>> {
        let input = format!("breaking {LEARN_SIZE}\n{}\n", open.join("\n"));
        let late = || Instant::now() > until;
        let run = |program: Option<String>| {
            (!late()).then_some(())?;
            self.verifier
                .compute(&program?, &input, LEARN_TIMEOUT, &late)
        };
        let ran = run(spec.program(invariants, Clauses::Plain))
            .or_else(|| run(spec.wider_program(invariants)));
        let mut by_lean = ran
            .as_ref()
            .map_or_else(|| !late(), |ran| ran.code == Some(0));
        let mut found: Vec<(String, Breaking)> = Vec::new();
        for (name, breaking) in ran.map_or_else(Vec::new, |ran| read_breaking(&ran.stdout)) {
            if found.iter().any(|(known, _)| *known == name) {
                continue;
            }
            let proof = match &breaking {
                Breaking::Run(broken) => Some(spec.refuted_by(&name, broken)),
                Breaking::Step(step) => spec.broken_by(invariants, &name, step),
            };
            let Some(proof) = proof else {
                continue;
            };
            if late() {
                by_lean = false;
                break;
            }
            let proved = self.verifier.verify(&proof, Some(FINITE_TIMEOUT));
            by_lean &= proved.success || answered(&proved);
            if proved.success {
                found.push((name, breaking));
            }
        }
        Settled { found, by_lean }
    }

    fn ask(&self, file: Option<String>) -> Settled<Vec<String>> {
        let Some(file) = file else {
            return Settled {
                found: Vec::new(),
                by_lean: true,
            };
        };
        let result = self.verifier.verify(&file, Some(LEARN_TIMEOUT));
        let printed = result.printed();
        let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
        let found = read_learned(&printed);
        let by_lean = !found.is_empty() || result.success || answered(&result);
        Settled { found, by_lean }
    }

    pub(super) fn layered(&self, spec: &LeanSpec, name: &str) -> Settled<u32> {
        let levels = self.ask(spec.levels(name, LEARN_SIZE));
        let mut by_lean = levels.by_lean;
        let mut deepest = 0;
        for size in CHOOSE_SIZES {
            let Some(clauses) = levels.found.first() else {
                break;
            };
            let found = self.ask(spec.layering(name, clauses, size));
            by_lean &= found.by_lean;
            let layers: Vec<Vec<String>> = found
                .found
                .iter()
                .map(|layer| layer.split(';').skip(1).map(str::to_string).collect())
                .collect();
            let steps = u32::try_from(layers.len())
                .unwrap_or_default()
                .saturating_sub(1);
            if steps <= deepest {
                continue;
            }
            let Some(proof) = spec.layered(name, &layers) else {
                continue;
            };
            let result = self.closing(&proof, Some(LEARN_TIMEOUT));
            if result.success {
                deepest = steps;
                break;
            }
            by_lean &= answered(&result);
        }
        Settled {
            found: deepest,
            by_lean,
        }
    }

    fn held(
        &self,
        spec: &LeanSpec,
        invariants: &[&str],
        chosen: &[String],
        by_lean: &mut bool,
    ) -> Result<Settled<Vec<String>>, Vec<String>> {
        let Some((extended, _)) = spec.with_learned(chosen) else {
            return Err(Vec::new());
        };
        let names = learned_names(&extended, invariants, chosen);
        let together = |left: &[&str]| {
            if !invariants.iter().all(|name| left.contains(name)) {
                return None;
            }
            let clauses: Vec<String> = names
                .iter()
                .skip(invariants.len())
                .zip(chosen)
                .filter(|(name, _)| left.contains(name))
                .map(|(_, clause)| clause.clone())
                .collect();
            learned_together(spec, invariants, &clauses)
        };
        let kept = self.kept(&extended, &names, &together);
        *by_lean &= kept.by_lean;
        let holds = |name: &&str| kept.found.iter().any(|known| known == name);
        let found = names
            .iter()
            .skip(invariants.len())
            .zip(chosen)
            .filter(|(name, _)| holds(name))
            .map(|(_, clause)| clause.clone())
            .collect();
        if invariants.iter().all(holds) {
            Ok(Settled {
                found,
                by_lean: true,
            })
        } else {
            Err(found)
        }
    }

    /// The invariants formal learned that Lean proves together with `invariants`.
    #[must_use]
    pub fn learned(
        &self,
        spec: &LeanSpec,
        invariants: &[&str],
        kind: Clauses,
    ) -> Settled<Vec<String>> {
        let key = format!("{}\n{}", invariants.join(" "), spec.key_source());
        let known = self
            .assumed
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .get(&key)
            .filter(|known| known.facts.by_lean || known.tried_again)
            .map(|known| known.facts.clone());
        if self.learning_stopped() {
            return Settled {
                found: Vec::new(),
                by_lean: false,
            };
        }
        let early = known
            .is_none()
            .then(|| spec.program(&learned_names(spec, invariants, &[]), kind))
            .flatten();
        let widen = kind == Clauses::Plain && !self.widened.swap(true, Ordering::Relaxed);
        let abandoned = AtomicBool::new(false);
        let proved = AtomicBool::new(false);
        thread::scope(|scope| {
            if let Some(program) = &early {
                scope.spawn(|| {
                    let stop = || abandoned.load(Ordering::Relaxed) || self.learning_stopped();
                    self.verifier.prepare(program, LEARN_TIMEOUT, &stop);
                });
            }
            let (handoff, waiting) = mpsc::channel::<String>();
            if widen {
                let proved = &proved;
                scope.spawn(move || {
                    let stop = || proved.load(Ordering::Relaxed) || self.learning_stopped();
                    for program in waiting {
                        self.verifier.prepare(&program, LEARN_TIMEOUT, &stop);
                    }
                });
            }
            let settled = self.learning(spec, invariants, kind, known, key, &|program, wide| {
                if program != early.as_deref() {
                    abandoned.store(true, Ordering::Relaxed);
                }
                if let Some(wide) = wide.filter(|_| widen) {
                    let _ = handoff.send(wide);
                }
            });
            abandoned.store(true, Ordering::Relaxed);
            proved.store(!settled.found.is_empty(), Ordering::Relaxed);
            settled
        })
    }

    fn learning(
        &self,
        spec: &LeanSpec,
        invariants: &[&str],
        kind: Clauses,
        known: Option<Settled<Vec<String>>>,
        key: String,
        chosen: &dyn Fn(Option<&str>, Option<String>),
    ) -> Settled<Vec<String>> {
        let none = |by_lean| Settled {
            found: Vec::new(),
            by_lean,
        };
        let mut by_lean = true;
        let assumed = if let Some(assumed) = known {
            by_lean &= assumed.by_lean;
            assumed.found
        } else {
            let history = self.ask(spec.history());
            by_lean &= history.by_lean;
            match self.held(spec, invariants, &history.found, &mut by_lean) {
                Ok(proved) => return proved,
                Err(assumed) => {
                    if !self.learning_stopped() {
                        let mut known = self.assumed.lock().unwrap_or_else(PoisonError::into_inner);
                        let tried_again = known.contains_key(&key);
                        let facts = Settled {
                            found: assumed.clone(),
                            by_lean,
                        };
                        known.insert(key, Assumed { facts, tried_again });
                    }
                    assumed
                }
            }
        };
        let extended = spec.with_learned(&assumed);
        let base = extended.as_ref().map_or(spec, |(extended, _)| extended);
        let goals = learned_names(base, invariants, &assumed);
        let program = base.program(&goals, kind);
        chosen(
            program.as_deref(),
            base.program(&goals, Clauses::Existential),
        );
        let stage = |stage: &str, size: u32, clauses: &str, file: &dyn Fn() -> Option<String>| {
            if self.learning_stopped() {
                return none(false);
            }
            program
                .as_ref()
                .and_then(|program| {
                    let input = format!("{stage} {size}\n{clauses}");
                    let stop = || self.learning_stopped();
                    let ran = self
                        .verifier
                        .compute(program, &input, LEARN_TIMEOUT, &stop)?;
                    (ran.timed_out || ran.code == Some(0)).then(|| Settled {
                        found: read_learned(&[&ran.stdout]),
                        by_lean: !ran.timed_out,
                    })
                })
                .unwrap_or_else(|| {
                    if self.learning_stopped() || kind == Clauses::Equal {
                        none(false)
                    } else {
                        self.ask(file())
                    }
                })
        };
        let learned = stage("candidates", LEARN_SIZE, "", &|| {
            base.candidates(&goals, LEARN_SIZE, kind)
        });
        let Some(clauses) = learned.found.first() else {
            return none(learned.by_lean && by_lean);
        };
        let checked = stage("surviving", LEARN_SIZE + 1, clauses, &|| {
            base.surviving(&goals, clauses, LEARN_SIZE + 1, kind)
        });
        let Some(clauses) = checked.found.first() else {
            return none(checked.by_lean && by_lean);
        };
        let sizes = if kind == Clauses::Equal {
            DEEP_SIZES
        } else {
            CHOOSE_SIZES
        };
        for size in sizes {
            let chosen = stage("choosing", size, clauses, &|| {
                base.choosing(&goals, clauses, size, kind)
            });
            by_lean &= chosen.by_lean;
            if chosen.found.is_empty() {
                continue;
            }
            let chosen: Vec<String> = chosen.found.into_iter().chain(assumed.clone()).collect();
            if let Ok(proved) = self.held(spec, invariants, &chosen, &mut by_lean) {
                return proved;
            }
        }
        none(by_lean)
    }
}
