//! The walk through the states of a machine, and why it stopped.

use std::time::Duration;

use formal_core::lean_spec::{
    Bound,
    Explored,
    LeanSpec,
    NATIVE_BUDGET,
    Refutation,
    STATE_BUDGET,
    read_exploration,
};
use formal_lean::run::Captured;

use super::search::NoAnswer;
use crate::{
    cache::ProofCache,
    checker::Verifier,
};

const EXPLORATION_TIMEOUT: Duration = Duration::from_mins(2);

/// What a trace that breaks an invariant shows.
pub(super) const BROKEN: &str = "the invariant does not hold after these actions";

/// What a fair run that never reaches the goal shows.
pub(super) const UNFAIR: &str = "on this fair run, what the property promises never comes";

/// An action that changes no state the walk reached.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Idle {
    /// The action, as Lean prints it.
    pub action: String,
    /// How deep the check explored.
    pub depth: u32,
    /// How many distinct states it reached.
    pub states: u32,
}

/// A reachability property, and the actions to a state that satisfies it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reached {
    /// The property, as `<namespace>.<name>`.
    pub id: String,
    /// The actions, as Lean prints them.
    pub trace: String,
}

#[derive(Default)]
pub(super) struct Walked {
    pub(super) refuted: Vec<Refutation>,
    pub(super) bounded: Vec<Bound>,
    pub(super) idle: Vec<Idle>,
    pub(super) reached: Vec<Reached>,
    pub(super) unreached: Vec<Bound>,
    pub(super) stopped: Vec<Stopped>,
}

fn exploration_timeout(budget: u32) -> Duration {
    EXPLORATION_TIMEOUT
        .mul_f64(f64::from(budget) / f64::from(NATIVE_BUDGET))
        .max(EXPLORATION_TIMEOUT)
}

/// A property whose walk stopped before its depth, or gave no answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stopped {
    /// The property, as `<namespace>.<name>.always` for an invariant.
    pub id: String,
    /// Why.
    pub stop: Stop,
}

/// Why a walk stopped before its depth, or why no walk answered.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stop {
    /// The native walk ran out of its time, and the bound is the last depth it finished.
    Time(Duration),
    /// The walk visited more states than its limit, and the bound is the last depth it
    /// finished.
    States(u32),
    /// No walk answered: what stopped the native walk, then the interpreter.
    Unwalked(Native, NoAnswer),
    /// The walk of a liveness or stable property missed part of the machine, so it gave no
    /// answer.
    Unsettled,
}

/// What stopped the native walk.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Native {
    /// The spec cannot become a native program.
    Uncompiled,
    /// The native program did not build.
    Unbuilt,
    /// It ran out of its time before it answered.
    Time(Duration),
    /// It exited with this code.
    Exited(i32),
    /// Something killed it.
    Killed,
}

fn lasting(span: Duration) -> String {
    let seconds = span.as_secs();
    match (seconds / 60, seconds % 60) {
        (1, 0) => "1 minute".to_string(),
        (minutes, 0) => format!("{minutes} minutes"),
        _ => format!("{seconds} seconds"),
    }
}

impl std::fmt::Display for Native {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Uncompiled => write!(f, "the spec cannot run as a native program"),
            Self::Unbuilt => write!(f, "the native program did not build"),
            Self::Time(span) => write!(f, "the native walk ran out of its {}", lasting(*span)),
            Self::Exited(code) => write!(f, "the native walk exited with code {code}"),
            Self::Killed => write!(f, "the native walk was killed"),
        }
    }
}

impl std::fmt::Display for Stop {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Time(span) => {
                write!(f, "stopped: {}", Native::Time(*span))
            }
            Self::States(limit) => {
                write!(f, "stopped: the walk reached its limit of {limit} states")
            }
            Self::Unwalked(native, interpreted) => {
                write!(f, "not walked: {native}, and the interpreter {interpreted}")
            }
            Self::Unsettled => write!(
                f,
                "not settled: the walk missed part of the machine, so it gives no answer"
            ),
        }
    }
}

/// Where the cache keeps an answer of the walk.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kept {
    Native,
    Interpreter,
    Not,
}

struct WalkAnswer {
    id: String,
    explored: Explored,
    kept: Kept,
}

#[derive(Default)]
struct Walk {
    answers: Vec<WalkAnswer>,
    stopped: Vec<Stopped>,
}

/// Whether a walk answered `id` without a time limit cutting it short. The finite search
/// leaves such an invariant alone.
pub(super) fn walked_in_full(bounded: &[Bound], stopped: &[Stopped], id: &str) -> bool {
    let timed = |stopped: &Stopped| stopped.id == id && matches!(stopped.stop, Stop::Time(_));
    bounded.iter().any(|bound| bound.id == id) && !stopped.iter().any(timed)
}

fn deeper(cut: &Explored, interpreted: &Explored) -> bool {
    match (cut, interpreted) {
        (Explored::Bounded { depth: native, .. }, Explored::Bounded { depth, .. }) => {
            depth > native
        }
        _ => true,
    }
}

fn walk<V: Verifier>(verifier: &V, spec: &LeanSpec, missing: &[&str]) -> Walk {
    let mut walk = Walk::default();
    let mut left = missing.to_vec();
    let mut cut = Vec::new();
    let budget = spec.native_budget();
    let timeout = exploration_timeout(budget);
    let native = match spec.exploration_program(missing) {
        None => Native::Uncompiled,
        Some(program) => {
            match verifier.compute(&program.lean_code, &budget.to_string(), timeout, &|| false) {
                None => Native::Unbuilt,
                Some(ran) if ran.timed_out || ran.code == Some(0) => {
                    let mut records: Vec<&str> = ran.stdout.split('\u{1e}').collect();
                    records.pop();
                    for (id, explored) in read_exploration(&program, &records) {
                        walk.answers.push(WalkAnswer {
                            id,
                            explored,
                            kept: Kept::Native,
                        });
                    }
                    let answered = |id: &str| walk.answers.iter().any(|answer| answer.id == id);
                    if !ran.timed_out {
                        return walk;
                    }
                    let progress: Vec<&str> = ran.stderr.lines().rev().collect();
                    cut = read_exploration(&program, &progress)
                        .into_iter()
                        .filter(|(id, _)| !answered(id))
                        .collect();
                    left.retain(|id| !answered(id));
                    Native::Time(timeout)
                }
                Some(Captured {
                    code: Some(code), ..
                }) => Native::Exited(code),
                Some(_) => Native::Killed,
            }
        }
    };
    if left.is_empty() {
        return walk;
    }
    let file = spec.exploration(&left);
    let result = verifier.verify(&file.lean_code, None);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let interpreted = read_exploration(&file, &printed);
    for (id, explored) in cut {
        let better = interpreted
            .iter()
            .any(|(done, answer)| *done == id && deeper(&explored, answer));
        if !better {
            walk.stopped.push(Stopped {
                id: id.clone(),
                stop: Stop::Time(timeout),
            });
            walk.answers.push(WalkAnswer {
                id,
                explored,
                kept: Kept::Not,
            });
        }
    }
    for (id, explored) in interpreted {
        if !walk.answers.iter().any(|answer| answer.id == id) {
            walk.answers.push(WalkAnswer {
                id,
                explored,
                kept: Kept::Interpreter,
            });
        }
    }
    let why = NoAnswer::of(&result);
    for id in left {
        if !walk.answers.iter().any(|answer| answer.id == id) {
            walk.stopped.push(Stopped {
                id: id.to_string(),
                stop: Stop::Unwalked(native.clone(), why.clone()),
            });
        }
    }
    walk
}

/// The answer the cache keeps for the walk of each of `ids`, and under which key. An answer
/// the interpreter's state budget cut gives way to a native walk.
fn remembered_walks(
    cache: &ProofCache,
    spec: &LeanSpec,
    ids: &[String],
) -> Vec<Option<(Explored, Kept)>> {
    let compiles = spec.compiles();
    ids.iter()
        .map(|id| {
            let interpreted = || {
                cache
                    .load::<Answered>(&spec.exploration_key(id, false))
                    .filter(|answered| !(compiles && answered.explored.cut()))
                    .map(|answered| (answered.explored, Kept::Interpreter))
            };
            cache
                .load::<Answered>(&spec.exploration_key(id, true))
                .map(|answered| (answered.explored, Kept::Native))
                .or_else(interpreted)
        })
        .collect()
}

/// What the bounded check found for each invariant, liveness property and reachability
/// property of `spec`, and its idle actions, from the cache or from Lean.
///
/// A falsified invariant comes back as a refutation with its trace, and a broken
/// liveness property with its lasso. A property that held comes back as a bound. A property
/// Lean cannot decide, or a Lean that never ran, gives neither, and says why. Only an answer
/// Lean gave in full is cached: a native walk the time limit cut short is walked again.
pub(super) fn explore<V: Verifier>(verifier: &V, cache: &ProofCache, spec: &LeanSpec) -> Walked {
    let mut ids = spec.explorable();
    ids.extend(spec.stepped());
    let mut found = remembered_walks(cache, spec, &ids);
    let missing: Vec<&str> = ids
        .iter()
        .zip(&found)
        .filter(|(_, found)| found.is_none())
        .map(|(id, _)| id.as_str())
        .collect();
    let mut walked = Walked::default();
    if !missing.is_empty() {
        let Walk { answers, stopped } = walk(verifier, spec, &missing);
        walked.stopped = stopped;
        for WalkAnswer { id, explored, kept } in answers {
            if kept != Kept::Not {
                cache.save(
                    &spec.exploration_key(&id, kept == Kept::Native),
                    &Answered {
                        explored: explored.clone(),
                    },
                );
            }
            if let Some(slot) = ids.iter().position(|known| *known == id) {
                found[slot] = Some((explored, kept));
            }
        }
    }
    for (id, found) in ids.into_iter().zip(found) {
        if let Some((explored, kept)) = found {
            let limit = if kept == Kept::Native {
                spec.native_budget()
            } else {
                STATE_BUDGET
            };
            record(&mut walked, id, explored, limit);
        }
    }
    walked
}

fn record(walked: &mut Walked, id: String, explored: Explored, limit: u32) {
    match explored {
        Explored::Reached(trace) => walked.reached.push(Reached { id, trace }),
        Explored::Unreached {
            settled: true,
            states,
            ..
        } => walked.refuted.push(Refutation {
            id,
            counterexample: vec![format!("all {states} reachable states")],
            issue: "no run reaches a state where it holds".to_string(),
        }),
        Explored::Unreached { depth, states, .. } => {
            walked.unreached.push(Bound {
                id,
                depth,
                states,
                runs: 0,
                steps: 0,
            });
        }
        Explored::Idle {
            actions,
            depth,
            states,
        } => walked.idle.extend(actions.into_iter().map(|action| Idle {
            action,
            depth,
            states,
        })),
        Explored::Falsified(trace) => walked.refuted.push(Refutation {
            counterexample: vec![format!("actions := {trace}")],
            issue: BROKEN.to_string(),
            id,
        }),
        Explored::Lasso { prefix, cycle } => walked.refuted.push(Refutation {
            counterexample: vec![
                format!("actions := {prefix}"),
                format!("then forever := {cycle}"),
            ],
            issue: UNFAIR.to_string(),
            id,
        }),
        Explored::Unstable {
            start,
            prefix,
            cycle,
        } => walked.refuted.push(Refutation {
            counterexample: vec![
                format!("start := {start}"),
                format!("actions := {prefix}"),
                format!("then forever := {cycle}"),
            ],
            issue: "on this run, the property never holds for good".to_string(),
            id,
        }),
        Explored::Bounded {
            depth,
            states,
            runs,
            steps,
        } => {
            if states > limit {
                walked.stopped.push(Stopped {
                    id: id.clone(),
                    stop: Stop::States(limit),
                });
            }
            walked.bounded.push(Bound {
                id,
                depth,
                states,
                runs,
                steps,
            });
        }
        Explored::Unsettled => walked.stopped.push(Stopped {
            id,
            stop: Stop::Unsettled,
        }),
    }
}

#[derive(serde::Deserialize, serde::Serialize)]
struct Answered {
    explored: Explored,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_bound_the_time_limit_cut_leaves_an_invariant_to_the_finite_search() {
        let id = "M.inv.always";
        let bounded = [Bound {
            id: id.to_string(),
            depth: 1,
            states: 9,
            runs: 0,
            steps: 0,
        }];
        let stopped = |stop: Stop| {
            vec![Stopped {
                id: id.to_string(),
                stop,
            }]
        };
        assert!(walked_in_full(&bounded, &[], id));
        assert!(walked_in_full(&bounded, &stopped(Stop::States(8)), id));
        assert!(!walked_in_full(
            &bounded,
            &stopped(Stop::Time(Duration::from_mins(2))),
            id
        ));
        assert!(!walked_in_full(&[], &[], id));
    }
}
