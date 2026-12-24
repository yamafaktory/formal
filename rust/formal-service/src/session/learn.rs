//! The learner of invariants, and the search that runs beside it.

use std::{
    sync::atomic::{
        AtomicBool,
        Ordering,
    },
    thread,
    time::{
        Duration,
        Instant,
    },
};

use formal_core::lean_spec::{
    Broken,
    Clauses,
    LeanSpec,
};
use formal_lean::lanes::in_parallel;

use super::memory::{
    fresh,
    kept,
    remembered,
    versioned,
};
use crate::{
    cache::ProofCache,
    checker::{
        Checker,
        Outcome,
        Settled,
        Verifier,
        learned_together,
    },
};

pub(super) const LEARNING_BUDGET: Duration = Duration::from_mins(1);

/// An invariant that holds after any few actions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Symbolic {
    /// The property, as `<namespace>.<name>.always`.
    pub id: String,
    /// How many actions it survives.
    pub steps: u32,
}

/// The traces that refute some of `unexplored`, what the learner proves meanwhile, and how long the
/// learner's result waited for the search. The search ends once the learner proves all of `open`,
/// because no trace refutes a proved invariant.
pub(super) fn search_beside_learning<'a, V: Verifier>(
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    spec: &LeanSpec,
    unexplored: &[&'a str],
    candidates: &[&'a str],
    open: &[&'a str],
) -> (Vec<(&'a str, Broken)>, Learning<'a>, Duration) {
    beside(
        |stop| refutations(checker, cache, spec, unexplored, stop),
        || {
            let lanes = checker.verifier().lanes();
            let lanes = lanes - usize::from(lanes > 1 && !unexplored.is_empty());
            learning(
                checker,
                cache,
                spec,
                candidates,
                open,
                LEARNING_BUDGET,
                lanes,
            )
        },
        |guessed| guessed.waiting.is_empty(),
    )
}

/// The results of `search` and `learn`, which run at the same time, and how long the second waited
/// for the first. `search` is told to stop once `settles` accepts what `learn` found.
pub(super) fn beside<S: Send, L>(
    search: impl FnOnce(&dyn Fn() -> bool) -> S + Send,
    learn: impl FnOnce() -> L,
    settles: impl FnOnce(&L) -> bool,
) -> (S, L, Duration) {
    let settled = AtomicBool::new(false);
    thread::scope(|scope| {
        let settled = &settled;
        let search = scope.spawn(move || search(&|| settled.load(Ordering::Relaxed)));
        let learned = learn();
        settled.store(settles(&learned), Ordering::Relaxed);
        let learned_at = Instant::now();
        let found = search
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        (found, learned, learned_at.elapsed())
    })
}

fn refutations<'a, V: Verifier>(
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    spec: &LeanSpec,
    names: &[&'a str],
    stop: &dyn Fn() -> bool,
) -> Vec<(&'a str, Broken)> {
    names
        .iter()
        .take_while(|_| !stop())
        .filter_map(|name| {
            let found = broken_by(checker, cache, spec, name, stop)?;
            checker.stop_learning();
            Some((*name, found))
        })
        .collect()
}

pub(super) struct Learning<'a> {
    pub(super) proved: Vec<Outcome>,
    pub(super) learned: Vec<String>,
    pub(super) waiting: Vec<&'a str>,
    pub(super) until: Instant,
    pub(super) skipped: Vec<String>,
}

pub(super) fn learning<'a, V: Verifier>(
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    spec: &LeanSpec,
    candidates: &[&'a str],
    open: &[&'a str],
    budget: Duration,
    lanes: usize,
) -> Learning<'a> {
    let standing = candidates.to_vec();
    let mut waiting = open.to_vec();
    let alone: Vec<Vec<&str>> = waiting
        .iter()
        .map(|name| vec![*name])
        .filter(|group| *group != standing)
        .collect();
    let mut until = Instant::now() + budget;
    let plain = spec.with_conditions(&[]);
    let mut proved: Vec<Outcome> = Vec::new();
    let mut learned = Vec::new();
    let mut skipped = Vec::new();
    let as_plain = (!spec.conditions().is_empty()).then_some((&plain, Clauses::Plain, Some(until)));
    let tries = [Clauses::Plain, Clauses::Existential]
        .map(|kind| (spec, kind, None))
        .into_iter()
        .chain(as_plain)
        .chain(
            [Clauses::Comparing, Clauses::Constant, Clauses::Equal].map(|kind| (spec, kind, None)),
        );
    for (spec, kind, end) in tries {
        let started = Instant::now();
        let end = end.unwrap_or(started + budget);
        for groups in [std::slice::from_ref(&standing), &alone] {
            if checker.learning_stopped() {
                break;
            }
            let asked: Vec<&Vec<&str>> = groups
                .iter()
                .filter(|group| group.iter().any(|name| waiting.contains(name)))
                .collect();
            let lanes = lanes.min(asked.len());
            let learn = |group: &[&str], end, alone| {
                if checker.learning_stopped() {
                    return Some(Learned::default());
                }
                by_learning(checker, cache, spec, group, kind, end, alone)
            };
            let beside = in_parallel(&asked, lanes, |group| learn(group, end, lanes < 2));
            let again = Instant::now() + budget;
            for (group, found) in asked.iter().zip(beside) {
                let Some(Learned {
                    outcomes,
                    helpers,
                    late,
                }) = found.or_else(|| learn(group, again, true))
                else {
                    continue;
                };
                skipped.extend(late);
                for outcome in outcomes {
                    let before = waiting.len();
                    waiting.retain(|name| spec.always(name) != outcome.id);
                    if waiting.len() < before {
                        proved.push(outcome);
                    }
                }
                learned.extend(helpers);
                learned.sort();
                learned.dedup();
            }
        }
        if kind == Clauses::Equal {
            until += started.elapsed();
        }
    }
    Learning {
        proved,
        learned,
        waiting,
        until,
        skipped,
    }
}

fn broken_by<V: Verifier>(
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    spec: &LeanSpec,
    name: &str,
    stop: &dyn Fn() -> bool,
) -> Option<Broken> {
    let text = spec.refuted_by(name, &Broken::default());
    let what = format!("broken {name} {:?}", crate::checker::FINITE_SIZES);
    let key = versioned(spec, &what, &text);
    remembered(cache, &key, || checker.broken(spec, name, stop))
}

pub(super) fn survived<V: Verifier>(
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    spec: &LeanSpec,
    name: &str,
    until: Instant,
) -> Option<Symbolic> {
    let id = spec.always(name);
    let key = versioned(spec, "bound", &id);
    let steps = remembered(cache, &key, || {
        if Instant::now() > until {
            return Settled {
                by_lean: false,
                ..checker.unrolled(spec, name)
            };
        }
        checker.symbolic(spec, name)
    });
    (steps > 0).then_some(Symbolic { id, steps })
}

#[derive(Default)]
struct Learned {
    outcomes: Vec<Outcome>,
    helpers: Vec<String>,
    late: Option<String>,
}

/// What the learner finds for `invariants`, or nothing when it got no answer beside others. Such a
/// run says nothing about a run `alone`, so the cache keeps only the latter.
fn by_learning<V: Verifier>(
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    spec: &LeanSpec,
    invariants: &[&str],
    kind: Clauses,
    until: Instant,
    alone: bool,
) -> Option<Learned> {
    let what = format!("learned {kind:?} / {}", spec.conditions().join(" "));
    let key = versioned(spec, &what, &invariants.join(" "));
    let learned = match fresh(cache, &key) {
        Some(found) => found,
        None if Instant::now() > until => {
            return Some(Learned {
                late: Some(key),
                ..Learned::default()
            });
        }
        None => {
            let settled = checker.learned(spec, invariants, kind);
            if checker.learning_stopped() {
                return Some(Learned::default());
            }
            if !alone && !settled.by_lean {
                return None;
            }
            kept(cache, &key, settled)
        }
    };
    let Some(together) = learned_together(spec, invariants, &learned) else {
        return Some(Learned::default());
    };
    let outcomes: Vec<Outcome> = checker
        .prove_together(&together)
        .into_iter()
        .filter(Outcome::verified)
        .collect();
    let helpers = if outcomes.is_empty() {
        Vec::new()
    } else {
        learned
    };
    Some(Learned {
        outcomes,
        helpers,
        late: None,
    })
}

#[cfg(test)]
mod tests {
    use tempfile::TempDir;

    use super::{
        super::{
            memory::Remembered,
            testing::{
                Failing,
                machine,
                table,
            },
        },
        *,
    };

    #[test]
    fn a_stopped_learning_asks_lean_nothing_and_caches_nothing() {
        let dir = TempDir::new().expect("a temporary directory");
        let (spec, cache) = machine(&dir);
        let failing = Failing::default();
        let checker = Checker::new(&failing, table());
        checker.stop_learning();
        let names = ["a", "b"];
        let learned = learning(&checker, &cache, &spec, &names, &names, LEARNING_BUDGET, 1);
        assert_eq!(failing.asked.load(std::sync::atomic::Ordering::Relaxed), 0);
        assert_eq!(learned.waiting, names);
        assert_eq!(learned.skipped, Vec::<String>::new());
        let key = versioned(&spec, "learned Plain", "a b");
        assert!(cache.load::<Remembered<Vec<String>>>(&key).is_none());
    }

    #[test]
    fn the_last_kind_of_facts_takes_no_time_from_the_bound() {
        let budget = Duration::from_secs(20);
        let end = |kind| {
            let dir = TempDir::new().expect("a temporary directory");
            let (spec, cache) = machine(&dir);
            let failing = Failing {
                slow_program: spec.program(&["b"], kind),
                ..Failing::default()
            };
            let checker = Checker::new(&failing, table());
            let started = Instant::now();
            let learned = learning(&checker, &cache, &spec, &["b"], &["b"], budget, 1);
            learned.until - started
        };
        let slow = budget + Duration::from_millis(300);
        assert!(end(Clauses::Constant) < slow);
        assert!(end(Clauses::Equal) >= slow);
    }

    #[test]
    fn a_learning_past_its_budget_leaves_the_cache_to_the_caller() {
        let dir = TempDir::new().expect("a temporary directory");
        let (spec, cache) = machine(&dir);
        let failing = Failing::default();
        let checker = Checker::new(&failing, table());
        let names = ["a", "b"];
        let learned = learning(&checker, &cache, &spec, &names, &names, Duration::ZERO, 1);
        assert_eq!(learned.skipped.len(), 15, "{:?}", learned.skipped);
        for key in &learned.skipped {
            assert!(
                cache.load::<Remembered<Vec<String>>>(key).is_none(),
                "{key}"
            );
        }
    }

    #[test]
    fn open_invariants_are_learned_side_by_side() {
        let met = |open: &[&str], lanes| {
            let dir = TempDir::new().expect("a temporary directory");
            let (spec, cache) = machine(&dir);
            let verifier = Failing {
                waits: true,
                ..Failing::default()
            };
            let checker = Checker::new(&verifier, table());
            let budget = Duration::from_mins(1);
            let found = learning(&checker, &cache, &spec, open, open, budget, lanes);
            assert_eq!(found.waiting, open);
            verifier.met.into_inner()
        };
        assert!(met(&["a", "b"], 2));
        assert!(!met(&["a", "b"], 1));
        assert!(!met(&["a"], 2));
    }

    #[test]
    fn a_run_alone_has_time_when_the_run_beside_others_used_it_up() {
        let dir = TempDir::new().expect("a temporary directory");
        let (spec, cache) = machine(&dir);
        let slow = Failing {
            slow_at_first: true,
            ..Failing::default()
        };
        let checker = Checker::new(&slow, table());
        let budget = Duration::from_millis(500);
        let found = learning(&checker, &cache, &spec, &[], &["a", "b"], budget, 2);
        assert_eq!(found.skipped, Vec::<String>::new());
    }

    #[test]
    fn a_learner_without_an_answer_beside_others_gets_a_run_alone() {
        let dir = TempDir::new().expect("a temporary directory");
        let (spec, cache) = machine(&dir);
        let failing = Failing::default();
        let checker = Checker::new(&failing, table());
        let until = Instant::now() + Duration::from_mins(1);
        let learn = |name, alone| {
            by_learning(
                &checker,
                &cache,
                &spec,
                &[name],
                Clauses::Plain,
                until,
                alone,
            )
            .is_some()
        };
        assert!(!learn("a", false));
        assert!(!learn("a", false));
        assert!(learn("a", true));
        assert!(learn("a", false));
        let open = ["a", "b"];
        assert!(!learn("b", false));
        learning(
            &checker,
            &cache,
            &spec,
            &open,
            &open,
            Duration::from_mins(1),
            2,
        );
        assert!(learn("b", false));
    }

    #[test]
    fn a_search_stops_once_what_was_learned_settles_it() {
        let (stopped, learned, _) = beside(
            |stop| {
                let started = Instant::now();
                while !stop() && started.elapsed() < Duration::from_mins(1) {
                    thread::yield_now();
                }
                stop()
            },
            || 7,
            |learned| *learned == 7,
        );
        assert!(stopped);
        assert_eq!(learned, 7);
        let (stopped, ..) = beside(|stop| stop(), || 7, |_| false);
        assert!(!stopped);
    }
}
