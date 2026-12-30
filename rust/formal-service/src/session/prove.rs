//! The proofs that formal's own tactics find.

use std::{
    thread,
    time::Duration,
};

use formal_core::lean_spec::{
    Helped,
    LeanSpec,
    RANKED_STATES,
    Ranking,
    Refutation,
    Stuck,
    THREADS,
    WALK_SOURCE,
    listed as actions,
};
use formal_lean::{
    lanes::in_parallel,
    run::TIMED_OUT,
};

use super::{
    Session,
    induct::by_induction,
    measure::{
        MeasureStop,
        Seen,
        StatedMeasure,
    },
    memory::{
        fresh,
        keep_memory,
        kept,
        recall_memory,
        remembered,
        versioned,
    },
    walk::{
        BROKEN,
        Stop,
        Stopped,
        UNFAIR,
    },
};
use crate::{
    cache::ProofCache,
    checker::{
        AUTO_TACTIC_TIMEOUT,
        Checker,
        Outcome,
        Settled,
        Together,
        Verifier,
        learned_names,
        still_held,
    },
};

/// A table of so few states takes less time than the learner.
const SMALL_STATES: usize = 500;

/// How long the walk that lists the states may take before the learner runs.
const SMALL_LIMIT: Duration = Duration::from_secs(3);

const CONDITION_LIMIT: Duration = Duration::from_secs(8);

/// How long the walk that lists the states of a small machine may take.
const LISTING_LIMIT: Duration = Duration::from_mins(2);

/// How long the search for a helper and a measure may take.
const HELPED_LIMIT: Duration = Duration::from_mins(1);

/// How long the check of a proof from a helper and a measure may take.
const HELPED_CHECK_LIMIT: Duration = Duration::from_mins(2);

/// How many guesses of that search get a proof.
const GUESSES: usize = 3;

/// How long that walk may take past the depth of an earlier walk, when the machine may be infinite.
const DEEPER_LIMIT: Duration = Duration::from_secs(10);

/// How long the check of a ranked proof may take for each state it covers.
const RANKED_CHECK_PER_STATE: Duration = Duration::from_millis(30);

/// How long the check of a ranked proof may take for each state and action it covers.
const RANKED_CHECK_PER_PAIR: Duration = Duration::from_millis(10);

/// The longest check of a ranked proof.
const RANKED_CHECK_LIMIT: Duration = Duration::from_mins(5);

type Attempt = (String, Duration);

enum Tried {
    Proved(Box<Outcome>),
    Open,
    Unanswered,
}

/// Try `attempts` in order. An attempt that ran out of time or died beside others can still pass
/// `alone`, so the cache keeps a timeout only then.
fn by_attempts<V: Verifier>(
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    spec: &LeanSpec,
    id: &str,
    attempts: &[Attempt],
    alone: bool,
) -> Tried {
    let mut left = Tried::Open;
    for (attempt, timeout) in attempts {
        let key = spec.attempt_key(id, attempt);
        if fresh::<()>(cache, &key).is_some() {
            continue;
        }
        let outcome = checker.prove_against(spec, id, attempt, *timeout);
        if outcome.verified() {
            return Tried::Proved(Box::new(outcome));
        }
        let by_lean = outcome.line.is_some();
        let late = outcome.error == TIMED_OUT;
        if !alone && (late || !by_lean) {
            left = Tried::Unanswered;
        } else if by_lean || late {
            kept(cache, &key, Settled { found: (), by_lean });
        }
    }
    left
}

/// Try the attempts of each property on the lanes. A property that got no answer beside the others
/// gets a run alone.
fn on_lanes<V: Verifier>(
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    spec: &LeanSpec,
    waiting: &[(&str, Vec<Attempt>)],
) -> Vec<Outcome> {
    let lanes = checker.verifier().lanes().min(waiting.len());
    let beside = in_parallel(waiting, lanes, |(id, attempts)| {
        by_attempts(checker, cache, spec, id, attempts, lanes < 2)
    });
    waiting
        .iter()
        .zip(beside)
        .filter_map(|((id, attempts), tried)| {
            let tried = match tried {
                Tried::Unanswered => by_attempts(checker, cache, spec, id, attempts, true),
                answered => answered,
            };
            match tried {
                Tried::Proved(outcome) => Some(*outcome),
                Tried::Open | Tried::Unanswered => None,
            }
        })
        .collect()
}

/// The run on which a thread waits for good, when Lean proves that it refutes `id`.
fn unserved<V: Verifier>(
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    spec: &LeanSpec,
    id: &str,
    stuck: &Stuck,
) -> Option<Refutation> {
    let file = spec.unserved(id, stuck)?;
    let key = versioned(spec, "unserved", &file);
    remembered(cache, &key, || checker.unserved(&file, HELPED_LIMIT)).then(|| Refutation {
        id: id.to_string(),
        counterexample: vec![
            format!("threads := {THREADS}"),
            format!("waiting thread := {}", stuck.thread),
            format!(
                "actions := {}",
                actions(stuck.lead.iter().chain(&stuck.before))
            ),
            format!("then forever := {}", actions(&stuck.around)),
        ],
        issue: UNFAIR.to_string(),
    })
}

/// What the search of `file` answers for `id`, and whether Lean finished it.
fn searched<V: Verifier>(
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    spec: &LeanSpec,
    id: &str,
    file: &str,
) -> (Option<Helped>, bool) {
    remembered(cache, &versioned(spec, "helped", file), || {
        let Settled { found, by_lean } = checker.helped(file, id, HELPED_LIMIT);
        Settled {
            found: (found, by_lean),
            by_lean,
        }
    })
}

/// The states that `file` lists under `name` within `limit`, and how long Lean may check them.
fn listed<V: Verifier>(
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    spec: &LeanSpec,
    file: &str,
    name: &str,
    limit: Duration,
) -> Option<(Ranking, Duration)> {
    let key = versioned(spec, "ranking", &format!("{WALK_SOURCE}\n{file}"));
    let ranking: Option<Ranking> = fresh(cache, &key).unwrap_or_else(|| {
        let settled = checker.ranking(file, name, limit);
        if settled.found.is_none() && limit == SMALL_LIMIT {
            return None;
        }
        kept(cache, &key, settled)
    });
    let ranking = ranking?;
    let states = u32::try_from(ranking.entries.len()).unwrap_or(u32::MAX);
    let timeout = RANKED_CHECK_PER_STATE
        .saturating_mul(states)
        .saturating_add(RANKED_CHECK_PER_PAIR.saturating_mul(ranking.pairs()))
        .clamp(AUTO_TACTIC_TIMEOUT, RANKED_CHECK_LIMIT);
    Some((ranking, timeout))
}

impl Session {
    /// Prove each property in `ids` that has no accepted proof with formal's own
    /// tactics, and keep what they prove.
    pub fn prove<V: Verifier>(
        &mut self,
        checker: &Checker<'_, V>,
        cache: &ProofCache,
        ids: &[String],
    ) -> Vec<Outcome> {
        let Some(spec) = &self.lean_spec else {
            return Vec::new();
        };
        recall_memory(checker, cache, spec);
        let candidates: Vec<&str> = spec
            .invariants()
            .into_iter()
            .filter(|name| {
                let id = spec.always(name);
                self.refuted.iter().all(|refuted| refuted.id != id)
            })
            .collect();
        let mut proved = Vec::new();
        let mut left = spec.conditions();
        if candidates
            .iter()
            .any(|name| ids.contains(&spec.always(name)))
        {
            let induction = |conditions: &[&str], limit| {
                by_induction(
                    checker,
                    cache,
                    &spec.with_conditions(conditions),
                    &candidates,
                    limit,
                )
            };
            let asked = left.iter().any(|name| candidates.contains(name));
            let (mut inductive, following) = thread::scope(|scope| {
                let following = asked.then(|| scope.spawn(|| induction(&left, None)));
                let inductive = induction(&[], asked.then_some(CONDITION_LIMIT));
                let following = following.map(|run| run.join().unwrap_or_default());
                (inductive, following)
            });
            let all = left.len();
            left.retain(|name| {
                let id = spec.always(name);
                inductive.iter().all(|outcome| outcome.id != id)
            });
            if let Some(following) = following
                && left.iter().any(|name| candidates.contains(name))
            {
                let again = (left.len() < all).then(|| induction(&left, None));
                for outcome in following.into_iter().chain(again.into_iter().flatten()) {
                    if inductive.iter().all(|other| other.id != outcome.id) {
                        inductive.push(outcome);
                    }
                }
            }
            proved.extend(
                inductive
                    .into_iter()
                    .filter(|outcome| ids.contains(&outcome.id)),
            );
        }
        let spec = &spec.with_conditions(&left);
        let waiting: Vec<&String> = ids
            .iter()
            .filter(|id| proved.iter().all(|outcome: &Outcome| outcome.id != **id))
            .collect();
        proved.extend(self.by_tactics(checker, cache, spec, &waiting));
        let asked: Vec<&str> = candidates
            .iter()
            .copied()
            .filter(|name| ids.contains(&spec.always(name)))
            .collect();
        let (open, broken) = self.by_small_table((checker, cache, spec), &asked, &mut proved);
        self.refuted.extend(broken);
        let settled = self.settle(checker, cache, spec, &candidates, &open);
        keep_memory(checker, cache, spec);
        proved.extend(
            settled
                .proved
                .into_iter()
                .filter(|outcome| ids.contains(&outcome.id)),
        );
        let broken = |id: &String| settled.refuted.iter().any(|refuted| refuted.id == *id);
        if self.inductive_together.iter().any(broken) {
            self.inductive_together.clear();
        }
        self.not_inductive.retain(|old| {
            !settled.ruled_out.contains(&old.id)
                && !broken(&old.id)
                && settled.breaking.iter().all(|step| step.id != old.id)
        });
        self.not_inductive.extend(settled.breaking);
        self.learned = settled.learned;
        self.symbolic = settled.symbolic;
        self.refuted.extend(settled.refuted);
        let (closed, refuted) = self.by_states(checker, cache, spec, &open, &proved, None);
        proved.extend(closed);
        let (helped, unserved) = self.by_help(checker, cache, spec, &waiting, &proved);
        self.refuted.extend(refuted.into_iter().chain(unserved));
        proved.extend(helped);
        let stands = |id: &str| self.refuted.iter().all(|refuted| refuted.id != id);
        self.unsearched.retain(|lost| stands(&lost.id));
        self.bounded.retain(|bound| stands(&bound.id));
        self.accept(checker, cache, &proved);
        proved
    }

    /// Prove each of `ids` that says of each thread that it is served and that is not in `proved`,
    /// from the guesses of a search on a small instance and what holds in the reachable states. The
    /// search also refutes those where a thread of that instance waits for good, and keeps why
    /// a stated measure proves nothing.
    fn by_help<V: Verifier>(
        &mut self,
        checker: &Checker<'_, V>,
        cache: &ProofCache,
        spec: &LeanSpec,
        ids: &[&String],
        proved: &[Outcome],
    ) -> (Vec<Outcome>, Vec<Refutation>) {
        let holds = |id: &str| proved.iter().any(|outcome| outcome.id == id);
        let open: Vec<&String> = ids.iter().copied().filter(|id| !holds(id)).collect();
        let mut guessed: Vec<(&String, Helped)> = Vec::new();
        let mut refuted: Vec<Refutation> = Vec::new();
        let mut measures: Vec<StatedMeasure> = Vec::new();
        let mut stops = |id: &str, stop: MeasureStop| {
            if spec.states_measure(id) {
                let id = id.to_string();
                measures.push(StatedMeasure { id, stop });
            }
        };
        for id in open {
            let Some(file) = spec.helping(id) else {
                continue;
            };
            let (helped, finished) = searched(checker, cache, spec, id, &file);
            let Some(helped) = helped else {
                let stop = if finished {
                    MeasureStop::Unanswered
                } else {
                    MeasureStop::Unfinished
                };
                stops(id, stop);
                if spec.states_measure(id)
                    && let Some(file) = spec.helping_unstated(id)
                    && let Some(helped) = searched(checker, cache, spec, id, &file).0
                    && let Some(stuck) = &helped.stuck
                {
                    refuted.extend(unserved(checker, cache, spec, id, stuck));
                }
                continue;
            };
            let stuck = helped.stuck.as_ref();
            if let Some(run) = stuck.and_then(|stuck| unserved(checker, cache, spec, id, stuck)) {
                refuted.push(run);
            } else if let Some(breaks) = helped.breaks {
                stops(id, MeasureStop::Breaks(breaks));
            } else if !helped.found.is_empty() {
                guessed.push((id, helped));
            } else {
                stops(id, MeasureStop::Unused);
            }
        }
        if guessed.is_empty() {
            self.measures = measures;
            return (Vec::new(), refuted);
        }
        let named = |holds: &dyn Fn(&str) -> bool| -> Vec<&str> {
            let holds = |name: &&str| holds(&spec.always(name));
            spec.invariants().into_iter().filter(holds).collect()
        };
        let accepted = named(&|id| self.verified.contains_key(id));
        let known = named(&|id| holds(id) || self.verified.contains_key(id));
        let learned = if self.learned.is_empty() && !accepted.is_empty() {
            self.settle(checker, cache, spec, &known, &accepted).learned
        } else {
            self.learned.clone()
        };
        let mut facts = learned.clone();
        for fact in guessed.iter().flat_map(|(_, helped)| &helped.facts) {
            if !facts.contains(fact) {
                facts.push(fact.clone());
            }
        }
        let (invariants, learned) = if accepted.is_empty() && facts == learned {
            (known, learned)
        } else {
            let own: Vec<&str> = known
                .iter()
                .copied()
                .filter(|name| !accepted.contains(name))
                .collect();
            closed(checker, cache, spec, &known, &facts, (own, learned))
        };
        let waiting: Vec<(&str, Vec<Attempt>)> = guessed
            .iter()
            .map(|(id, helped)| {
                let first = helped.found.iter().take(GUESSES);
                let attempts = first
                    .filter_map(|guess| spec.helped_proof(id, helped, guess, &invariants, &learned))
                    .map(|proof| (proof, HELPED_CHECK_LIMIT))
                    .collect();
                (id.as_str(), attempts)
            })
            .collect();
        let proved = on_lanes(checker, cache, spec, &waiting);
        for ((id, attempts), (_, helped)) in waiting.iter().zip(&guessed) {
            let seen = Seen::of(helped.whole);
            if attempts.is_empty() {
                stops(id, MeasureStop::Unwritten(seen));
            } else if proved.iter().all(|outcome| outcome.id != *id) {
                stops(id, MeasureStop::Unproved(seen));
            }
        }
        self.measures = measures;
        (proved, refuted)
    }

    /// Prove each of `ids` with the proofs formal writes for it.
    fn by_tactics<V: Verifier>(
        &self,
        checker: &Checker<'_, V>,
        cache: &ProofCache,
        spec: &LeanSpec,
        ids: &[&String],
    ) -> Vec<Outcome> {
        let waiting: Vec<(&str, Vec<Attempt>)> = ids
            .iter()
            .map(|id| (id.as_str(), self.attempts(checker, cache, spec, id)))
            .collect();
        on_lanes(checker, cache, spec, &waiting)
    }

    /// The proofs formal writes for `id`, with the time that Lean may take for each.
    pub(super) fn attempts<V: Verifier>(
        &self,
        checker: &Checker<'_, V>,
        cache: &ProofCache,
        spec: &LeanSpec,
        id: &str,
    ) -> Vec<Attempt> {
        let witness = self
            .reached
            .iter()
            .find(|reached| reached.id == id)
            .and_then(|reached| spec.witness(id, &reached.trace));
        let ranked = self.listing_limit(spec, id).and_then(|limit| {
            let file = spec.ranking(id)?;
            let (ranking, timeout) = listed(checker, cache, spec, &file, id, limit)?;
            Some((spec.ranked_proof(id, &ranking)?, timeout))
        });
        witness
            .map(|witness| (witness, AUTO_TACTIC_TIMEOUT))
            .into_iter()
            .chain(ranked)
            .chain(
                checker
                    .attempt(spec, id)
                    .map(|attempt| (attempt, AUTO_TACTIC_TIMEOUT)),
            )
            .collect()
    }

    /// How long the walk that lists the states behind a proof of `id` may take. Only the walk of a
    /// property that is no invariant says that it reached every state, so any other gives less time.
    fn listing_limit(&self, spec: &LeanSpec, id: &str) -> Option<Duration> {
        let missed = |stopped: &Stopped| stopped.id == id && stopped.stop == Stop::Unsettled;
        if self.stopped.iter().any(missed) {
            return Some(DEEPER_LIMIT);
        }
        self.bounded
            .iter()
            .find(|bound| bound.id == id && bound.states <= RANKED_STATES)
            .map(|_| {
                if spec.ranking(id).is_some() {
                    LISTING_LIMIT
                } else {
                    DEEPER_LIMIT
                }
            })
    }

    /// Prove those of `asked` that are not in `proved` and whose table of states is small, and give
    /// back the others, with what the table refutes.
    fn by_small_table<'a, V: Verifier>(
        &self,
        (checker, cache, spec): (&Checker<'_, V>, &ProofCache, &LeanSpec),
        asked: &[&'a str],
        proved: &mut Vec<Outcome>,
    ) -> (Vec<&'a str>, Vec<Refutation>) {
        let left = |proved: &[Outcome]| -> Vec<&'a str> {
            let holds = |id: &str| proved.iter().any(|outcome| outcome.id == id);
            let names = asked.iter().copied();
            names.filter(|name| !holds(&spec.always(name))).collect()
        };
        let open = left(proved);
        let (small, broken) =
            self.by_states(checker, cache, spec, &open, proved, Some(SMALL_LIMIT));
        proved.extend(small);
        let mut open = left(proved);
        open.retain(|name| broken.iter().all(|refuted| refuted.id != spec.always(name)));
        (open, broken)
    }

    /// Prove the invariants in `open` that held on a small machine from the list of its states,
    /// but those that are in `proved` or refuted. The list also refutes those that fail in it.
    /// `small` limits the walk, and then only a list of few states counts.
    fn by_states<V: Verifier>(
        &self,
        checker: &Checker<'_, V>,
        cache: &ProofCache,
        spec: &LeanSpec,
        open: &[&str],
        proved: &[Outcome],
        small: Option<Duration>,
    ) -> (Vec<Outcome>, Vec<Refutation>) {
        let settled = |id: &str| {
            proved.iter().any(|outcome| outcome.id == id)
                || self.refuted.iter().any(|refuted| refuted.id == id)
        };
        let held: Vec<&str> = open
            .iter()
            .copied()
            .filter(|name| {
                let id = spec.always(name);
                !settled(&id) && self.listing_limit(spec, &id).is_some()
            })
            .collect();
        let states = spec
            .closing(&held)
            .filter(|_| !held.is_empty())
            .and_then(|file| {
                listed(
                    checker,
                    cache,
                    spec,
                    &file,
                    &spec.namespace,
                    small.unwrap_or(DEEPER_LIMIT),
                )
            })
            .filter(|(states, _)| small.is_none() || states.entries.len() <= SMALL_STATES);
        let Some((states, timeout)) = states else {
            return (Vec::new(), Vec::new());
        };
        let refuted: Vec<Refutation> = states
            .broken
            .iter()
            .map(|(name, trace)| Refutation {
                id: spec.always(name),
                counterexample: vec![format!("actions := {trace}")],
                issue: BROKEN.to_string(),
            })
            .collect();
        let names: Vec<&str> = held
            .into_iter()
            .filter(|name| states.broken.iter().all(|(broken, _)| broken != name))
            .collect();
        let proof = (!names.is_empty())
            .then(|| spec.closed_proof(&names, &states))
            .flatten();
        let Some(proof) = proof else {
            return (Vec::new(), refuted);
        };
        let key = versioned(spec, "closed", &proof.lean_code);
        if fresh::<()>(cache, &key).is_some() {
            return (Vec::new(), refuted);
        }
        let outcomes = checker.prove_together(&Together {
            spec,
            ids: names.iter().map(|name| spec.always(name)).collect(),
            proof,
            limit: Some(timeout),
        });
        if let Some(failed) = outcomes.iter().find(|outcome| !outcome.verified()) {
            let by_lean = failed.line.is_some();
            if by_lean || failed.error == TIMED_OUT {
                kept(cache, &key, Settled { found: (), by_lean });
            }
        }
        let proved = outcomes.into_iter().filter(Outcome::verified).collect();
        (proved, refuted)
    }
}

/// Those of `invariants` and of `facts` that hold by induction together. When one of the invariants
/// that `proved` holds is not among them, `proved`: what formal proved itself. The proof that uses
/// them checks them again.
fn closed<'a, V: Verifier>(
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    spec: &LeanSpec,
    invariants: &[&'a str],
    facts: &[String],
    proved: (Vec<&'a str>, Vec<String>),
) -> (Vec<&'a str>, Vec<String>) {
    let extended = spec.with_learned(facts).map(|(extended, _)| extended);
    let extended = extended.as_ref().unwrap_or(spec);
    let candidates = learned_names(extended, invariants, facts);
    let key = versioned(spec, "closed facts", &extended.steps(&candidates).lean_code);
    let kept: Vec<String> = remembered(cache, &key, || {
        checker.kept(extended, &candidates, &|_| None)
    });
    let holds = |name: &&str| kept.iter().any(|known| known == name);
    if kept.is_empty() || !proved.0.iter().all(holds) {
        return proved;
    }
    let facts = still_held(&candidates[invariants.len()..], facts, &kept);
    (invariants.iter().copied().filter(holds).collect(), facts)
}

#[cfg(test)]
mod tests {
    use tempfile::TempDir;

    use super::{
        super::{
            registry::Sessions,
            testing::{
                Failing,
                machine,
                table,
            },
        },
        *,
    };

    #[test]
    fn an_attempt_out_of_time_beside_another_gets_a_run_alone() {
        let dir = TempDir::new().expect("a temporary directory");
        let path = dir.path().join("T.lean");
        std::fs::write(
            &path,
            "namespace T\n\ndef p : Prop := 1 = 1\n\ndef q : Prop := 2 = 2\n\nend T\n",
        )
        .expect("writable");
        let spec = LeanSpec::load(&path.to_string_lossy()).expect("it loads");
        let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
            Some("Lean".to_string())
        });
        let ids = spec.properties.clone();
        let session = Sessions::default()
            .open_spec(&Failing::default(), &cache, spec)
            .expect("the spec compares nothing");
        let verifier = Failing {
            proves_alone: true,
            ..Failing::default()
        };
        let proved = session.lock().expect("a fresh session").prove(
            &Checker::new(&verifier, table()),
            &cache,
            &ids,
        );
        assert_eq!(verifier.asked.into_inner(), 4);
        assert!(
            proved.iter().map(|outcome| &outcome.id).eq(&ids),
            "{proved:?}"
        );
    }

    #[test]
    fn a_proved_refutation_stays_in_the_cache_for_good() {
        let proving = Failing {
            asked: 2.into(),
            proves_alone: true,
            ..Failing::default()
        };
        let checker = Checker::new(&proving, table());
        let answer = checker.unserved("", HELPED_LIMIT);
        assert!(answer.found);
        assert!(answer.by_lean);
    }

    #[test]
    fn a_hand_proof_that_induction_does_not_confirm_stays_out() {
        let dir = TempDir::new().expect("a temporary directory");
        let (spec, cache) = machine(&dir);
        let silent = Failing::default();
        let checker = Checker::new(&silent, table());
        let learned = vec!["s.n = s.n".to_string()];
        let facts = vec![learned[0].clone(), "s.n < 9".to_string()];
        let proved = (vec!["a"], learned);
        let found = closed(&checker, &cache, &spec, &["a", "b"], &facts, proved.clone());
        assert_eq!(found, proved);
    }
}
