//! Sessions for caller-supplied proofs.
//!
//! A session holds the property metadata once, so a retry carries only Lean. The
//! caller registers what it intends to prove, learns which properties the cache
//! has already settled, and then submits proofs by id until nothing is left
//! failing.
//!
//! Registering is also what makes the cache work in both directions: the key is
//! derived from the material the property is made of, so a proof written now is a
//! cache hit for a later run, and the reverse.

use std::{
    collections::{
        BTreeMap,
        BTreeSet,
        HashMap,
    },
    path::Path,
    sync::{
        Arc,
        Mutex,
        OnceLock,
        atomic::{
            AtomicBool,
            AtomicUsize,
            Ordering,
        },
    },
    thread,
    time::{
        Duration,
        Instant,
        SystemTime,
        UNIX_EPOCH,
    },
};

use formal_core::{
    goals::unsolved,
    hints::Table,
    lean_spec::{
        AID_SOURCE,
        Advice,
        Answer,
        Apart,
        Bound,
        Breaking,
        Broken,
        Clauses,
        Compared,
        Difference,
        Evaluated,
        Explored,
        Inductive,
        LeanSpec,
        Mutant,
        Mutation,
        NATIVE_BUDGET,
        Pair,
        RANKED_STATES,
        Ranking,
        Recorded,
        Refutation,
        STATE_BUDGET,
        Search,
        Second,
        Traced,
        WALK_SOURCE,
        cover,
        read_apart,
        read_evaluation,
        read_exploration,
        read_induction,
        read_mutation,
        read_search,
        read_separation,
        read_traces,
        unmarked,
    },
    lean_text::{
        key_text,
        screened,
    },
    proof_cache::sha256_hex,
    property::{
        PropertyResult,
        PropertySpec,
    },
};
use formal_lean::{
    audit::UNAUDITED,
    env::Env,
    lanes::in_parallel,
    logger::{
        Tag,
        log,
    },
    run::{
        Captured,
        TIMED_OUT,
    },
    verifier::{
        LeanError,
        LeanResult,
        check_syntax,
    },
};
use thiserror::Error;
use uuid::Uuid;

use crate::{
    cache::ProofCache,
    checker::{
        AUTO_TACTIC_TIMEOUT,
        Checker,
        Outcome,
        Settled,
        Submission,
        Together,
        Verifier,
        answered,
        can_cache,
        inductive_together,
        learned_together,
        same_failure,
    },
};

const LEARNING_BUDGET: Duration = Duration::from_mins(1);

const CONDITION_LIMIT: Duration = Duration::from_secs(8);

const BREAKING_BUDGET: Duration = Duration::from_secs(30);

const UNSETTLED_FOR: Duration = Duration::from_hours(1);

const EXPLORATION_TIMEOUT: Duration = Duration::from_mins(2);

const SEPARATION_TIMEOUT: Duration = Duration::from_secs(30);

/// What a trace that breaks an invariant shows.
const BROKEN: &str = "the invariant does not hold after these actions";

/// How long the walk that lists the states of a small machine may take.
const LISTING_LIMIT: Duration = Duration::from_mins(2);

/// How long that walk may take past the depth of an earlier walk, when the machine may be infinite.
const DEEPER_LIMIT: Duration = Duration::from_secs(10);

/// How long the check of a ranked proof may take for each state it covers.
const RANKED_CHECK_PER_STATE: Duration = Duration::from_millis(30);

/// How long the check of a ranked proof may take for each state and action it covers.
const RANKED_CHECK_PER_PAIR: Duration = Duration::from_millis(10);

/// The longest check of a ranked proof.
const RANKED_CHECK_LIMIT: Duration = Duration::from_mins(5);

/// How long an idle session survives, and the least it can be set to.
const DEFAULT_TTL: Duration = Duration::from_hours(1);

/// The floor `SESSION_TTL_MINUTES` is clamped to.
const MINIMUM_TTL: Duration = Duration::from_mins(1);

/// A proof was submitted for an id the session never registered.
#[derive(Clone, Debug, Error)]
#[error("Not registered in this session: {}", ids.join(", "))]
pub struct UnknownProperty {
    /// The ids that are not in the session, sorted.
    pub ids: Vec<String>,
}

/// Why the code's answers could not be compared with the spec's.
#[derive(Clone, Debug, Error)]
pub enum CompareError {
    /// The session compares no function under these names.
    #[error("Not compared in this session: {}", .0.join(", "))]
    Unknown(Vec<String>),
    /// The code gave a different number of answers than the spec has inputs.
    #[error("{function}: {answers} answers for {inputs} inputs")]
    Count {
        /// The function.
        function: String,
        /// How many answers the code gave.
        answers: usize,
        /// How many inputs the spec has.
        inputs: usize,
    },
    /// Lean did not print the spec's answers.
    #[error("Lean could not evaluate the inputs of the spec: {0}")]
    Evaluation(String),
    /// The spec imports a module that comes with Mathlib, which is not installed.
    #[error("The spec imports {0}, and Mathlib is not installed. Run: formal setup --mathlib")]
    NoMathlib(String),
    /// Lean gave no verdict on the spec, because formal could not run it.
    #[error("formal could not run Lean on the spec: {0}")]
    Unrun(String),
    /// Lean rejected the spec on its own.
    #[error("Lean rejected the spec: {}", .0.data)]
    Rejected(Box<LeanError>),
}

const LONGEST_REJECTION: usize = 300;

/// The cache key under which formal remembers that Lean accepted the spec `source` on its own.
#[must_use]
pub fn accepted_key(source: &str) -> String {
    sha256_hex(&format!("accepted spec\n{source}"))
}

fn lean_answered(alone: &LeanResult) -> bool {
    alone
        .first_error()
        .is_some_and(|error| of_lean(&error.data))
}

fn of_lean(error: &str) -> bool {
    error != TIMED_OUT && error != UNAUDITED
}

/// Why `alone`, Lean's verdict on the spec `source` from the file `spec` that reads `text`,
/// leaves nothing to check, or nothing when Lean accepted it.
#[must_use]
pub fn refusal(alone: &LeanResult, source: &str, text: &str, spec: &Path) -> Option<String> {
    if alone.success {
        return None;
    }
    let first = alone.first_error();
    if !lean_answered(alone) {
        let output = alone.output.trim();
        let why = match first {
            Some(error) if output.is_empty() => &error.data,
            _ => output,
        };
        return Some(format!("could not run Lean on the spec: {why}"));
    }
    first.map(|error| rejection(error, source, text, spec))
}

/// Where Lean's `error` lies in the spec `source` from the file `spec` that reads `text`, and
/// what it says.
#[must_use]
pub fn rejection(error: &LeanError, source: &str, text: &str, spec: &Path) -> String {
    let lines = u32::try_from(text.lines().count()).unwrap_or(u32::MAX);
    let place = match error.position() {
        _ if !source.starts_with(text) => format!("{} or a spec it imports", spec.display()),
        (Some(line), Some(col)) if line <= lines => format!("{}:{line}:{col}", spec.display()),
        _ => spec.display().to_string(),
    };
    let what: String = error
        .data
        .split("\n\n")
        .next()
        .unwrap_or_default()
        .chars()
        .take(LONGEST_REJECTION)
        .collect();
    let hint = Table::shipped()
        .ok()
        .and_then(|table| table.spec_hint_for(&error.data))
        .map(|hint| format!("\nhint: {hint}"))
        .unwrap_or_default();
    format!("Lean rejected the spec: {place}\n{what}{hint}")
}

fn accepted<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &LeanSpec,
) -> Result<(), CompareError> {
    let imported = format!("import Mathlib\n{}", spec.source);
    let keys = [
        accepted_key(&spec.key_source()),
        accepted_key(&key_text(&imported)),
    ];
    if keys
        .iter()
        .any(|key| cache.load::<serde_json::Value>(key).is_some())
    {
        return Ok(());
    }
    let alone = verifier.verify(&spec.source, None);
    let rejected = match alone.first_error() {
        _ if alone.success => {
            cache.save(&keys[0], &serde_json::json!({ "accepted": true }));
            return Ok(());
        }
        Some(error) if lean_answered(&alone) => Box::new(error.clone()),
        _ => return Ok(()),
    };
    if verifier.missing_import(&imported).is_some() {
        return Err(CompareError::Rejected(rejected));
    }
    let with_mathlib = verifier.verify(&imported, None);
    if with_mathlib.success {
        cache.save(&keys[1], &serde_json::json!({ "accepted": true }));
    }
    if with_mathlib.success || !lean_answered(&with_mathlib) {
        return Ok(());
    }
    Err(CompareError::Rejected(rejected))
}

/// What came of comparing the code's answers with the spec's.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Comparison {
    /// The functions whose code answers what the spec answers on every input, when there is one.
    pub matched: Vec<String>,
    /// The functions whose code differs, with the first input where it does.
    pub differed: Vec<Difference>,
    /// The functions with no input to compare, which therefore do not match.
    pub uncompared: Vec<String>,
    /// The functions with no answers that matched before, with the same spec, and whose code
    /// reads the same since.
    pub kept: Vec<String>,
}

/// What a cached proof actually established, so a caller can reject a mismatch.
///
/// The key covers the function, the kind and the formal statement — not the prose
/// that came with them. Two callers can therefore agree on a statement while
/// modelling it differently, so the modelling recorded when the proof was accepted
/// travels back with the hit rather than being taken on trust.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CacheHit {
    /// The property it settles.
    pub id: String,
    /// How it was described when it was proved.
    pub description: String,
    /// What kind of claim it was.
    pub kind: String,
    /// How the code was modelled in Lean.
    pub assumptions: Vec<String>,
}

/// Where an accepted proof came from.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Origin {
    /// It was already proved, before this session opened.
    Cache,
    /// The recovery chain produced it, not the caller.
    Recovered,
    /// The caller wrote it.
    Submitted,
}

impl Origin {
    /// How the wire spells it.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Cache => "cache",
            Self::Recovered => "recovered",
            Self::Submitted => "submitted",
        }
    }
}

/// One caller's run: what it means to prove, and how far it has got.
#[derive(Clone, Debug)]
pub struct Session {
    /// What the caller refers to it as.
    pub id: String,
    /// When it opened, for the idle timeout.
    pub created_at: Instant,
    /// The properties, in the order they were registered.
    pub specs: Vec<PropertySpec>,
    /// The cache key of each, by id.
    pub keys: HashMap<String, String>,
    /// The accepted Lean for each settled property, by id.
    pub verified: HashMap<String, String>,
    /// How many times each property has been submitted.
    pub attempts: HashMap<String, u32>,
    /// What the cache already knew, by id.
    pub hits: HashMap<String, CacheHit>,
    /// Ids reported rather than registered, because their source moved.
    pub stale: Vec<String>,
    /// Ids whose accepted proof came from the recovery chain.
    ///
    /// Without this a caller cannot tell whether its own tactic worked, and the
    /// proof that gets cached is the accepted one, not the submitted one.
    pub recovered: Vec<String>,
    /// The Lean spec every proof is checked against, when the session opened on one.
    pub lean_spec: Option<LeanSpec>,
    /// The inputs and the spec's answers for each compared function, once Lean printed them.
    pub evaluated: Vec<Evaluated>,
    /// The properties of the Lean spec the search found a counterexample to.
    pub refuted: Vec<Refutation>,
    /// The properties of the Lean spec where a hypothesis failed on each input the search drew.
    pub vacuous: Vec<String>,
    /// The properties of the Lean spec the search did not answer.
    pub unsearched: Vec<Unsearched>,
    /// The invariants the bounded check found to hold in every state up to its depth, and the
    /// liveness properties that held on a walk that reached every state.
    pub bounded: Vec<Bound>,
    /// The invariants a step can break from a state where they hold, with that state.
    pub not_inductive: Vec<NotInductive>,
    /// Invariants that are not inductive one by one, and are kept by every step together.
    pub inductive_together: Vec<String>,
    /// The actions of the machine that change no state the walk reached.
    pub idle: Vec<Idle>,
    /// The reachability properties some run satisfies, with its actions.
    pub reached: Vec<Reached>,
    /// The reachability properties the walk did not settle.
    pub unreached: Vec<Bound>,
    /// The properties whose walk stopped before its depth or gave no answer, and why.
    pub stopped: Vec<Stopped>,
    /// The goals the failed proofs left that the search shows false.
    pub dead_ends: Vec<DeadEnd>,
    /// The invariants left unproved, and how many actions each survives.
    pub symbolic: Vec<Symbolic>,
    /// The invariants formal learned, when a proof needed them.
    pub learned: Vec<String>,
    /// The compared functions whose inputs give the same answers for a changed function.
    pub too_few: Vec<Advice>,
    /// The properties that still pass the search when a compared function is changed.
    pub too_weak: Vec<Advice>,
    /// The operations of compared functions that Lean defines where the code may not.
    pub lints: Vec<Advice>,
    /// Each function of a second model formal compared with a function of this one, and what it
    /// found.
    pub paired: Vec<(Pair, SecondModel)>,
}

/// What formal found when it compared a function of this model with one of a second model.
#[derive(Clone, Debug, PartialEq)]
pub enum SecondModel {
    /// Lean proves that the two answer the same on every input.
    Proved,
    /// The search ran, with the inputs where the two answer apart.
    Searched(Apart),
    /// The search gave no answer.
    Unanswered,
}

const MUTANTS_SEARCHED: usize = 8;

/// An invariant that holds after any few actions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Symbolic {
    /// The property, as `<namespace>.<name>.always`.
    pub id: String,
    /// How many actions it survives.
    pub steps: u32,
}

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

/// An invariant a step breaks from a state where it holds, so its proof needs a stronger one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotInductive {
    /// The property, as `<namespace>.<name>.always`.
    pub id: String,
    /// The state where the invariant holds, as Lean prints it.
    pub state: String,
    /// The action, as Lean prints it.
    pub action: String,
    /// The state after the action, where the invariant does not hold.
    pub next: String,
}

#[derive(Default)]
struct Checked {
    evaluated: Vec<Evaluated>,
    refuted: Vec<Refutation>,
    vacuous: Vec<String>,
    unsearched: Vec<Unsearched>,
    not_inductive: Vec<NotInductive>,
    inductive_together: Vec<String>,
    walked: Walked,
}

#[derive(Default)]
struct Walked {
    refuted: Vec<Refutation>,
    bounded: Vec<Bound>,
    idle: Vec<Idle>,
    reached: Vec<Reached>,
    unreached: Vec<Bound>,
    stopped: Vec<Stopped>,
}

impl Session {
    /// Advise on how much the spec pins its compared functions down: the inputs that cannot
    /// tell a changed function from the spec's, the properties that still pass the search with
    /// one, and the operations Lean defines where the code may not. The advice fails nothing.
    fn weigh<V: Verifier>(&mut self, verifier: &V, cache: &ProofCache, mutation: Option<Mutation>) {
        let (Some(spec), Some(mutation)) = (&self.lean_spec, mutation) else {
            return;
        };
        let (too_few, differing) = sort_mutants(&mutation, &self.evaluated);
        let standing: Vec<&str> = spec
            .properties
            .iter()
            .map(String::as_str)
            .filter(|id| self.refuted.iter().all(|known| known.id != *id))
            .filter(|id| !self.vacuous.iter().any(|vacuous| vacuous == id))
            .collect();
        self.too_weak = weak(verifier, cache, spec, &differing, &standing);
        self.too_few = too_few;
        self.lints = mutation.lints;
    }

    fn spec(&self, property_id: &str) -> Option<&PropertySpec> {
        self.specs.iter().find(|spec| spec.id == property_id)
    }

    fn registered(&self, property_id: &str) -> bool {
        self.spec(property_id).is_some()
    }

    /// Where the accepted proof for a property came from.
    #[must_use]
    pub fn origin(&self, property_id: &str) -> Origin {
        if self.hits.contains_key(property_id) {
            return Origin::Cache;
        }
        if self.recovered.iter().any(|id| id == property_id) {
            Origin::Recovered
        } else {
            Origin::Submitted
        }
    }

    /// Whether the accepted proof of `id` came from the proof files `texts`, all of them together.
    #[must_use]
    pub fn came_from(&self, cache: &ProofCache, id: &str, texts: &[&str]) -> bool {
        let alone = match texts {
            [text] => self
                .verified
                .get(id)
                .is_some_and(|proof| key_text(proof) == key_text(text)),
            _ => false,
        };
        alone
            || self.lean_spec.as_ref().is_some_and(|spec| {
                cache
                    .load::<serde_json::Value>(&spec.files_key(id, texts))
                    .is_some()
            })
    }

    /// Remember that the proof files `texts` led to the accepted proof of `id`.
    pub fn keep_files(&self, cache: &ProofCache, id: &str, texts: &[&str]) {
        if self.verified.contains_key(id)
            && !self.came_from(cache, id, texts)
            && let Some(spec) = &self.lean_spec
        {
            cache.save(
                &spec.files_key(id, texts),
                &serde_json::json!({ "accepted": true }),
            );
        }
    }

    /// Put `id` back to work, although the cache keeps a proof of it.
    pub fn reopen(&mut self, id: &str) {
        self.verified.remove(id);
        self.hits.remove(id);
    }

    /// The properties nothing more needs to be done about.
    #[must_use]
    pub fn cached_ids(&self) -> Vec<&str> {
        self.settled(true)
    }

    /// The properties still wanting a proof.
    #[must_use]
    pub fn work_ids(&self) -> Vec<&str> {
        self.settled(false)
    }

    fn settled(&self, done: bool) -> Vec<&str> {
        self.specs
            .iter()
            .filter(|spec| self.verified.contains_key(&spec.id) == done)
            .map(|spec| spec.id.as_str())
            .collect()
    }

    /// Whether there is nothing left to prove and nothing left to rewrite.
    #[must_use]
    pub fn complete(&self) -> bool {
        self.work_ids().is_empty() && self.stale.is_empty()
    }

    /// Check submitted proofs, caching what Lean accepts.
    ///
    /// Ids already verified are skipped rather than re-checked — resubmitting the
    /// whole set after a partial failure is the natural thing for a caller to do,
    /// and it should not cost another Mathlib import per settled property.
    ///
    /// # Errors
    ///
    /// [`UnknownProperty`] naming every id the session never registered. Nothing
    /// is checked when one is present: a caller that has the wrong session or the
    /// wrong ids should learn that before paying for Lean.
    pub fn check<V: Verifier>(
        &mut self,
        checker: &Checker<'_, V>,
        cache: &ProofCache,
        proofs: &[(String, String)],
    ) -> Result<Vec<Outcome>, UnknownProperty> {
        let mut unknown: Vec<String> = proofs
            .iter()
            .filter(|(id, _)| !self.registered(id))
            .map(|(id, _)| id.clone())
            .collect();
        unknown.sort();
        unknown.dedup();
        if !unknown.is_empty() {
            return Err(UnknownProperty { ids: unknown });
        }

        let submissions: Vec<Submission> = proofs
            .iter()
            .filter(|(id, _)| !self.verified.contains_key(id))
            .map(|(id, lean)| Submission::new(id, lean))
            .collect();
        for submission in &submissions {
            *self.attempts.entry(submission.id.clone()).or_default() += 1;
        }
        if submissions.is_empty() {
            return Ok(Vec::new());
        }

        let outcomes: Vec<Outcome> = match &self.lean_spec {
            Some(spec) => checker.check_all_against(spec, &submissions, None),
            None => checker.check_batch(&submissions, None),
        };
        self.accept(checker, cache, &outcomes);
        Ok(outcomes)
    }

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
        let open: Vec<&str> = candidates
            .iter()
            .copied()
            .filter(|name| {
                let id = spec.always(name);
                ids.contains(&id) && proved.iter().all(|outcome| outcome.id != id)
            })
            .collect();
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
        let (closed, refuted) = self.by_states(checker, cache, spec, &open, &proved);
        self.refuted.extend(refuted);
        self.unsearched
            .retain(|lost| !self.refuted.iter().any(|refuted| refuted.id == lost.id));
        self.bounded
            .retain(|bound| !self.refuted.iter().any(|refuted| refuted.id == bound.id));
        proved.extend(closed);
        self.accept(checker, cache, &proved);
        proved
    }

    /// Prove each of `ids` with the proofs formal writes for it, on the lanes. One that got no
    /// answer beside the others gets a run alone.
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
        let lanes = checker.verifier().lanes().min(waiting.len());
        let beside = in_parallel(&waiting, lanes, |(id, attempts)| {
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

    /// The proofs formal writes for `id`, with the time that Lean may take for each.
    fn attempts<V: Verifier>(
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

    /// Prove the invariants in `open` that held on a small machine from the list of its states,
    /// but those that are in `proved` or refuted. The list also refutes those that fail in it.
    fn by_states<V: Verifier>(
        &self,
        checker: &Checker<'_, V>,
        cache: &ProofCache,
        spec: &LeanSpec,
        open: &[&str],
        proved: &[Outcome],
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
            .and_then(|file| listed(checker, cache, spec, &file, &spec.namespace, DEEPER_LIMIT));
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

    /// Each invariant in `waiting` whose drawn step starts at a state that Lean proves another of
    /// `standing` excludes.
    fn ruled_out<V: Verifier>(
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

    fn settle<'n, V: Verifier>(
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

    fn accept<V: Verifier>(
        &mut self,
        checker: &Checker<V>,
        cache: &ProofCache,
        outcomes: &[Outcome],
    ) {
        for outcome in outcomes {
            if !outcome.verified() {
                continue;
            }
            if let Some(spec) = self.lean_spec.as_mut() {
                ranged(checker.verifier(), cache, spec, &outcome.lean_code);
            }
            self.verified
                .insert(outcome.id.clone(), outcome.lean_code.clone());
            if outcome.recovered && !self.recovered.contains(&outcome.id) {
                self.recovered.push(outcome.id.clone());
            }
            if can_cache(outcome) {
                self.remember(cache, outcome);
            } else {
                log(
                    Tag::Cache,
                    &format!(
                        "{} verified but not cached — no evidence Lean accepted this proof",
                        outcome.id
                    ),
                );
            }
        }
    }

    /// Compare the code's answers, by function, with the spec's answers.
    ///
    /// # Errors
    ///
    /// [`CompareError`] when the session compares no such function, or when the
    /// code gave a different number of answers than the spec has inputs.
    pub fn compare(
        &self,
        cache: &ProofCache,
        answers: &[(String, Vec<serde_json::Value>)],
    ) -> Result<Comparison, CompareError> {
        let mut paired = Vec::new();
        let mut unknown = Vec::new();
        for (function, code) in answers {
            match self
                .evaluated
                .iter()
                .find(|spec| spec.function == *function)
            {
                Some(spec) => paired.push((spec, code)),
                None => unknown.push(function.clone()),
            }
        }
        if !unknown.is_empty() {
            return Err(CompareError::Unknown(unknown));
        }
        let mut comparison = Comparison::default();
        for (spec, code) in paired {
            if code.len() != spec.inputs.len() {
                return Err(CompareError::Count {
                    function: spec.function.clone(),
                    answers: code.len(),
                    inputs: spec.inputs.len(),
                });
            }
            match spec.first_difference(code) {
                Some(difference) => comparison.differed.push(difference),
                None if spec.inputs.is_empty() => {
                    comparison.uncompared.push(spec.function.clone());
                }
                None => comparison.matched.push(spec.function.clone()),
            }
        }
        if let Some(lean_spec) = &self.lean_spec {
            let differed = comparison.differed.iter().map(|found| &found.function);
            for (function, matched) in comparison
                .matched
                .iter()
                .map(|function| (function, true))
                .chain(differed.map(|function| (function, false)))
            {
                let unchanged = lean_spec
                    .compared
                    .iter()
                    .any(|compared| compared.function == *function && compared.unchanged());
                if let Some(key) = self.match_key(function).filter(|_| unchanged) {
                    cache.save(&key, &serde_json::json!({ "matched": matched }));
                }
            }
        }
        comparison.kept = self
            .kept(cache)
            .into_iter()
            .filter(|function| answers.iter().all(|(answered, _)| answered != function))
            .map(ToString::to_string)
            .collect();
        Ok(comparison)
    }

    /// Compare each function of this model with the function of `second` that names the same
    /// code, where `proved` lists the properties of `second` that Lean proves. Each input where
    /// the two answer apart joins the inputs of this model's function, so the code's answer says
    /// which model is wrong.
    pub fn pair<V: Verifier>(
        &mut self,
        verifier: &V,
        cache: &ProofCache,
        second: &Second,
        proved: &[String],
    ) {
        let Some(spec) = &self.lean_spec else {
            return;
        };
        let searched: Vec<&Pair> = second
            .pairs
            .iter()
            .filter(|pair| !proved.contains(&pair.id))
            .collect();
        let file = spec.apart(second, &searched);
        let key = versioned(&second.spec, "apart", &file);
        let found: BTreeMap<String, Apart> = fresh(cache, &key).unwrap_or_else(|| {
            let mut by_lean = true;
            let mut search = |spec: &LeanSpec, pairs: &[&Pair]| -> BTreeMap<String, Apart> {
                let file = spec.apart(second, pairs);
                let result = verifier.verify(&file, Some(SEPARATION_TIMEOUT));
                by_lean &= result.success || lean_answered(&result);
                let said = result.printed();
                let said: Vec<&str> = said.iter().map(String::as_str).collect();
                pairs
                    .iter()
                    .filter_map(|pair| Some((pair.first.clone(), read_apart(&pair.first, &said)?)))
                    .collect()
            };
            let mut found = if searched.is_empty() {
                BTreeMap::new()
            } else {
                search(spec, &searched)
            };
            let bounded = spec.bounded();
            let left: Vec<&Pair> = searched
                .iter()
                .copied()
                .filter(|pair| !found.contains_key(&pair.first) && bounded.contains(&pair.first))
                .collect();
            if !left.is_empty() {
                found.extend(search(&spec.without_bounds(&bounded), &left));
            }
            kept(cache, &key, Settled { found, by_lean })
        });
        self.paired = second
            .pairs
            .iter()
            .map(|pair| {
                let found = match found.get(&pair.first) {
                    _ if proved.contains(&pair.id) => SecondModel::Proved,
                    Some(apart) => SecondModel::Searched(apart.clone()),
                    None => SecondModel::Unanswered,
                };
                (pair.clone(), found)
            })
            .collect();
        for (pair, found) in &self.paired {
            let (SecondModel::Searched(apart), Some(evaluated)) = (
                found,
                self.evaluated
                    .iter_mut()
                    .find(|evaluated| evaluated.function == pair.first),
            ) else {
                continue;
            };
            for (input, answer, _) in &apart.apart {
                if !evaluated.inputs.contains(input) {
                    evaluated.inputs.push(input.clone());
                    evaluated.answers.push(answer.clone());
                }
            }
        }
    }

    fn match_key(&self, function: &str) -> Option<String> {
        let evaluated = self
            .evaluated
            .iter()
            .find(|evaluated| evaluated.function == function && !evaluated.inputs.is_empty())?;
        self.lean_spec
            .as_ref()?
            .match_key(function, &evaluated.inputs)
    }

    /// The compared functions whose last comparison with the same spec and the same file of
    /// code matched on the same inputs, while that file still reads the same.
    #[must_use]
    pub fn kept(&self, cache: &ProofCache) -> Vec<&str> {
        let Some(lean_spec) = &self.lean_spec else {
            return Vec::new();
        };
        lean_spec
            .compared
            .iter()
            .filter(|compared| compared.unchanged())
            .map(|compared| compared.function.as_str())
            .filter(|function| {
                self.match_key(function).is_some_and(|key| {
                    cache
                        .load::<serde_json::Value>(&key)
                        .is_some_and(|last| last["matched"] == true)
                })
            })
            .collect()
    }

    fn remember(&self, cache: &ProofCache, outcome: &Outcome) {
        let (Some(spec), Some(key)) = (self.spec(&outcome.id), self.keys.get(&outcome.id)) else {
            return;
        };
        let proved = self
            .lean_spec
            .as_ref()
            .map(|lean| lean.proved_key(&outcome.id, &outcome.lean_code));
        let result = PropertyResult {
            property_id: spec.id.clone(),
            description: spec.description.clone(),
            kind: spec.kind.clone(),
            function: spec.function.clone(),
            verified: true,
            lean_code: outcome.lean_code.clone(),
            lean_output: String::new(),
            retries: self
                .attempts
                .get(&outcome.id)
                .copied()
                .unwrap_or(1)
                .saturating_sub(1),
            status: "verified".to_string(),
            fidelity: "unchecked".to_string(),
            preconditions: spec.preconditions.clone(),
            assumptions: spec.assumptions.clone(),
            ..PropertyResult::default()
        };
        for key in std::iter::once(key).chain(&proved) {
            cache.save_trusted(key, &result);
        }
    }
}

/// The verified result the cache holds for `id` under `key`. When the proof names a property
/// whose body `key` leaves out, the result holds only under the key that covers that body, and
/// only when the proof found there has that key too.
fn cached_proof(
    cache: &ProofCache,
    lean_spec: Option<&LeanSpec>,
    id: &str,
    key: &str,
) -> Option<PropertyResult> {
    let verified = |key: &str| {
        cache
            .load_trusted::<PropertyResult>(key)
            .filter(|cached| cached.verified && check_syntax(&cached.lean_code).0)
    };
    let cached = verified(key)?;
    let Some(spec) = lean_spec else {
        return Some(cached);
    };
    let proved = spec.proved_key(id, &cached.lean_code);
    if proved == key {
        return Some(cached);
    }
    verified(&proved).filter(|found| spec.proved_key(id, &found.lean_code) == proved)
}

/// What the search found over the properties of a spec.
#[derive(Debug, Default)]
pub struct Found {
    /// The properties it found a counterexample to.
    pub refuted: Vec<Refutation>,
    /// The properties where a hypothesis failed on each input it drew.
    pub vacuous: Vec<String>,
    /// The properties it did not answer.
    pub unsearched: Vec<Unsearched>,
}

/// A property that the search for a counterexample did not answer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Unsearched {
    /// The property, as `<namespace>.<name>`.
    pub id: String,
    /// Why Lean gave no answer.
    pub why: NoAnswer,
}

impl std::fmt::Display for Unsearched {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "not searched for a counterexample: Lean {}", self.why)
    }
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

/// Why a Lean run gave no answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NoAnswer {
    /// It ran out of its time.
    Time,
    /// Lean stopped on this error.
    Error(String),
    /// Lean printed no answer.
    Silent,
}

impl NoAnswer {
    fn of(result: &LeanResult) -> Self {
        let named = |data: &str| result.errors.iter().any(|error| error.data == data);
        if named(TIMED_OUT) {
            return Self::Time;
        }
        if named(UNAUDITED) {
            return Self::Silent;
        }
        result
            .errors
            .iter()
            .map(|error| sentence(&error.data))
            .find(|said| !said.is_empty())
            .map_or(Self::Silent, Self::Error)
    }
}

/// The first line of a Lean message and the lines Lean indents under it, as one line.
fn sentence(message: &str) -> String {
    let mut lines = message.lines();
    let first = lines.next().unwrap_or_default();
    std::iter::once(first)
        .chain(lines.take_while(|line| line.starts_with(char::is_whitespace)))
        .flat_map(str::split_whitespace)
        .collect::<Vec<_>>()
        .join(" ")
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

impl std::fmt::Display for NoAnswer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Time => write!(f, "ran out of time"),
            Self::Error(error) => write!(f, "stopped on an error: {error}"),
            Self::Silent => write!(f, "printed no answer"),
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
enum Kept {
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
fn walked_in_full(bounded: &[Bound], stopped: &[Stopped], id: &str) -> bool {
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
fn explore<V: Verifier>(verifier: &V, cache: &ProofCache, spec: &LeanSpec) -> Walked {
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
            issue: "on this fair run, what the property promises never comes".to_string(),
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

/// Which invariants of `spec` a step can break from a state where they hold, and
/// whether those that can are kept by every step together.
///
/// Only the invariants the bounded check answered and nothing refuted are tested:
/// those are the ones Lean can decide and that hold. Only an answer Lean gave is
/// cached, and a test no drawn state reached gives none.
pub fn induct<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &LeanSpec,
    bounded: &[Bound],
    refuted: &[Refutation],
) -> (Vec<NotInductive>, Vec<String>) {
    let ids: Vec<&str> = bounded
        .iter()
        .map(|bound| bound.id.as_str())
        .filter(|id| refuted.iter().all(|refutation| refutation.id != *id))
        .collect();
    let induction = spec.induction(&ids);
    let key = |group: &[String]| {
        let group: Vec<&str> = group.iter().map(String::as_str).collect();
        spec.induction_key(&group)
    };
    let mut found: Vec<Option<Inductive>> = induction
        .groups
        .iter()
        .map(|group| {
            cache
                .load::<Tested>(&key(group))
                .map(|tested| tested.inductive)
        })
        .collect();
    if found.iter().any(Option::is_none) {
        let printed = verifier.verify(&induction.lean_code, None).printed();
        let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
        for (group, inductive) in read_induction(&induction, &printed) {
            cache.save(
                &key(&group),
                &Tested {
                    inductive: inductive.clone(),
                },
            );
            if let Some(slot) = induction.groups.iter().position(|known| *known == group) {
                found[slot] = Some(inductive);
            }
        }
    }
    let mut not_inductive = Vec::new();
    let mut together = Vec::new();
    for (group, inductive) in induction.groups.iter().zip(&found) {
        match (group.as_slice(), inductive) {
            (
                [id],
                Some(Inductive::Broken {
                    state,
                    action,
                    next,
                }),
            ) => not_inductive.push(NotInductive {
                id: id.clone(),
                state: state.clone(),
                action: action.clone(),
                next: next.clone(),
            }),
            ([_, _, ..], Some(Inductive::Kept)) => together.clone_from(group),
            _ => {}
        }
    }
    if not_inductive.is_empty() {
        together.clear();
    }
    (not_inductive, together)
}

/// The traces that refute some of `unexplored`, what the learner proves meanwhile, and how long the
/// learner's result waited for the search. The search ends once the learner proves all of `open`,
/// because no trace refutes a proved invariant.
fn search_beside_learning<'a, V: Verifier>(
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
fn beside<S: Send, L>(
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

struct Learning<'a> {
    proved: Vec<Outcome>,
    learned: Vec<String>,
    waiting: Vec<&'a str>,
    until: Instant,
    skipped: Vec<String>,
}

fn learning<'a, V: Verifier>(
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

struct Settling {
    proved: Vec<Outcome>,
    refuted: Vec<Refutation>,
    learned: Vec<String>,
    symbolic: Vec<Symbolic>,
    breaking: Vec<NotInductive>,
    ruled_out: Vec<String>,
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

fn survived<V: Verifier>(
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

#[derive(serde::Deserialize, serde::Serialize)]
struct Remembered<T> {
    found: T,
    until: Option<u64>,
}

fn now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |since| since.as_secs())
}

fn unsettled(cache: &ProofCache, key: &str) {
    let entry = Remembered {
        found: Vec::<String>::new(),
        until: Some(now() + UNSETTLED_FOR.as_secs()),
    };
    cache.save(key, &entry);
}

fn fresh<T: serde::de::DeserializeOwned>(cache: &ProofCache, key: &str) -> Option<T> {
    cache
        .load::<Remembered<T>>(key)
        .filter(|known| known.until.is_none_or(|until| now() < until))
        .map(|known| known.found)
}

fn remembered<T>(cache: &ProofCache, key: &str, ask: impl FnOnce() -> Settled<T>) -> T
where
    T: serde::Serialize + serde::de::DeserializeOwned,
{
    if let Some(found) = fresh(cache, key) {
        return found;
    }
    kept(cache, key, ask())
}

fn memory_key(spec: &LeanSpec) -> String {
    sha256_hex(&format!("formal_first memory\n{}", spec.namespace))
}

#[derive(Default, serde::Deserialize, serde::Serialize)]
struct Memory {
    goals: Vec<(u64, usize)>,
}

/// Give `spec` the declarations Lean reads in it under the imports of `proof`, from the cache or
/// from one Lean run. A run that fails gives none, so that each key under those imports covers
/// the whole spec.
fn ranged<V: Verifier>(verifier: &V, cache: &ProofCache, spec: &mut LeanSpec, proof: &str) {
    if !spec.needs_ranges(proof) {
        return;
    }
    let key = spec.ranges_key(proof);
    let Printed { printed } = cache.load(&key).unwrap_or_else(|| {
        let result = verifier.verify(&spec.ranges(proof), None);
        if !result.success {
            return Printed::default();
        }
        let printed = Printed {
            printed: result.printed(),
        };
        cache.save(&key, &printed);
        printed
    });
    let printed: Vec<&str> = printed.iter().flat_map(|message| message.lines()).collect();
    spec.add_ranges(proof, &printed);
}

#[derive(Default, serde::Deserialize, serde::Serialize)]
struct Printed {
    printed: Vec<String>,
}

fn recall_memory<V: Verifier>(checker: &Checker<'_, V>, cache: &ProofCache, spec: &LeanSpec) {
    let memory: Memory = cache.load(&memory_key(spec)).unwrap_or_default();
    checker.recall(memory.goals);
}

fn keep_memory<V: Verifier>(checker: &Checker<'_, V>, cache: &ProofCache, spec: &LeanSpec) {
    let memory = Memory {
        goals: checker.memory(),
    };
    cache.save(&memory_key(spec), &memory);
}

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

fn kept<T: serde::Serialize>(cache: &ProofCache, key: &str, settled: Settled<T>) -> T {
    let entry = Remembered {
        found: settled.found,
        until: (!settled.by_lean).then(|| now() + UNSETTLED_FOR.as_secs()),
    };
    cache.save(key, &entry);
    entry.found
}

fn versioned(spec: &LeanSpec, what: &str, text: &str) -> String {
    let text = format!("{}\n{text}", env!("CARGO_PKG_VERSION"));
    spec.whole_key(what, &text)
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
    let ranking: Ranking = remembered(cache, &key, || checker.ranking(file, name, limit))?;
    let states = u32::try_from(ranking.entries.len()).unwrap_or(u32::MAX);
    let timeout = RANKED_CHECK_PER_STATE
        .saturating_mul(states)
        .saturating_add(RANKED_CHECK_PER_PAIR.saturating_mul(ranking.pairs()))
        .clamp(AUTO_TACTIC_TIMEOUT, RANKED_CHECK_LIMIT);
    Some((ranking, timeout))
}

fn by_induction<V: Verifier>(
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    spec: &LeanSpec,
    candidates: &[&str],
    limit: Option<Duration>,
) -> Vec<Outcome> {
    let together = |names: &[&str]| Together {
        limit,
        ..inductive_together(spec, names)
    };
    let key = versioned(spec, "inductive set", &spec.steps(candidates).lean_code);
    let kept = remembered(cache, &key, || {
        checker.kept(spec, candidates, &|left| Some(together(left)))
    });
    if kept.is_empty() {
        return Vec::new();
    }
    let names: Vec<&str> = kept.iter().map(String::as_str).collect();
    checker
        .prove_together(&together(&names))
        .into_iter()
        .filter(Outcome::verified)
        .collect()
}

#[derive(serde::Deserialize, serde::Serialize)]
struct Tested {
    inductive: Inductive,
}

#[derive(serde::Deserialize, serde::Serialize)]
struct Answered {
    explored: Explored,
}

/// The properties of `spec` that have a counterexample, and those where a hypothesis failed on
/// each input the search drew, from the cache or from Lean.
///
/// The search only advises: a property it cannot test, or a Lean that never
/// ran, refutes nothing. Only a search Lean answered is cached. A run that ended at the time limit
/// is not tried again for an hour under the same limit.
pub fn search<V: Verifier>(verifier: &V, cache: &ProofCache, spec: &LeanSpec) -> Found {
    let keys: Vec<String> = spec
        .properties
        .iter()
        .map(|id| spec.search_key(id))
        .collect();
    let found = searched(verifier, cache, spec, &keys, |spec, missing| {
        let ids: Vec<&str> = missing
            .iter()
            .map(|&at| spec.properties[at].as_str())
            .collect();
        spec.search(&ids)
    });
    let mut answer = Found::default();
    for (id, found) in spec.properties.iter().zip(found) {
        let why = match found {
            Ok(Answer::Refuted(refutation)) => {
                answer.refuted.push(refutation);
                continue;
            }
            Ok(Answer::Vacuous) => {
                answer.vacuous.push(id.clone());
                continue;
            }
            Ok(Answer::Unrefuted) => continue,
            Ok(Answer::Untested { said }) => NoAnswer::Error(sentence(&said)),
            Ok(Answer::Silent) => NoAnswer::Silent,
            Err(lost) => lost,
        };
        answer.unsearched.push(Unsearched {
            id: id.clone(),
            why,
        });
    }
    answer
}

/// A search alone in its file gets at least this part of the time of one check, because Lean needs
/// some of it to start.
const SHORTEST_SHARE: u32 = 6;

/// Whether Lean ran out of time or died before the end of the file.
fn unfinished(result: &LeanResult) -> bool {
    NoAnswer::of(result) == NoAnswer::Time
        || result.errors.iter().any(|error| error.data == UNAUDITED)
}

fn cut_short(result: &LeanResult, answers: &[Answer]) -> bool {
    unfinished(result) || answers.iter().all(|answer| *answer == Answer::Silent)
}

/// The answer of each search under `keys`, from the cache or from one Lean run of the file
/// `search` builds for those the cache misses, or why it has none. Only an answer Lean gave is
/// cached.
///
/// When Lean does not reach the end of that file, each search runs again in a file of its own.
/// Those runs share the time of one check, so that a slow one leaves time for the rest.
fn searched<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &LeanSpec,
    keys: &[String],
    search: impl Fn(&LeanSpec, &[usize]) -> Search + Sync,
) -> Vec<Result<Answer, NoAnswer>> {
    let late = sha256_hex(&format!(
        "lean-spec-search-late:{}:{}",
        verifier.limit().as_secs(),
        keys.join(",")
    ));
    let mut found: Vec<Result<Answer, NoAnswer>> = keys
        .iter()
        .map(|key| cache.load(key).ok_or(NoAnswer::Silent))
        .collect();
    let open = |found: &[Result<Answer, NoAnswer>]| -> Vec<usize> {
        (0..keys.len()).filter(|&at| found[at].is_err()).collect()
    };
    let missing = open(&found);
    if missing.is_empty() {
        return found;
    }
    if let Some(timed_out) = fresh::<Vec<usize>>(cache, &late) {
        for at in missing {
            if timed_out.contains(&at) {
                found[at] = Err(NoAnswer::Time);
            }
        }
        return found;
    }
    let run = |spec: &LeanSpec, asked: &[usize], limit: Option<Duration>| {
        let search = search(spec, asked);
        let result = verifier.verify(&search.lean_code, limit);
        let answers = read_search(&search, &result.said());
        (result, answers)
    };
    let keep = |found: &mut Vec<Result<Answer, NoAnswer>>, asked: &[usize], answers: &[Answer]| {
        for (&at, answer) in asked.iter().zip(answers) {
            if found[at].is_err() && *answer != Answer::Silent {
                cache.save(&keys[at], answer);
                found[at] = Ok(answer.clone());
            }
        }
    };
    let (result, answers) = run(spec, &missing, None);
    for &at in &missing {
        found[at] = Err(NoAnswer::of(&result));
    }
    keep(&mut found, &missing, &answers);
    if !cut_short(&result, &answers) {
        return found;
    }
    let left = open(&found);
    let mut again = vec![None];
    if unfinished(&result) && left.len() > 1 {
        again.extend(left.iter().copied().map(Some));
    }
    let lanes = verifier.lanes().max(1);
    let waiting = AtomicUsize::new(again.len() - 1);
    let started = Instant::now();
    let read = in_parallel(&again, lanes + 1, |alone| {
        let Some(at) = *alone else {
            let mut answers = run(&spec.bare(), &left, None).1;
            for answer in &mut answers {
                if matches!(answer, Answer::Untested { .. }) {
                    *answer = Answer::Silent;
                }
            }
            return (None, answers);
        };
        let turns = waiting.fetch_sub(1, Ordering::Relaxed).div_ceil(lanes);
        let time = verifier.limit().saturating_sub(started.elapsed());
        if time.is_zero() {
            return (Some(NoAnswer::Time), Vec::new());
        }
        let share = time / u32::try_from(turns).unwrap_or(u32::MAX);
        let least = verifier.limit() / SHORTEST_SHARE;
        let (result, answers) = run(spec, &[at], Some(share.max(least).min(time)));
        (Some(NoAnswer::of(&result)), answers)
    });
    for (alone, (lost, answers)) in again.iter().zip(read).rev() {
        if let (Some(at), Some(lost)) = (*alone, lost) {
            found[at] = Err(lost);
            keep(&mut found, &[at], &answers);
        } else {
            keep(&mut found, &left, &answers);
        }
    }
    let open = open(&found);
    if unfinished(&result) && !open.is_empty() {
        let entry = Settled {
            found: open
                .into_iter()
                .filter(|&at| found[at] == Err(NoAnswer::Time))
                .collect::<Vec<usize>>(),
            by_lean: false,
        };
        kept(cache, &late, entry);
    }
    found
}

/// A goal a failed proof leaves, with values that make it false.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeadEnd {
    /// The property the proof is for.
    pub id: String,
    /// Which goal: its case, its place among the goals, or the only one.
    pub goal: String,
    /// The values, and what does not hold for them.
    pub refutation: Refutation,
}

impl std::fmt::Display for DeadEnd {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "dead end: {} fails for {}",
            self.goal,
            self.refutation.counterexample.join(", ")
        )?;
        if !self.refutation.issue.is_empty() {
            write!(f, " ({})", self.refutation.issue)?;
        }
        write!(
            f,
            ". No tactic proves it, so go back to the step that made it."
        )
    }
}

/// The goals that `outcomes` leave unsolved and that Plausible shows false, all searched in
/// one Lean run. Each failed proof runs once more, so that its goals print with the types of
/// their coercions and numerals. A goal whose text would run code is not searched.
pub fn dead_ends<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &LeanSpec,
    outcomes: &[Outcome],
) -> Vec<DeadEnd> {
    let mut goals: Vec<(&Outcome, String, String)> = Vec::new();
    for (at, outcome) in outcomes.iter().enumerate() {
        let known = outcomes[..at]
            .iter()
            .any(|earlier| same_failure(earlier, outcome));
        if known || unsolved(&outcome.error).is_empty() {
            continue;
        }
        let Some(error) = typed_goals(verifier, cache, spec, outcome) else {
            continue;
        };
        let unsolved = unsolved(&error);
        let count = unsolved.len();
        for (at, goal) in unsolved.into_iter().enumerate() {
            if screened(&goal.proposition).is_some() {
                continue;
            }
            let name = match goal.case {
                Some(case) => format!("case {case}"),
                None if count == 1 => "the goal".to_string(),
                None => format!("goal {}", at + 1),
            };
            goals.push((outcome, name, goal.proposition));
        }
    }
    let keys: Vec<String> = goals
        .iter()
        .map(|(_, _, proposition)| spec.goal_key(proposition))
        .collect();
    let found = searched(verifier, cache, spec, &keys, |spec, missing| {
        let propositions: Vec<&str> = missing.iter().map(|&at| goals[at].2.as_str()).collect();
        spec.goal_search(&propositions)
    });
    goals
        .into_iter()
        .zip(found)
        .filter_map(|((failed, goal, _), found)| match found {
            Ok(Answer::Refuted(refutation)) => Some((failed, goal, refutation)),
            _ => None,
        })
        .flat_map(|(failed, goal, refutation)| {
            outcomes
                .iter()
                .filter(move |outcome| same_failure(failed, outcome))
                .map(move |outcome| DeadEnd {
                    id: outcome.id.clone(),
                    goal: goal.clone(),
                    refutation: refutation.clone(),
                })
        })
        .collect()
}

fn typed_goals<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &LeanSpec,
    outcome: &Outcome,
) -> Option<String> {
    let file = spec.typed_goals(&outcome.id, &outcome.lean_code);
    let key = sha256_hex(&format!("lean-spec-typed-goals:{}", key_text(&file)));
    if let Some(typed) = cache.load::<Typed>(&key) {
        return Some(typed.unsolved);
    }
    let typed = Typed {
        unsolved: verifier
            .verify(&file, None)
            .errors
            .into_iter()
            .map(|error| error.data)
            .find(|data| !unsolved(data).is_empty())?,
    };
    cache.save(&key, &typed);
    Some(typed.unsolved)
}

/// The `unsolved goals` error of a failed proof, with the types of its coercions and numerals.
#[derive(serde::Deserialize, serde::Serialize)]
struct Typed {
    unsolved: String,
}

fn mutate<V: Verifier>(verifier: &V, cache: &ProofCache, spec: &LeanSpec) -> Option<Mutation> {
    let functions = spec.mutable();
    if functions.is_empty() {
        return None;
    }
    let file = spec.mutation(&functions);
    let mutation: Mutation = remembered(cache, &versioned(spec, "mutation", &file), || {
        let result = verifier.verify(&file, None);
        let printed = result.printed();
        let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
        let found = read_mutation(&printed);
        Settled {
            by_lean: result.success || !found.mutants.is_empty() || answered(&result),
            found,
        }
    });
    Some(mutation)
}

/// The mutants no input tells apart, one per function, and the mutants the inputs tell apart,
/// at most [`MUTANTS_SEARCHED`] of them. Without a search that answered, a mutant with the
/// function's answers on the drawn inputs is one no input tells apart.
#[must_use]
pub fn sort_mutants<'a>(
    mutation: &'a Mutation,
    evaluated: &[Evaluated],
) -> (Vec<Advice>, Vec<&'a Mutant>) {
    let mut too_few: Vec<Advice> = Vec::new();
    let mut differing: Vec<&Mutant> = Vec::new();
    for mutant in &mutation.mutants {
        let Some(evaluated) = evaluated.iter().find(|evaluated| {
            evaluated.function == mutant.function && !evaluated.inputs.is_empty()
        }) else {
            continue;
        };
        let same = evaluated
            .same
            .as_ref()
            .map_or(mutant.same, |same| same.contains(&mutant.index));
        if same {
            if too_few.iter().all(|known| known.subject != mutant.function) {
                too_few.push(Advice {
                    subject: mutant.function.clone(),
                    said: format!("inputs too few: {} gives the same answers", mutant.said),
                });
            }
        } else {
            differing.push(mutant);
        }
    }
    differing.truncate(MUTANTS_SEARCHED);
    (too_few, differing)
}

fn weak<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &LeanSpec,
    mutants: &[&Mutant],
    standing: &[&str],
) -> Vec<Advice> {
    if mutants.is_empty() || standing.is_empty() {
        return Vec::new();
    }
    let pairs: Vec<(&str, u32)> = mutants
        .iter()
        .map(|mutant| (mutant.function.as_str(), mutant.index))
        .collect();
    let aided = spec.weak_search(&pairs, standing).lean_code;
    let key = versioned(spec, "weak", &format!("{AID_SOURCE}\n{aided}"));
    let passed: Vec<String> = remembered(cache, &key, || {
        let run = |spec: &LeanSpec| {
            let search = spec.weak_search(&pairs, standing);
            let result = verifier.verify(&search.lean_code, None);
            let read = read_search(&search, &result.said());
            (search, result, read)
        };
        let aided = run(spec);
        let bare = cut_short(&aided.1, &aided.2);
        let (search, result, read) = if bare { run(&spec.bare()) } else { aided };
        let by_lean =
            !bare && (answered(&result) || read.iter().any(|answer| *answer != Answer::Silent));
        let erred: Vec<u32> = result
            .messages()
            .into_iter()
            .filter(|message| message.severity == "error")
            .filter_map(|message| message.position().0)
            .collect();
        let found = search
            .lines
            .iter()
            .zip(read)
            .filter(|((_, line), answer)| *answer == Answer::Unrefuted && !erred.contains(line))
            .map(|((id, _), _)| id.clone())
            .collect();
        Settled { found, by_lean }
    });
    standing
        .iter()
        .filter_map(|id| {
            let mutant = (0..mutants.len())
                .find(|position| passed.contains(&LeanSpec::weak_id(id, *position)))
                .map(|position| mutants[position])?;
            Some(Advice {
                subject: (*id).to_string(),
                said: format!(
                    "too weak: no counterexample when {} uses {}",
                    mutant.function, mutant.said
                ),
            })
        })
        .collect()
}

struct Fetched {
    evaluated: Evaluated,
    cached: bool,
}

/// The inputs of each function `spec` compares, and the spec's answer to each.
///
/// The cache answers for a spec text it has seen; Lean evaluates the rest, in
/// one run. When Lean cannot evaluate a function at the bounds of its `<name>.valid`, `spec`
/// stops drawing there, and the cache remembers that it did, for an hour when Lean ran out of time
/// or died.
///
/// # Errors
///
/// [`CompareError::Evaluation`] when Lean did not print the answers, and
/// [`CompareError::Unrun`] when formal could not run Lean.
fn answer<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &mut LeanSpec,
) -> Result<Vec<Fetched>, CompareError> {
    let bounded = spec.bounded();
    if bounded.is_empty() {
        return answers(verifier, cache, spec, None);
    }
    let functions: Vec<&str> = spec
        .compared
        .iter()
        .map(|compared| compared.function.as_str())
        .collect();
    let key = versioned(spec, "without bounds", &spec.evaluation(&functions));
    if let Some(unbounded) = fresh::<Vec<String>>(cache, &key) {
        *spec = spec.without_bounds(&unbounded);
        return answers(verifier, cache, spec, None);
    }
    let mut by_lean = match answers(verifier, cache, spec, Some(SEPARATION_TIMEOUT)) {
        Ok(found) => return Ok(found),
        Err(error) => settles(&error),
    };
    let mut unbounded = Vec::new();
    for function in bounded {
        let alone: Vec<&Compared> = spec
            .compared
            .iter()
            .filter(|compared| compared.function == function)
            .collect();
        if let Err(error) = answers_of(verifier, spec, &alone, Some(SEPARATION_TIMEOUT)) {
            by_lean &= settles(&error);
            unbounded.push(function);
        }
    }
    let plain = spec.without_bounds(&unbounded);
    let found = answers(verifier, cache, &plain, None)?;
    kept(
        cache,
        &key,
        Settled {
            found: unbounded,
            by_lean,
        },
    );
    *spec = plain;
    Ok(found)
}

fn settles(error: &CompareError) -> bool {
    match error {
        CompareError::Unrun(_) => false,
        CompareError::Evaluation(said) => of_lean(said),
        _ => true,
    }
}

fn answers_of<V: Verifier>(
    verifier: &V,
    spec: &LeanSpec,
    compared: &[&Compared],
    timeout: Option<Duration>,
) -> Result<Vec<Evaluated>, CompareError> {
    let functions: Vec<&str> = compared
        .iter()
        .map(|compared| compared.function.as_str())
        .collect();
    let result = verifier.verify(&spec.evaluation(&functions), timeout);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    read_evaluation(compared, &printed).map_err(|unread| {
        unprinted(
            &result,
            unread,
            CompareError::Evaluation,
            CompareError::Unrun,
        )
    })
}

fn answers<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &LeanSpec,
    timeout: Option<Duration>,
) -> Result<Vec<Fetched>, CompareError> {
    let found: Vec<Option<Evaluated>> = spec
        .compared
        .iter()
        .map(|compared| {
            fresh::<Evaluated>(cache, &spec.answers_key(&compared.function)).map(|evaluated| {
                Evaluated {
                    code: compared.code.clone(),
                    ..evaluated
                }
            })
        })
        .collect();
    let missing: Vec<&Compared> = spec
        .compared
        .iter()
        .zip(&found)
        .filter(|(_, found)| found.is_none())
        .map(|(compared, _)| compared)
        .collect();
    let mut read = if missing.is_empty() {
        Vec::new()
    } else {
        answers_of(verifier, spec, &missing, timeout)?
    }
    .into_iter();
    Ok(found
        .into_iter()
        .filter_map(|found| {
            let cached = found.is_some();
            let evaluated = found.or_else(|| read.next())?;
            Some(Fetched { evaluated, cached })
        })
        .collect())
}

fn separate<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &LeanSpec,
    answered: &[Fetched],
) -> Vec<Evaluated> {
    let mutable = spec.mutable();
    let separable: Vec<&str> = answered
        .iter()
        .filter(|answered| !answered.cached)
        .map(|answered| answered.evaluated.function.as_str())
        .filter(|function| mutable.contains(function))
        .collect();
    let separation = (!separable.is_empty())
        .then(|| verifier.verify(&spec.separation(&separable), Some(SEPARATION_TIMEOUT)));
    let by_lean = separation
        .as_ref()
        .is_none_or(|result| result.success || lean_answered(result));
    let said = separation
        .map(|result| result.printed())
        .unwrap_or_default();
    let said: Vec<&str> = said.iter().map(String::as_str).collect();
    answered
        .iter()
        .map(|answered| {
            let mut evaluated = answered.evaluated.clone();
            if answered.cached {
                return evaluated;
            }
            if let Some(separated) = read_separation(&evaluated.function, &said) {
                for (input, answer) in separated.added {
                    evaluated.inputs.push(input);
                    evaluated.answers.push(answer);
                }
                evaluated.same = Some(separated.same);
            }
            let key = spec.answers_key(&evaluated.function);
            kept(
                cache,
                &key,
                Settled {
                    found: evaluated,
                    by_lean,
                },
            )
        })
        .collect()
}

/// One step of a trace recorded from the real system.
#[derive(Clone, Debug, PartialEq, serde::Deserialize)]
#[serde(try_from = "serde_json::Map<String, serde_json::Value>")]
pub struct Step {
    /// The action, in the JSON formal prints for the spec's actions, or nothing when the log
    /// does not say which one the system took.
    pub action: Option<serde_json::Value>,
    /// What the system recorded of the state after the action, or nothing.
    pub state: Option<serde_json::Value>,
}

impl TryFrom<serde_json::Map<String, serde_json::Value>> for Step {
    type Error = String;

    fn try_from(
        mut fields: serde_json::Map<String, serde_json::Value>,
    ) -> Result<Self, Self::Error> {
        let action = fields.remove("action");
        let state = fields.remove("state");
        match fields.keys().next() {
            Some(other) if action.is_none() => Err(format!(
                "a step without an `action` can hold a `state` only, and this one holds `{other}`"
            )),
            _ => Ok(Self { action, state }),
        }
    }
}

/// The first step of a trace where the spec reaches another state than the one recorded.
#[derive(Clone, Debug, PartialEq)]
pub struct Departure {
    /// The trace, counted from 0.
    pub trace: usize,
    /// The step, counted from 0.
    pub step: usize,
    /// The action of that step. When `searched`, one of those formal tried.
    pub action: serde_json::Value,
    /// Whether formal chose the action of this step or of one before it, and no choice fits.
    pub searched: bool,
    /// The state the spec reaches.
    pub spec: serde_json::Value,
    /// The state the trace records.
    pub recorded: serde_json::Value,
}

/// What formal could not compare on a trace the spec allows.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Partial {
    /// The trace, counted from 0.
    pub trace: usize,
    /// How many steps the trace has.
    pub steps: usize,
    /// How many of them record no state.
    pub stateless: usize,
    /// Each field a recorded state leaves out, with the number of states that do.
    pub left_out: BTreeMap<String, usize>,
    /// The functions, which are compared at the recorded arguments only.
    pub functions: BTreeSet<String>,
    /// An action that explains each step that names none. Others can explain it too.
    pub chosen: BTreeMap<usize, serde_json::Value>,
}

/// What came of checking traces against the spec.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct TraceCheck {
    /// The traces whose every recorded value is the one the spec reaches.
    pub allowed: Vec<usize>,
    /// What the allowed traces left out, for each one that left out something.
    pub partial: Vec<Partial>,
    /// The traces where a recorded value is another one, each with its first departure.
    pub departed: Vec<Departure>,
    /// The traces that record no value of any state, so that formal compared nothing.
    pub unrecorded: Vec<usize>,
    /// The traces with too many ways to explain the steps that name no action, each with the
    /// step where formal stopped.
    pub unsettled: Vec<(usize, usize)>,
}

impl TraceCheck {
    /// How many traces were checked.
    #[must_use]
    pub fn total(&self) -> usize {
        self.allowed.len() + self.departed.len() + self.unrecorded.len() + self.unsettled.len()
    }
}

/// Why traces could not be checked against the spec.
#[derive(Clone, Debug, Error)]
pub enum TraceError {
    /// The spec has no `init`, no computable `step` over a named action type, or no invariant
    /// or temporal property.
    #[error(
        "The spec has no machine to check a trace against: it needs `init`, a computable `step` \
         over a named action type, and an invariant or a temporal property"
    )]
    NoMachine,
    /// Lean could not read the actions of one trace.
    #[error("Trace {trace}: Lean could not read its actions: {reason}")]
    Unread {
        /// The trace, counted from 0.
        trace: usize,
        /// What Lean said.
        reason: String,
    },
    /// Lean could not read what a state of one trace records of a function.
    #[error("Trace {trace}: Lean could not read its states: {reason}")]
    Misread {
        /// The trace, counted from 0.
        trace: usize,
        /// What Lean said.
        reason: String,
    },
    /// A step names no action, and formal has none to try.
    #[error(
        "Trace {trace}: step {step} names no action, and formal has no list of actions to try: \
         define `<Action>.samples`"
    )]
    NoCandidates {
        /// The trace, counted from 0.
        trace: usize,
        /// The step, counted from 0.
        step: usize,
    },
    /// Lean did not print the states.
    #[error("Lean could not run the spec on the traces: {0}")]
    Evaluation(String),
    /// formal could not run Lean.
    #[error("formal could not run Lean on the spec: {0}")]
    Unrun(String),
}

fn unprinted<E>(
    result: &LeanResult,
    unread: String,
    evaluation: fn(String) -> E,
    unrun: fn(String) -> E,
) -> E {
    if result.success {
        evaluation(unread)
    } else {
        result.first_error().map_or_else(
            || unrun(result.output.clone()),
            |error| evaluation(error.data.clone()),
        )
    }
}

/// How many traces with a step that names no action share a Lean run. Each can take the whole
/// budget, and one run ends after 2 minutes.
const SEARCHED_TOGETHER: usize = 8;

/// Check each trace against the spec: run `step` from `init` along its actions, and compare
/// each recorded value with the one the spec reaches. The states of each trace are cached, and
/// the traces the cache misses run in one Lean file.
///
/// # Errors
///
/// The [`TraceError`] that says why the traces could not be checked.
pub fn check_traces<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &LeanSpec,
    traces: &[Vec<Step>],
) -> Result<TraceCheck, TraceError> {
    if !spec.traceable() {
        return Err(TraceError::NoMachine);
    }
    if spec.known_actions().is_none()
        && let Some((trace, step)) = traces.iter().enumerate().find_map(|(i, trace)| {
            let step = trace.iter().position(|step| step.action.is_none())?;
            Some((i, step))
        })
    {
        return Err(TraceError::NoCandidates { trace, step });
    }
    let recorded: Vec<Recorded> = traces
        .iter()
        .map(|trace| {
            Recorded::new(
                trace
                    .iter()
                    .map(|step| (step.action.as_ref(), step.state.as_ref())),
            )
        })
        .collect();
    let keys: Vec<String> = recorded.iter().map(|trace| spec.trace_key(trace)).collect();
    let mut answers: Vec<Option<Traced>> = keys.iter().map(|key| cache.load(key)).collect();
    let (searched, named): (Vec<usize>, Vec<usize>) = (0..traces.len())
        .filter(|&i| answers[i].is_none())
        .partition(|&i| recorded[i].hides);
    let runs: Vec<Vec<usize>> = std::iter::once(named)
        .chain(searched.chunks(SEARCHED_TOGETHER).map(<[usize]>::to_vec))
        .filter(|run| !run.is_empty())
        .collect();
    let read = in_parallel(&runs, verifier.lanes(), |run| {
        let asked: Vec<&Recorded> = run.iter().map(|&i| &recorded[i]).collect();
        let result = verifier.verify(&spec.trace_check(&asked), None);
        let printed = result.printed();
        let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
        let read = read_traces(asked.len(), &printed).map_err(|unread| {
            unprinted(&result, unread, TraceError::Evaluation, TraceError::Unrun)
        })?;
        for (&i, traced) in run.iter().zip(&read) {
            if matches!(traced, Traced::States { .. } | Traced::TooMany(_)) {
                cache.save(&keys[i], traced);
            }
        }
        Ok(read)
    });
    for (run, read) in runs.iter().zip(read) {
        for (&i, found) in run.iter().zip(read?) {
            answers[i] = Some(found);
        }
    }
    let mut check = TraceCheck::default();
    for (trace, (steps, traced)) in traces.iter().zip(answers.into_iter().flatten()).enumerate() {
        match traced {
            Traced::States { states, taken } => {
                compare_trace(&mut check, trace, steps, &states, &taken);
            }
            Traced::TooMany(step) => check.unsettled.push((trace, step)),
            Traced::Unread(reason) => return Err(TraceError::Unread { trace, reason }),
            Traced::Misread(reason) => return Err(TraceError::Misread { trace, reason }),
        }
    }
    Ok(check)
}

fn compare_trace(
    check: &mut TraceCheck,
    trace: usize,
    steps: &[Step],
    states: &[serde_json::Value],
    taken: &[serde_json::Value],
) {
    let mut partial = Partial {
        trace,
        steps: steps.len(),
        ..Partial::default()
    };
    let mut compared = 0;
    let unexplained = (states.len() < steps.len()).then(|| states.len() - 1);
    for (at, (step, state)) in steps.iter().zip(states).enumerate() {
        if step.action.is_none() {
            partial.chosen.insert(at, taken[at].clone());
        }
        let Some(recorded) = &step.state else {
            partial.stateless += 1;
            continue;
        };
        let coverage = cover(state, recorded);
        if !coverage.same || unexplained == Some(at) {
            check.departed.push(Departure {
                trace,
                step: at,
                action: step.action.clone().unwrap_or_else(|| taken[at].clone()),
                searched: !partial.chosen.is_empty(),
                spec: unmarked(state),
                recorded: recorded.clone(),
            });
            return;
        }
        compared += coverage.compared;
        partial.functions.extend(coverage.functions);
        for field in coverage.left_out {
            *partial.left_out.entry(field).or_default() += 1;
        }
    }
    if compared == 0 && !steps.is_empty() {
        check.unrecorded.push(trace);
        return;
    }
    check.allowed.push(trace);
    if partial.stateless > 0
        || !partial.left_out.is_empty()
        || !partial.functions.is_empty()
        || !partial.chosen.is_empty()
    {
        check.partial.push(partial);
    }
}

/// The open sessions.
///
/// The lock covers the registry only — never a Lean run, which is slow and
/// belongs to exactly one session anyway. That is why a session comes back
/// wrapped rather than copied: the caller holds it for as long as its own check
/// takes, and nobody else waits on the registry meanwhile.
#[derive(Debug)]
pub struct Sessions {
    ttl: Duration,
    open: Mutex<HashMap<String, Arc<Mutex<Session>>>>,
}

impl Sessions {
    /// A registry whose sessions expire after `ttl`.
    #[must_use]
    pub fn new(ttl: Duration) -> Self {
        Self {
            ttl: ttl.max(MINIMUM_TTL),
            open: Mutex::new(HashMap::new()),
        }
    }

    /// The registry this process would use, `SESSION_TTL_MINUTES` included.
    #[must_use]
    pub fn from_env() -> Self {
        Self::resolve(&Env::process())
    }

    /// The same, from configuration that was collected rather than read.
    #[must_use]
    pub fn resolve(env: &Env) -> Self {
        Self::new(
            env.number("SESSION_TTL_MINUTES")
                .map_or(DEFAULT_TTL, Duration::from_mins),
        )
    }

    /// How long an idle session lasts.
    #[must_use]
    pub fn ttl(&self) -> Duration {
        self.ttl
    }

    /// Open a session, settling whatever the proof cache already knows.
    ///
    /// `stale` names properties whose source has changed since they were written
    /// down. They are reported rather than registered: proving a property against
    /// code it no longer describes produces a true theorem about nothing.
    pub fn open(
        &self,
        cache: &ProofCache,
        specs: Vec<PropertySpec>,
        stale: Vec<String>,
    ) -> Arc<Mutex<Session>> {
        self.open_as(Uuid::new_v4().simple().to_string(), cache, specs, stale)
    }

    /// Open a session on a Lean spec, with one property per `def … : Prop` in it.
    ///
    /// Lean evaluates the inputs of each function the spec compares, and
    /// searches each property for a counterexample, unless the cache already
    /// holds the answer.
    ///
    /// # Errors
    ///
    /// [`CompareError::NoMathlib`] when the spec imports Mathlib and it is not installed,
    /// [`CompareError::Rejected`] when Lean rejects the spec even after `import Mathlib`,
    /// [`CompareError::Evaluation`] when Lean did not print the spec's answers, and
    /// [`CompareError::Unrun`] when formal could not run Lean.
    pub fn open_spec<V: Verifier>(
        &self,
        verifier: &V,
        cache: &ProofCache,
        spec: LeanSpec,
    ) -> Result<Arc<Mutex<Session>>, CompareError> {
        self.open_lean(verifier, cache, spec, false)
    }

    /// The same, with advice on how much the spec pins its compared functions down.
    ///
    /// # Errors
    ///
    /// The ones of [`Sessions::open_spec`].
    pub fn open_weighed<V: Verifier>(
        &self,
        verifier: &V,
        cache: &ProofCache,
        spec: LeanSpec,
    ) -> Result<Arc<Mutex<Session>>, CompareError> {
        self.open_lean(verifier, cache, spec, true)
    }

    fn open_lean<V: Verifier>(
        &self,
        verifier: &V,
        cache: &ProofCache,
        spec: LeanSpec,
        weighs: bool,
    ) -> Result<Arc<Mutex<Session>>, CompareError> {
        if let Some(module) = verifier.missing_import(&spec.source) {
            return Err(CompareError::NoMathlib(module));
        }
        accepted(verifier, cache, &spec)?;
        let mut spec = spec;
        ranged(verifier, cache, &mut spec, "");
        for id in spec.properties.clone() {
            if let Some(cached) = cache.load_trusted::<PropertyResult>(&spec.key(&id)) {
                ranged(verifier, cache, &mut spec, &cached.lean_code);
            }
        }
        let answered = answer(verifier, cache, &mut spec)?;
        let (evaluated, walked, found, mutation) = (
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
        );
        let runs: [&(dyn Fn() + Sync); 4] = [
            &|| {
                evaluated.get_or_init(|| separate(verifier, cache, &spec, &answered));
            },
            &|| {
                walked.get_or_init(|| explore(verifier, cache, &spec));
            },
            &|| {
                found.get_or_init(|| search(verifier, cache, &spec));
            },
            &|| {
                mutation.get_or_init(|| weighs.then(|| mutate(verifier, cache, &spec)).flatten());
            },
        ];
        in_parallel(&runs, verifier.lanes(), |run| run());
        let ran = "each run fills its cell";
        let evaluated = evaluated.into_inner().expect(ran);
        let mut walked = walked.into_inner().expect(ran);
        let mutation = mutation.into_inner().expect(ran);
        let falsified = std::mem::take(&mut walked.refuted);
        let Found {
            refuted: searched,
            vacuous,
            unsearched,
        } = found.into_inner().expect(ran);
        let searched: Vec<Refutation> = searched
            .into_iter()
            .filter(|found| falsified.iter().all(|known| known.id != found.id))
            .collect();
        let refuted: Vec<Refutation> = falsified.into_iter().chain(searched).collect();
        let vacuous: Vec<String> = vacuous
            .into_iter()
            .filter(|id| refuted.iter().all(|known| known.id != *id))
            .filter(|id| walked.bounded.iter().all(|held| held.id != *id))
            .collect();
        let unsearched: Vec<Unsearched> = unsearched
            .into_iter()
            .filter(|lost| refuted.iter().all(|known| known.id != lost.id))
            .collect();
        let (not_inductive, inductive_together) =
            induct(verifier, cache, &spec, &walked.bounded, &refuted);
        let keys = spec
            .properties
            .iter()
            .map(|id| (id.clone(), spec.key(id)))
            .collect();
        let session = self.register(
            Uuid::new_v4().simple().to_string(),
            cache,
            spec.property_specs(),
            keys,
            Vec::new(),
            Some((
                spec,
                Checked {
                    evaluated,
                    refuted,
                    vacuous,
                    unsearched,
                    not_inductive,
                    inductive_together,
                    walked,
                },
            )),
        );
        if let Ok(mut session) = session.lock() {
            session.weigh(verifier, cache, mutation);
        }
        Ok(session)
    }

    /// The same, under an id chosen by the caller rather than generated.
    pub fn open_as(
        &self,
        id: String,
        cache: &ProofCache,
        specs: Vec<PropertySpec>,
        stale: Vec<String>,
    ) -> Arc<Mutex<Session>> {
        let keys = specs
            .iter()
            .map(|spec| (spec.id.clone(), spec.cache_key()))
            .collect();
        self.register(id, cache, specs, keys, stale, None)
    }

    fn register(
        &self,
        id: String,
        cache: &ProofCache,
        specs: Vec<PropertySpec>,
        keys: HashMap<String, String>,
        stale: Vec<String>,
        spec: Option<(LeanSpec, Checked)>,
    ) -> Arc<Mutex<Session>> {
        self.evict_expired();
        let (lean_spec, checked) = spec.map_or_else(
            || (None, Checked::default()),
            |(spec, checked)| (Some(spec), checked),
        );
        let Checked {
            evaluated,
            refuted,
            vacuous,
            unsearched,
            not_inductive,
            inductive_together,
            walked,
        } = checked;

        let mut session = Session {
            id,
            created_at: Instant::now(),
            keys,
            specs,
            verified: HashMap::new(),
            attempts: HashMap::new(),
            hits: HashMap::new(),
            stale,
            recovered: Vec::new(),
            lean_spec,
            evaluated,
            refuted,
            vacuous,
            unsearched,
            bounded: walked.bounded,
            not_inductive,
            inductive_together,
            idle: walked.idle,
            reached: walked.reached,
            unreached: walked.unreached,
            stopped: walked.stopped,
            dead_ends: Vec::new(),
            symbolic: Vec::new(),
            learned: Vec::new(),
            too_few: Vec::new(),
            too_weak: Vec::new(),
            lints: Vec::new(),
            paired: Vec::new(),
        };

        for spec in session.specs.clone() {
            let Some(key) = session.keys.get(&spec.id) else {
                continue;
            };
            let Some(cached) = cached_proof(cache, session.lean_spec.as_ref(), &spec.id, key)
            else {
                continue;
            };
            session.verified.insert(spec.id.clone(), cached.lean_code);
            session.hits.insert(
                spec.id.clone(),
                CacheHit {
                    id: spec.id.clone(),
                    description: cached.description,
                    kind: cached.kind,
                    assumptions: cached.assumptions,
                },
            );
            log(
                Tag::Cache,
                &format!("{} cache hit — no proof needed", spec.id),
            );
        }

        log(
            Tag::Session,
            &format!(
                "{} opened — {} cached, {} to prove",
                &session.id[..8.min(session.id.len())],
                session.cached_ids().len(),
                session.work_ids().len()
            ),
        );

        let id = session.id.clone();
        let handle = Arc::new(Mutex::new(session));
        self.registry().insert(id, Arc::clone(&handle));
        handle
    }

    /// The session under `id`, if it is still open.
    #[must_use]
    pub fn get(&self, id: &str) -> Option<Arc<Mutex<Session>>> {
        self.evict_expired();
        self.registry().get(id).map(Arc::clone)
    }

    /// Close a session, reporting whether there was one to close.
    pub fn close(&self, id: &str) -> bool {
        self.registry().remove(id).is_some()
    }

    /// How many sessions are open.
    #[must_use]
    pub fn len(&self) -> usize {
        self.registry().len()
    }

    /// Whether nothing is open.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn registry(&self) -> std::sync::MutexGuard<'_, HashMap<String, Arc<Mutex<Session>>>> {
        self.open
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    fn evict_expired(&self) {
        let ttl = self.ttl;
        self.registry().retain(|_, session| {
            session
                .lock()
                .is_ok_and(|session| session.created_at.elapsed() < ttl)
        });
    }
}

impl Default for Sessions {
    fn default() -> Self {
        Self::new(DEFAULT_TTL)
    }
}

#[cfg(test)]
mod tests {
    use tempfile::TempDir;

    use super::*;

    const MACHINE: &str = "namespace M\n\ninductive Action where\n  | up\n\nstructure State where\n  n : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .up => ⟨s.n + 1⟩\n\ndef a (s : State) : Prop := 0 ≤ s.n\n\ndef b (s : State) : Prop := s.n < 5\n\nend M\n";

    #[derive(Default)]
    struct Failing {
        asked: std::sync::atomic::AtomicUsize,
        running: std::sync::atomic::AtomicUsize,
        met: std::sync::atomic::AtomicBool,
        proves_alone: bool,
        waits: bool,
        slow_at_first: bool,
        slow_program: Option<String>,
    }

    impl Verifier for Failing {
        fn verify(&self, _lean_code: &str, _timeout: Option<Duration>) -> LeanResult {
            use std::sync::atomic::Ordering::SeqCst;
            let before = self.asked.fetch_add(1, SeqCst);
            if self.slow_at_first && before < 2 {
                thread::sleep(Duration::from_millis(700));
            }
            if self.waits {
                if self.running.fetch_add(1, SeqCst) > 0 {
                    self.met.store(true, SeqCst);
                }
                let started = Instant::now();
                while !self.met.load(SeqCst) && started.elapsed() < Duration::from_millis(50) {
                    thread::yield_now();
                }
                self.running.fetch_sub(1, SeqCst);
            }
            if !self.proves_alone {
                return LeanResult::default();
            }
            if before < 2 {
                let started = Instant::now();
                while self.asked.load(SeqCst) < 2 {
                    if started.elapsed() > Duration::from_secs(10) {
                        return LeanResult::default();
                    }
                    thread::yield_now();
                }
                return LeanResult {
                    errors: vec![formal_lean::verifier::LeanError {
                        severity: "error".to_string(),
                        data: TIMED_OUT.to_string(),
                        line: None,
                        col: None,
                        pos: None,
                    }],
                    ..LeanResult::default()
                };
            }
            LeanResult {
                success: true,
                ..LeanResult::default()
            }
        }

        fn lanes(&self) -> usize {
            2
        }

        fn compute(
            &self,
            program: &str,
            _input: &str,
            _timeout: Duration,
            _stop: &dyn Fn() -> bool,
        ) -> Option<Captured> {
            if self.slow_program.as_deref() == Some(program) {
                thread::sleep(Duration::from_millis(300));
            }
            None
        }

        fn verify_batch(
            &self,
            _entries: &mut [formal_lean::verifier::BatchEntry],
            _timeout: Option<Duration>,
        ) -> Option<Vec<(String, LeanResult)>> {
            None
        }

        fn recheck(
            &self,
            result: LeanResult,
            _lean_code: &str,
            _spec: Option<(&str, &[&str])>,
            _timeout: Option<Duration>,
        ) -> LeanResult {
            result
        }

        fn recheck_batch(
            &self,
            results: Vec<(String, LeanResult)>,
            _timeout: Option<Duration>,
        ) -> Vec<(String, LeanResult)> {
            results
        }
    }

    fn machine(dir: &TempDir) -> (LeanSpec, ProofCache) {
        let path = dir.path().join("M.lean");
        std::fs::write(&path, MACHINE).expect("writable");
        let spec = LeanSpec::load(&path.to_string_lossy()).expect("it loads");
        let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
            Some("Lean".to_string())
        });
        (spec, cache)
    }

    fn table() -> &'static formal_core::hints::Table {
        formal_core::hints::Table::shipped().expect("the shipped table is valid")
    }

    fn ranges_asked(source: &str) -> usize {
        let dir = TempDir::new().expect("a temporary directory");
        let path = dir.path().join("P.lean");
        std::fs::write(&path, source).expect("writable");
        let mut spec = LeanSpec::load(&path.to_string_lossy()).expect("it loads");
        let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
            Some("Lean".to_string())
        });
        let failing = Failing::default();
        ranged(&failing, &cache, &mut spec, "");
        ranged(&failing, &cache, &mut spec, "import Std\n");
        failing.asked.load(std::sync::atomic::Ordering::Relaxed)
    }

    #[test]
    fn a_spec_with_one_property_asks_lean_for_no_ranges() {
        let one = "namespace P\n\ndef a : Prop := True\n\nend P\n";
        let two = "namespace P\n\ndef a : Prop := True\n\ndef b : Prop := True\n\nend P\n";
        assert_eq!(ranges_asked(one), 0);
        assert_eq!(ranges_asked(two), 2);
    }

    #[test]
    fn the_memory_of_formal_first_reaches_the_next_run_through_the_cache() {
        let dir = TempDir::new().expect("a temporary directory");
        let (spec, cache) = machine(&dir);
        let taken = vec![(7, 3), (5, 0)];
        let failing = Failing::default();
        let first = Checker::new(&failing, table());
        first.recall(taken.clone());
        keep_memory(&first, &cache, &spec);
        let next = Checker::new(&failing, table());
        recall_memory(&next, &cache, &spec);
        assert_eq!(next.memory(), taken);
    }

    #[test]
    fn a_memory_whose_key_formal_first_could_not_have_written_is_not_recalled() {
        let dir = TempDir::new().expect("a temporary directory");
        let (spec, cache) = machine(&dir);
        cache.save(
            &memory_key(&spec),
            &serde_json::json!({ "goals": [["1\" #exit --", 0], ["7", 3]] }),
        );
        let failing = Failing::default();
        let checker = Checker::new(&failing, table());
        recall_memory(&checker, &cache, &spec);
        assert_eq!(checker.memory(), Vec::<(u64, usize)>::new());
    }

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
    fn a_search_that_answered_decides_which_changes_no_input_tells_apart() {
        let mutant = |index: u32, same: bool| Mutant {
            function: "R.f".to_string(),
            index,
            said: format!("change {index}"),
            same,
        };
        let mutation = Mutation {
            mutants: vec![mutant(0, true), mutant(1, false)],
            lints: Vec::new(),
        };
        let evaluated = |same: Option<Vec<u32>>, answers: &[i64]| Evaluated {
            function: "R.f".to_string(),
            code: "r.py f".to_string(),
            inputs: answers.iter().map(|_| serde_json::Value::Null).collect(),
            answers: answers.iter().map(|answer| (*answer).into()).collect(),
            same,
            left_out: 0,
            unseeded: Vec::new(),
            refused: None,
        };
        let said = |evaluated: &[Evaluated]| {
            let (too_few, differing) = sort_mutants(&mutation, evaluated);
            (
                too_few
                    .into_iter()
                    .map(|advice| advice.said)
                    .collect::<Vec<_>>(),
                differing
                    .iter()
                    .map(|mutant| mutant.index)
                    .collect::<Vec<_>>(),
            )
        };
        assert_eq!(
            said(&[evaluated(None, &[1, 2])]),
            (
                vec!["inputs too few: change 0 gives the same answers".to_string()],
                vec![1]
            )
        );
        assert_eq!(
            said(&[evaluated(Some(Vec::new()), &[1, 2, 7])]),
            (Vec::new(), vec![0, 1])
        );
        assert_eq!(
            said(&[evaluated(Some(vec![1]), &[1, 2, 7])]),
            (
                vec!["inputs too few: change 1 gives the same answers".to_string()],
                vec![0]
            )
        );
    }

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
