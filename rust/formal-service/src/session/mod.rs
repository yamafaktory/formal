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

mod accepted;
mod compare;
mod dead_ends;
mod evaluate;
mod induct;
mod learn;
mod measure;
mod memory;
mod mutants;
mod prove;
mod registry;
mod search;
mod settle;
#[cfg(test)]
mod testing;
mod trace;
mod walk;

use std::{
    collections::HashMap,
    time::Instant,
};

pub use accepted::{
    accepted_key,
    refusal,
    rejection,
};
pub use compare::{
    CompareError,
    Comparison,
    SecondModel,
};
pub use dead_ends::{
    DeadEnd,
    dead_ends,
};
use formal_core::{
    lean_spec::{
        Advice,
        Bound,
        Evaluated,
        LeanSpec,
        Pair,
        Refutation,
    },
    lean_text::key_text,
    property::{
        PropertyResult,
        PropertySpec,
    },
};
use formal_lean::logger::{
    Tag,
    log,
};
pub use induct::{
    NotInductive,
    induct,
};
pub use learn::Symbolic;
pub use measure::{
    MeasureStop,
    Seen,
    StatedMeasure,
};
pub use mutants::sort_mutants;
pub use registry::Sessions;
use registry::{
    cached_proof,
    ranged,
};
pub use search::{
    Found,
    NoAnswer,
    Unsearched,
    search,
};
use thiserror::Error;
pub use trace::{
    Departure,
    Partial,
    Step,
    TraceCheck,
    TraceError,
    check_traces,
};
pub use walk::{
    Idle,
    Native,
    Reached,
    Stop,
    Stopped,
};

use crate::{
    cache::ProofCache,
    checker::{
        Checker,
        Outcome,
        Submission,
        Verifier,
        can_cache,
    },
};

/// A proof was submitted for an id the session never registered.
#[derive(Clone, Debug, Error)]
#[error("Not registered in this session: {}", ids.join(", "))]
pub struct UnknownProperty {
    /// The ids that are not in the session, sorted.
    pub ids: Vec<String>,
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
    /// The properties whose stated measure proved nothing, and why.
    pub measures: Vec<StatedMeasure>,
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

impl Session {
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

    /// Remember that the proof files `texts` led to the accepted proof of `id`, when the cache
    /// keeps that proof.
    pub fn keep_files(&self, cache: &ProofCache, id: &str, texts: &[&str]) {
        if let Some(spec) = &self.lean_spec
            && let (Some(accepted), Some(key)) = (self.verified.get(id), self.keys.get(id))
            && !self.came_from(cache, id, texts)
            && cached_proof(cache, Some(spec), id, key)
                .is_some_and(|cached| cached.lean_code == *accepted)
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
                        "{} verified but not cached — a check of this proof gave no answer",
                        outcome.id
                    ),
                );
            }
        }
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
