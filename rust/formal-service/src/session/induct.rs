//! The invariants that a drawn step breaks.

use std::time::Duration;

use formal_core::lean_spec::{
    Bound,
    Inductive,
    LeanSpec,
    Refutation,
    read_induction,
};

use super::memory::{
    remembered,
    versioned,
};
use crate::{
    cache::ProofCache,
    checker::{
        Checker,
        Outcome,
        Together,
        Verifier,
        inductive_together,
    },
};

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

/// The `candidates` that hold by induction together, in the cache under one key.
pub(super) fn inductive<V: Verifier>(
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    spec: &LeanSpec,
    candidates: &[&str],
    limit: Option<Duration>,
) -> Vec<String> {
    let key = versioned(spec, "inductive set", &spec.steps(candidates).lean_code);
    remembered(cache, &key, || {
        checker.kept(spec, candidates, &|left| {
            Some(Together {
                limit,
                ..inductive_together(spec, left)
            })
        })
    })
}

pub(super) fn by_induction<V: Verifier>(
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
    let kept = inductive(checker, cache, spec, candidates, limit);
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
