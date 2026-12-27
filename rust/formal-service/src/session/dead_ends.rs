//! The goals of a failed proof that a counterexample refutes.

use formal_core::{
    goals::unsolved,
    lean_spec::{
        Answer,
        LeanSpec,
        Refutation,
    },
    lean_text::{
        key_text,
        screened,
    },
    proof_cache::sha256_hex,
};

use super::search::searched;
use crate::{
    cache::ProofCache,
    checker::{
        Outcome,
        Verifier,
        same_failure,
    },
};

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
