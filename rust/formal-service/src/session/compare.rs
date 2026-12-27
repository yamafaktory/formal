//! The comparison of the code's answers with those of the spec, and of two models.

use std::collections::BTreeMap;

use formal_core::lean_spec::{
    Apart,
    Difference,
    LeanSpec,
    Pair,
    Second,
    read_apart,
};
use formal_lean::verifier::LeanError;
use thiserror::Error;

use super::{
    Session,
    accepted::lean_answered,
    evaluate::SEPARATION_TIMEOUT,
    memory::{
        fresh,
        kept,
        versioned,
    },
};
use crate::{
    cache::ProofCache,
    checker::{
        Settled,
        Verifier,
    },
};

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

impl Session {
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
}
