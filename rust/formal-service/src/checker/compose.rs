//! The spec, put before a proof.

use std::time::Duration;

use formal_core::{
    lean_spec::LeanSpec,
    lean_text::blank_comments,
};
use formal_lean::{
    audit,
    verifier::{
        BatchEntry,
        LeanResult,
        auto_tactics,
        imports_mathlib,
        replace_proof,
    },
};

use super::{
    Checker,
    outcome::{
        Outcome,
        Submission,
        refused,
    },
    verifier::Verifier,
};

pub(super) struct Composing<'a, V: Verifier> {
    inner: &'a V,
    spec: &'a LeanSpec,
    ids: Vec<&'a str>,
}

impl<V: Verifier> Composing<'_, V> {
    fn composed(&self, lean_code: &str, run: impl FnOnce(&str) -> LeanResult) -> LeanResult {
        if audit::leaves_an_in_open(lean_code) {
            return audit::unaudited();
        }
        let composed = self.spec.compose_all(&self.ids, &blank_comments(lean_code));
        run(&composed.lean_code).map_lines(|line| composed.proof_line(line))
    }
}

impl<V: Verifier> Verifier for Composing<'_, V> {
    fn verify(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        self.composed(lean_code, |composed| self.inner.verify(composed, timeout))
    }

    fn check(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        self.composed(lean_code, |composed| self.inner.check(composed, timeout))
    }

    fn auto_tactic_attempt(&self, lean_code: &str) -> Option<String> {
        let composed = self.spec.compose_all(&self.ids, &blank_comments(lean_code));
        let chain = auto_tactics(imports_mathlib(&composed.lean_code));
        replace_proof(lean_code, &format!("{}{chain}", self.spec.opening()))
    }

    fn verify_batch(
        &self,
        _entries: &mut [BatchEntry],
        _timeout: Option<Duration>,
    ) -> Option<Vec<(String, LeanResult)>> {
        None
    }

    fn recheck(
        &self,
        result: LeanResult,
        lean_code: &str,
        _spec: Option<(&str, &[&str])>,
        timeout: Option<Duration>,
    ) -> LeanResult {
        let composed = self.spec.compose_all(&self.ids, &blank_comments(lean_code));
        let trusted = composed.before_proof();
        self.inner
            .recheck(result, lean_code, Some((&trusted, &self.ids)), timeout)
    }

    fn recheck_batch(
        &self,
        results: Vec<(String, LeanResult)>,
        timeout: Option<Duration>,
    ) -> Vec<(String, LeanResult)> {
        results
            .into_iter()
            .map(|(key, result)| (key, self.recheck(result, "", None, timeout)))
            .collect()
    }
}

pub(super) fn composing<'s, V: Verifier>(
    inner: &'s V,
    spec: &'s LeanSpec,
    submissions: &[&'s Submission],
) -> Composing<'s, V> {
    Composing {
        inner,
        spec,
        ids: submissions
            .iter()
            .map(|submission| submission.id.as_str())
            .collect(),
    }
}

impl<V: Verifier> Checker<'_, V> {
    /// The proof formal's own tactics write for a property of `spec` that has no proof.
    #[must_use]
    pub fn attempt(&self, spec: &LeanSpec, id: &str) -> Option<String> {
        Composing {
            inner: self.verifier,
            spec,
            ids: vec![id],
        }
        .auto_tactic_attempt(&format!("theorem {id}.holds : {id} := by\n  sorry\n"))
    }

    /// Check the proof [`Checker::attempt`] wrote for a property of `spec`.
    #[must_use]
    pub fn prove_against(
        &self,
        spec: &LeanSpec,
        id: &str,
        attempt: &str,
        timeout: Duration,
    ) -> Outcome {
        let composing = Composing {
            inner: self.verifier,
            spec,
            ids: vec![id],
        };
        let result = refused(attempt).unwrap_or_else(|| composing.verify(attempt, Some(timeout)));
        self.to_outcome(id, attempt, &result, true)
    }
}
