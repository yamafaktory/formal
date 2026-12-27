//! The check of many proofs, side by side or in one file.

use std::time::{
    Duration,
    Instant,
};

use formal_core::{
    lean_spec::{
        LeanSpec,
        declared_theorems,
    },
    lean_text::blank_comments,
};
use formal_lean::{
    lanes::in_parallel,
    logger::{
        Tag,
        log,
    },
    run::RECHECK_FAILED,
    verifier::{
        BatchEntry,
        LeanError,
        LeanResult,
        check_syntax,
    },
};

use super::{
    Checker,
    compose::composing,
    outcome::{
        Outcome,
        Submission,
        answered,
        refused,
    },
    verifier::Verifier,
};

/// What a caller is told when the proof never reached Lean.
const SYNTAX_HINT: &str =
    "The proof was rejected before Lean ran — fix what the error names first.";

fn confirmed(result: LeanResult, lean_code: &str) -> LeanResult {
    let Some(proved) = result.proved.as_ref().filter(|_| result.success) else {
        return result;
    };
    let missing: Vec<String> = declared_theorems(lean_code)
        .into_iter()
        .filter(|name| !proved.iter().any(|proved| proved.name == *name))
        .collect();
    if missing.is_empty() {
        return result;
    }
    LeanResult {
        success: false,
        errors: missing
            .into_iter()
            .map(|name| LeanError {
                severity: "error".to_string(),
                data: format!(
                    "the proof declares `{name}`, but the second check did not confirm it"
                ),
                ..LeanError::default()
            })
            .collect(),
        ..result
    }
}

/// Put `outcomes` in the order the caller asked.
fn in_order(outcomes: &mut [Outcome], submissions: &[Submission]) {
    outcomes.sort_by_key(|outcome| {
        submissions
            .iter()
            .position(|submission| submission.id == outcome.id)
            .unwrap_or(usize::MAX)
    });
}

/// The submissions with the same proof, together, in the order asked.
fn by_proof(submissions: &[Submission]) -> Vec<Vec<&Submission>> {
    let mut groups: Vec<Vec<&Submission>> = Vec::new();
    for submission in submissions {
        match groups
            .iter_mut()
            .find(|group| group[0].lean_code == submission.lean_code)
        {
            Some(group) => group.push(submission),
            None => groups.push(vec![submission]),
        }
    }
    groups
}

/// Whether each property in `group` needs a run of its own. The first error is then on no line of
/// the proof, and it comes from the second check or names the theorem of one property.
fn needs_each_alone(result: &LeanResult, group: &[&Submission]) -> bool {
    !answered(result)
        && result.first_error().is_some_and(|error| {
            error.data.starts_with(RECHECK_FAILED)
                || group
                    .iter()
                    .any(|submission| error.data.contains(&format!("{}.holds", submission.id)))
        })
}

enum First {
    Refused(Outcome),
    Ran { result: LeanResult, took: Duration },
}

fn screened(submission: &Submission) -> Option<Outcome> {
    let (ok, syntax_error) = check_syntax(&submission.lean_code);
    if ok {
        return None;
    }
    log(
        Tag::Fail,
        &format!("{} ✗ syntax error: {syntax_error}", submission.id),
    );
    Some(Outcome::rejected(
        &submission.id,
        &submission.lean_code,
        syntax_error,
        SYNTAX_HINT,
    ))
}

impl<V: Verifier> Checker<'_, V> {
    /// Check each proof of a property of `spec`, with the spec put before it for Lean.
    ///
    /// A proof that several submissions share runs once for all of them. The first Lean runs go at
    /// once, on [`Verifier::lanes`] threads. Then each proof whose run
    /// failed goes through the recovery chain alone, in the order asked. The screen, the recovery
    /// chain and the outcome all see the proof alone, and a line in the outcome is a line of the
    /// proof.
    #[must_use]
    pub fn check_all_against(
        &self,
        spec: &LeanSpec,
        submissions: &[Submission],
        timeout: Option<Duration>,
    ) -> Vec<Outcome> {
        let mut outcomes = self.settle_groups(spec, &by_proof(submissions), timeout);
        in_order(&mut outcomes, submissions);
        outcomes
    }

    fn settle_groups(
        &self,
        spec: &LeanSpec,
        groups: &[Vec<&Submission>],
        timeout: Option<Duration>,
    ) -> Vec<Outcome> {
        let firsts = in_parallel(groups, self.verifier.lanes(), |group| {
            let composing = composing(self.verifier, spec, group);
            Checker::new(&composing, self.table).first(group[0], timeout)
        });
        groups
            .iter()
            .zip(firsts)
            .flat_map(|(group, first)| self.settle_group(spec, group, first, timeout))
            .collect()
    }

    fn settle_group(
        &self,
        spec: &LeanSpec,
        group: &[&Submission],
        first: First,
        timeout: Option<Duration>,
    ) -> Vec<Outcome> {
        if let First::Ran { result, .. } = &first
            && group.len() > 1
            && needs_each_alone(result, group)
        {
            let alone: Vec<Vec<&Submission>> = group.iter().map(|one| vec![*one]).collect();
            return self.settle_groups(spec, &alone, timeout);
        }
        let composing = composing(self.verifier, spec, group);
        let outcome = Checker::new(&composing, self.table).settle(group[0], first, timeout);
        group
            .iter()
            .map(|submission| Outcome {
                id: submission.id.clone(),
                ..outcome.clone()
            })
            .collect()
    }

    fn rechecked(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        let result = self.checked(lean_code, timeout);
        self.verifier.recheck(result, lean_code, None, timeout)
    }

    pub(super) fn checked(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        refused(lean_code)
            .unwrap_or_else(|| self.verifier.check(&blank_comments(lean_code), timeout))
    }

    /// Check every submission, recovering the failures that need no model.
    ///
    /// Syntax is screened first so a malformed proof never costs a Mathlib import.
    /// Whatever survives is checked in a single Lean run; a batch that cannot be
    /// attributed falls back to one run per submission.
    #[must_use]
    pub fn check_batch(
        &self,
        submissions: &[Submission],
        timeout: Option<Duration>,
    ) -> Vec<Outcome> {
        let mut refusals: Vec<Outcome> = Vec::new();
        let mut pending: Vec<&Submission> = Vec::new();

        for submission in submissions {
            match screened(submission) {
                Some(refused) => refusals.push(refused),
                None => pending.push(submission),
            }
        }

        let batched = self
            .batch(&pending, timeout)
            .map(|results| self.verifier.recheck_batch(results, timeout));

        let mut outcomes: Vec<Outcome> = refusals;
        for submission in &pending {
            let started_at = Instant::now();
            let result = batched
                .iter()
                .flatten()
                .find(|(key, _)| key == &submission.id)
                .map_or_else(
                    || self.rechecked(&submission.lean_code, timeout),
                    |(_, result)| result.clone(),
                );
            outcomes.push(self.settled(submission, result, started_at, timeout));
        }

        in_order(&mut outcomes, submissions);
        outcomes
    }

    fn first(&self, submission: &Submission, timeout: Option<Duration>) -> First {
        if let Some(refused) = screened(submission) {
            return First::Refused(refused);
        }
        let started_at = Instant::now();
        let result = self.rechecked(&submission.lean_code, timeout);
        First::Ran {
            result,
            took: started_at.elapsed(),
        }
    }

    fn settle(&self, submission: &Submission, first: First, timeout: Option<Duration>) -> Outcome {
        match first {
            First::Refused(refused) => refused,
            First::Ran { result, took } => {
                let started_at = Instant::now()
                    .checked_sub(took)
                    .unwrap_or_else(Instant::now);
                self.settled(submission, result, started_at, timeout)
            }
        }
    }

    fn settled(
        &self,
        submission: &Submission,
        mut result: LeanResult,
        started_at: Instant,
        timeout: Option<Duration>,
    ) -> Outcome {
        let mut lean_code = submission.lean_code.clone();
        let mut recovered = false;
        if !result.success
            && let Some((code, recovered_result)) =
                self.recover(&submission.id, &lean_code, started_at)
        {
            let again = self
                .verifier
                .recheck(recovered_result, &code, None, timeout);
            if again.success {
                (lean_code, result, recovered) = (code, again, true);
            }
        }
        let result = confirmed(result, &lean_code);
        self.to_outcome(&submission.id, &lean_code, &result, recovered)
    }

    fn batch(
        &self,
        pending: &[&Submission],
        timeout: Option<Duration>,
    ) -> Option<Vec<(String, LeanResult)>> {
        if pending.len() <= 1 {
            return None;
        }
        log(
            Tag::Lean,
            &format!("Checking {} proofs in one Lean run...", pending.len()),
        );
        let mut entries: Vec<BatchEntry> = pending
            .iter()
            .map(|submission| {
                BatchEntry::new(&submission.id, blank_comments(&submission.lean_code))
            })
            .collect();
        let attributed = self.verifier.verify_batch(&mut entries, timeout);
        if attributed.is_none() {
            log(
                Tag::Lean,
                "Batch could not be attributed — verifying individually",
            );
        }
        attributed
    }
}
