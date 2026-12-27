//! The tactics that formal tries after a proof failed.

use super::*;

fn rejected() -> LeanResult {
    fail(
        "unknown identifier 'foo'",
        3,
        7,
        "…thousands of tokens of Mathlib noise…",
    )
}

/// A verifier that rejects the submission and accepts the tactic chain.
#[derive(Default)]
struct Recovering {
    seen: Shared<Vec<String>>,
    refuses_again: bool,
}

impl Verifier for Recovering {
    fn recheck(
        &self,
        result: LeanResult,
        lean_code: &str,
        _spec: Option<(&str, &[&str])>,
        _timeout: Option<Duration>,
    ) -> LeanResult {
        if self.refuses_again && lean_code.contains("first |") {
            return fail(RECHECK_FAILED, 1, 0, "");
        }
        result
    }

    fn recheck_batch(
        &self,
        results: Vec<(String, LeanResult)>,
        _timeout: Option<Duration>,
    ) -> Vec<(String, LeanResult)> {
        results
    }

    fn verify(&self, lean_code: &str, _timeout: Option<Duration>) -> LeanResult {
        self.seen.lock().push(lean_code.to_string());
        if lean_code.contains("first |") {
            ok()
        } else {
            rejected()
        }
    }

    fn verify_batch(
        &self,
        _entries: &mut [BatchEntry],
        _timeout: Option<Duration>,
    ) -> Option<Vec<(String, LeanResult)>> {
        None
    }
}

#[test]
fn a_recovery_the_second_check_refuses_leaves_the_error_of_the_proof() {
    let verifier = Recovering {
        refuses_again: true,
        ..Recovering::default()
    };
    let proof = Submission::new("p1", "theorem p1 : True := by\n  omega\n");
    let outcome = Checker::new(&verifier, table())
        .check_batch(&[proof], None)
        .remove(0);
    assert!(!outcome.verified() && !outcome.recovered);
    assert_eq!(outcome.error, "unknown identifier 'foo'");
    assert_eq!(outcome.line, Some(3));
}

#[derive(Default)]
struct Suggesting {
    seen: Shared<Vec<String>>,
}

impl Verifier for Suggesting {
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

    fn verify(&self, lean_code: &str, _timeout: Option<Duration>) -> LeanResult {
        self.seen.lock().push(lean_code.to_string());
        LeanResult {
            output: "{\"severity\":\"information\",\"data\":\"Try this: run_tac f\"}".into(),
            ..rejected()
        }
    }

    fn verify_batch(
        &self,
        _entries: &mut [BatchEntry],
        _timeout: Option<Duration>,
    ) -> Option<Vec<(String, LeanResult)>> {
        None
    }
}

#[test]
fn a_suggestion_that_runs_code_never_reaches_lean() {
    let fake = Suggesting::default();
    let proof = "import Mathlib\ntheorem t : 1 = 2 := by simp";
    let outcome = Checker::new(&fake, table())
        .check_batch(&[Submission::new("p1", proof)], None)
        .remove(0);
    assert!(!outcome.verified());
    let seen = fake.seen.lock();
    assert!(seen.iter().any(|code| code.contains("exact?")), "{seen:?}");
    assert!(
        !seen.iter().any(|code| code.contains("run_tac")),
        "{seen:?}"
    );
}

#[test]
fn lean_reads_a_proof_without_its_comments() {
    let fake = Suggesting::default();
    let proof = "-- -/ #eval 41\ntheorem t : True := trivial /- b -/";
    let _ = Checker::new(&fake, table()).check_batch(&[Submission::new("p1", proof)], None);
    assert_eq!(
        fake.seen.lock()[0],
        format!(
            "{}\ntheorem t : True := trivial {}",
            " ".repeat(14),
            " ".repeat(7)
        )
    );
}

#[test]
fn a_recovered_proof_replaces_the_submission() {
    let fake = Recovering::default();
    let outcome = Checker::new(&fake, table())
        .check_batch(&subs(&["p1"]), None)
        .remove(0);
    assert_eq!(outcome.status, Status::Verified);
    assert!(
        outcome.lean_code.contains("first |"),
        "{}",
        outcome.lean_code
    );
    assert!(outcome.recovered);
}

#[test]
fn recovery_is_not_attempted_on_success() {
    let fake = Fake::answering(ok());
    let outcome = check(&fake, &subs(&["p1"])).remove(0);
    assert_eq!(fake.verify_calls(), 1, "{:?}", fake.verified.lock());
    assert!(!outcome.recovered);
}

#[test]
fn a_failed_recovery_leaves_the_original_verdict() {
    let fake = Fake::answering(fail("still broken", 1, 1, "noise"));
    let outcome = check(&fake, &subs(&["p1"])).remove(0);
    assert_eq!(outcome.status, Status::Failed);
    assert_eq!(outcome.error, "still broken");
    assert!(!outcome.recovered);
}
