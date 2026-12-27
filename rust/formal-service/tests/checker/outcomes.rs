//! What an outcome says about a failure.

use super::*;

#[test]
fn a_failure_carries_the_first_error_and_its_hint() {
    let fake = Fake::answering(fail("no goals", 4, 2, "noise"));
    let outcome = check(&fake, &subs(&["p1"])).remove(0);
    assert_eq!(outcome.status, Status::Failed);
    assert_eq!(outcome.error, "no goals");
    assert_eq!((outcome.line, outcome.col), (Some(4), Some(2)));
    assert_ne!(outcome.hint, "");
}

#[test]
fn a_failure_omits_the_full_lean_output() {
    let noise = "x".repeat(5000);
    let fake = Fake::answering(fail("no goals", 1, 1, &noise));
    let outcome = check(&fake, &subs(&["p1"])).remove(0);
    assert!(!format!("{outcome:?}").contains(&noise));
}

#[test]
fn a_failure_with_no_diagnostic_hands_over_what_lean_did_say() {
    let output = (1..=20)
        .map(|n| format!("line {n}"))
        .collect::<Vec<_>>()
        .join("\n");
    let fake = Fake::answering(LeanResult {
        success: false,
        output,
        errors: Vec::new(),
        ..LeanResult::default()
    });
    let outcome = check(&fake, &subs(&["p1"])).remove(0);
    assert_eq!(outcome.error.lines().count(), 12, "{}", outcome.error);
    assert!(outcome.error.starts_with("line 9"), "{}", outcome.error);
    assert!(outcome.hint.contains("maxRecDepth"), "{}", outcome.hint);
    assert_eq!((outcome.line, outcome.col), (None, None));
}

#[test]
fn a_failure_with_neither_diagnostic_nor_output_still_says_something() {
    let fake = Fake::answering(LeanResult::default());
    let outcome = check(&fake, &subs(&["p1"])).remove(0);
    assert_eq!(outcome.error, "Lean produced no output and no diagnostics");
}

#[test]
fn the_order_matches_the_submissions() {
    let fake = Fake::answering(ok());
    let submissions = vec![
        Submission::new("p1", "theorem p1 : True := by trivial"),
        Submission::new("p2", "not a proof at all"),
        Submission::new("p3", "theorem p3 : True := by trivial"),
    ];
    let ids: Vec<String> = check(&fake, &submissions)
        .into_iter()
        .map(|o| o.id)
        .collect();
    assert_eq!(ids, ["p1", "p2", "p3"]);
}

#[test]
fn a_verified_proof_reports_no_error() {
    let fake = Fake::answering(ok());
    let outcome = check(&fake, &subs(&["p1"])).remove(0);
    assert!(outcome.verified());
    assert_eq!(outcome.error, "");
    assert_eq!(outcome.hint, "");
}
