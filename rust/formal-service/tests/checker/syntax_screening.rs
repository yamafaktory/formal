//! The proofs that formal refuses before Lean runs.

use super::*;

#[test]
fn a_malformed_proof_never_reaches_lean() {
    let fake = Fake::default();
    let outcomes = check(&fake, &[Submission::new("p1", "x + 1 = 2")]);
    assert_eq!(fake.verify_calls(), 0);
    assert_eq!(fake.batch_calls(), 0);
    assert_eq!(outcomes[0].status, Status::Failed);
    assert!(
        outcomes[0].error.contains("must contain at least one of"),
        "{:?}",
        outcomes[0]
    );
}

#[test]
fn only_the_malformed_one_is_screened_out() {
    let fake = Fake::default();
    let submissions = vec![
        Submission::new("p1", "theorem p1 : True := by trivial"),
        Submission::new("p2", "not a proof at all"),
        Submission::new("p3", "theorem p3 : True := by trivial"),
    ];
    let outcomes = check(&fake, &submissions);
    let statuses: Vec<Status> = outcomes.iter().map(|outcome| outcome.status).collect();
    assert_eq!(
        statuses,
        [Status::Verified, Status::Failed, Status::Verified]
    );
}

#[test]
fn a_screened_proof_is_not_marked_as_checked() {
    let outcomes = check(&Fake::default(), &[Submission::new("p1", "x + 1 = 2")]);
    assert!(
        !outcomes[0].checked,
        "nothing checked it, so it cannot be cached"
    );
}
