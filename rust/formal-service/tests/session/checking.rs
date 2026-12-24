//! The proofs that a session checks, and what stays as work.

use super::*;

#[test]
fn a_verified_proof_settles_the_property() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = Fake::accepting();
    let sessions = Sessions::default();
    let session = sessions.open(&cache(&dir), specs(), Vec::new());
    let mut session = session.lock().expect("a fresh session");
    let outcomes = session
        .check(
            &Checker::new(&fake, table()),
            &cache(&dir),
            &proofs(&["p1"]),
        )
        .expect("p1 is registered");
    assert_eq!(outcomes.len(), 1);
    assert!(outcomes[0].verified());
    assert_eq!(session.work_ids(), ["p2"]);
    assert_eq!(session.origin("p1"), Origin::Submitted);
}

#[test]
fn a_failed_proof_stays_outstanding() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = Fake::rejecting();
    let session = Sessions::default().open(&cache(&dir), specs(), Vec::new());
    let mut session = session.lock().expect("a fresh session");
    session
        .check(
            &Checker::new(&fake, table()),
            &cache(&dir),
            &proofs(&["p1"]),
        )
        .expect("p1 is registered");
    assert_eq!(session.work_ids(), ["p1", "p2"]);
}

#[test]
fn an_unregistered_id_is_rejected_before_lean_is_paid_for() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = Fake::accepting();
    let session = Sessions::default().open(&cache(&dir), specs(), Vec::new());
    let mut session = session.lock().expect("a fresh session");
    let error = session
        .check(
            &Checker::new(&fake, table()),
            &cache(&dir),
            &proofs(&["nope", "also"]),
        )
        .expect_err("neither is registered");
    assert_eq!(
        error.to_string(),
        "Not registered in this session: also, nope"
    );
    assert_eq!(*fake.calls.lock(), 0);
}

#[test]
fn a_settled_property_is_not_rechecked() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = Fake::accepting();
    let checker = Checker::new(&fake, table());
    let cache = cache(&dir);
    let session = Sessions::default().open(&cache, specs(), Vec::new());
    let mut session = session.lock().expect("a fresh session");

    session
        .check(&checker, &cache, &proofs(&["p1"]))
        .expect("p1 is registered");
    let after_first = *fake.calls.lock();
    let again = session
        .check(&checker, &cache, &proofs(&["p1"]))
        .expect("p1 is registered");

    assert!(again.is_empty(), "nothing was left to check");
    assert_eq!(
        *fake.calls.lock(),
        after_first,
        "and so Lean was not asked again"
    );
}

#[test]
fn nothing_to_check_runs_no_lean() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = Fake::accepting();
    let cache = cache(&dir);
    let session = Sessions::default().open(&cache, specs(), Vec::new());
    let mut session = session.lock().expect("a fresh session");
    let outcomes = session
        .check(&Checker::new(&fake, table()), &cache, &[])
        .expect("nothing is unregistered");
    assert_eq!(outcomes, []);
    assert_eq!(*fake.calls.lock(), 0);
}

#[test]
fn attempts_are_counted_per_property() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = Fake::rejecting();
    let checker = Checker::new(&fake, table());
    let cache = cache(&dir);
    let session = Sessions::default().open(&cache, specs(), Vec::new());
    let mut session = session.lock().expect("a fresh session");

    for _ in 0..3 {
        session
            .check(&checker, &cache, &proofs(&["p1"]))
            .expect("p1 is registered");
    }
    session
        .check(&checker, &cache, &proofs(&["p2"]))
        .expect("p2 is registered");

    assert_eq!(session.attempts["p1"], 3);
    assert_eq!(session.attempts["p2"], 1);
}
