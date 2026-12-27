//! Many proofs in one run of Lean.

use super::*;

#[test]
fn many_proofs_share_one_lean_run() {
    let fake = Fake::batching(&[("p1", ok()), ("p2", ok())]);
    let outcomes = check(&fake, &subs(&["p1", "p2"]));
    assert_eq!(fake.batch_calls(), 1);
    assert_eq!(fake.verify_calls(), 0);
    assert!(outcomes.iter().all(Outcome::verified));
}

#[test]
fn a_single_proof_skips_the_batch() {
    let fake = Fake::answering(ok());
    check(&fake, &subs(&["p1"]));
    assert_eq!(fake.batch_calls(), 0);
    assert_eq!(fake.verify_calls(), 1);
}

#[test]
fn an_unattributable_batch_falls_back_to_one_run_each() {
    let fake = Fake::answering(ok());
    let outcomes = check(&fake, &subs(&["p1", "p2"]));
    assert_eq!(fake.batch_calls(), 1);
    assert_eq!(fake.verify_calls(), 2);
    assert!(outcomes.iter().all(Outcome::verified));
}
