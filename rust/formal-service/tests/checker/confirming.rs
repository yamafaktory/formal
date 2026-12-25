//! The theorems that the second check must confirm.

use formal_lean::verifier::Proved;

use super::*;

fn passing(names: &[&str]) -> LeanResult {
    LeanResult {
        success: true,
        proved: Some(
            names
                .iter()
                .map(|name| Proved {
                    name: (*name).to_string(),
                    statement: "2 + 2 = 4".to_string(),
                    uses: Vec::new(),
                })
                .collect(),
        ),
        ..LeanResult::default()
    }
}

const DECLARING: &str = "namespace N\n\n@[simp] theorem t : 2 + 2 = 4 := rfl\n\nend N\n";

#[test]
fn a_theorem_the_proof_declares_must_be_confirmed() {
    let fake = Fake::answering(passing(&["N.other"]));
    let outcomes =
        Checker::new(&fake, table()).check_batch(&[Submission::new("p", DECLARING)], None);
    assert!(!outcomes[0].verified(), "{outcomes:?}");
    assert!(outcomes[0].error.contains("`N.t`"), "{}", outcomes[0].error);
}

#[test]
fn a_confirmed_theorem_is_reported_with_its_statement() {
    let fake = Fake::answering(passing(&["N.t"]));
    let outcomes =
        Checker::new(&fake, table()).check_batch(&[Submission::new("p", DECLARING)], None);
    assert!(outcomes[0].verified(), "{outcomes:?}");
    assert_eq!(
        outcomes[0].proved,
        passing(&["N.t"]).proved.unwrap_or_default()
    );
}

#[test]
fn each_proof_of_a_batch_must_have_its_theorems_confirmed() {
    let fake = Fake::batching(&[("p", passing(&["N.t"])), ("q", passing(&[]))]);
    let outcomes = Checker::new(&fake, table()).check_batch(
        &[
            Submission::new("p", DECLARING),
            Submission::new("q", DECLARING),
        ],
        None,
    );
    let verified: Vec<bool> = outcomes.iter().map(Outcome::verified).collect();
    assert_eq!(verified, [true, false], "{outcomes:?}");
}
