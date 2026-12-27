//! The verdicts that the cache may keep.

use formal_service::checker::can_cache;

use super::*;

fn outcome() -> Outcome {
    Outcome {
        id: "p1".to_string(),
        status: Status::Verified,
        lean_code: PROOF.to_string(),
        error: String::new(),
        line: None,
        col: None,
        hint: String::new(),
        checked: true,
        recovered: false,
        proved: Vec::new(),
        undecided: false,
    }
}

#[test]
fn an_evidenced_proof_can_be_cached() {
    assert!(can_cache(&outcome()));
}

#[test]
fn a_failure_can_never_be_cached() {
    assert!(!can_cache(&Outcome {
        status: Status::Failed,
        ..outcome()
    }));
}

#[test]
fn an_unchecked_verdict_can_never_be_cached() {
    assert!(!can_cache(&Outcome {
        checked: false,
        ..outcome()
    }));
}

#[test]
fn a_proof_without_the_verdict_of_doppio_can_never_be_cached() {
    assert!(!can_cache(&Outcome {
        undecided: true,
        ..outcome()
    }));
}

#[test]
fn a_name_that_holds_sorry_is_not_sorry() {
    assert!(can_cache(&Outcome {
        lean_code: "theorem t : True := by simp only [Run.a_sorry_warning, sorry_free]; trivial"
            .to_string(),
        ..outcome()
    }));
}

#[test]
fn a_proof_containing_sorry_can_never_be_cached() {
    assert!(!can_cache(&Outcome {
        lean_code: "theorem t : True := by sorry".to_string(),
        ..outcome()
    }));
}

#[test]
fn a_proof_that_would_not_pass_screening_can_never_be_cached() {
    assert!(!can_cache(&Outcome {
        lean_code: "x + 1 = 2".to_string(),
        ..outcome()
    }));
}

#[test]
fn the_status_is_written_as_the_api_says_it() {
    assert_eq!(
        serde_json::to_string(&Status::Verified).expect("it serialises"),
        "\"verified\""
    );
    assert_eq!(
        serde_json::to_string(&Status::Failed).expect("it serialises"),
        "\"failed\""
    );
}
