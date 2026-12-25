//! The second check of a proof.

use tempfile::TempDir;

use super::*;

type Asked = (String, Option<(String, Vec<String>)>);

#[derive(Default)]
struct Recording {
    asked: Shared<Vec<Asked>>,
    batches: bool,
    refuses: bool,
}

impl Verifier for Recording {
    fn verify(&self, _lean_code: &str, _timeout: Option<Duration>) -> LeanResult {
        unreachable!("a proof someone sent is checked with `check`")
    }

    fn check(&self, _lean_code: &str, _timeout: Option<Duration>) -> LeanResult {
        LeanResult {
            success: true,
            ..LeanResult::default()
        }
    }

    fn verify_batch(
        &self,
        entries: &mut [BatchEntry],
        timeout: Option<Duration>,
    ) -> Option<Vec<(String, LeanResult)>> {
        self.batches.then(|| {
            entries
                .iter()
                .map(|entry| (entry.key.clone(), self.check("", timeout)))
                .collect()
        })
    }

    fn recheck(
        &self,
        result: LeanResult,
        lean_code: &str,
        spec: Option<(&str, &[&str])>,
        _timeout: Option<Duration>,
    ) -> LeanResult {
        self.asked.lock().push((
            lean_code.to_string(),
            spec.map(|(trusted, ids)| {
                (
                    trusted.to_string(),
                    ids.iter().map(ToString::to_string).collect(),
                )
            }),
        ));
        if self.refuses {
            return fail(RECHECK_FAILED, 1, 0, "");
        }
        result
    }

    fn recheck_batch(
        &self,
        results: Vec<(String, LeanResult)>,
        _timeout: Option<Duration>,
    ) -> Vec<(String, LeanResult)> {
        let asked = results.iter().map(|(key, _)| (key.clone(), None));
        self.asked.lock().extend(asked);
        results
    }
}

const PROOF: &str = "theorem S.p.holds : S.p := by\n  have _ := \"\nimport Init theorem smuggled : True := trivial\"\n  trivial\n";

#[test]
fn a_spec_proof_is_checked_again_after_the_spec_alone() {
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("S.lean");
    std::fs::write(&path, "namespace S\n\ndef p : Prop := True\n\nend S\n").expect("writable");
    let spec = LeanSpec::load(&path.to_string_lossy()).expect("it loads");
    let fake = Recording::default();
    let outcomes = Checker::new(&fake, table()).check_all_against(
        &spec,
        &[Submission::new("S.p", PROOF)],
        None,
    );
    assert!(outcomes[0].verified(), "{outcomes:?}");
    let asked = fake.asked.lock();
    let [(lean_code, Some((trusted, ids)))] = asked.as_slice() else {
        panic!("one recheck with the spec, got {asked:?}");
    };
    assert_eq!(lean_code, PROOF);
    assert_eq!(*ids, ["S.p"]);
    assert!(trusted.contains("def p : Prop := True"), "{trusted}");
    assert!(!trusted.contains("smuggled"), "{trusted}");
}

#[test]
fn a_spec_proof_that_takes_the_next_command_is_not_proved() {
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("S.lean");
    std::fs::write(&path, "namespace S\n\ndef p : Prop := True\n\nend S\n").expect("writable");
    let spec = LeanSpec::load(&path.to_string_lossy()).expect("it loads");
    let open = "theorem S.p.holds : S.p := trivial\nset_option maxRecDepth 1000 in\n";
    let outcomes = Checker::new(&Recording::default(), table()).check_all_against(
        &spec,
        &[Submission::new("S.p", open)],
        None,
    );
    assert!(!outcomes[0].verified(), "{outcomes:?}");
}

#[test]
fn a_spec_proof_that_the_second_check_refuses_is_not_proved() {
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("S.lean");
    std::fs::write(&path, "namespace S\n\ndef p : Prop := True\n\nend S\n").expect("writable");
    let spec = LeanSpec::load(&path.to_string_lossy()).expect("it loads");
    let fake = Recording {
        refuses: true,
        ..Recording::default()
    };
    let outcomes = Checker::new(&fake, table()).check_all_against(
        &spec,
        &[Submission::new("S.p", PROOF)],
        None,
    );
    assert!(!outcomes[0].verified(), "{outcomes:?}");
}

#[test]
fn a_proof_without_a_spec_is_checked_again_on_its_own() {
    let fake = Recording::default();
    let outcomes = Checker::new(&fake, table()).check_batch(&[Submission::new("t", PROOF)], None);
    assert!(outcomes[0].verified(), "{outcomes:?}");
    assert_eq!(*fake.asked.lock(), [(PROOF.to_string(), None)]);
}

#[test]
fn each_proof_of_a_batch_is_checked_again() {
    let fake = Recording {
        batches: true,
        ..Recording::default()
    };
    let outcomes = Checker::new(&fake, table()).check_batch(
        &[Submission::new("t", PROOF), Submission::new("u", PROOF)],
        None,
    );
    assert!(outcomes.iter().all(Outcome::verified), "{outcomes:?}");
    assert_eq!(
        *fake.asked.lock(),
        [("t".to_string(), None), ("u".to_string(), None)]
    );
}
