//! The checks and the keys of a session on a Lean spec.

use std::fs;

use formal_lean::verifier::Pos;
use formal_service::session::CompareError;

use super::*;

const SPEC: &str = include_str!("../../../../tests/fixtures/lean_spec/Demo.lean");

const PROOF: &str = "import Mathlib\n\nnamespace Demo\n\ntheorem double_even.holds : double_even := by\n  intro n\n  omega\n\nend Demo\n";

fn lean_spec(dir: &TempDir, text: &str) -> LeanSpec {
    let path = dir.path().join("Demo.lean");
    fs::write(&path, text).expect("the spec is written");
    LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads")
}

fn proof() -> Vec<(String, String)> {
    vec![("Demo.double_even".to_string(), PROOF.to_string())]
}

#[test]
fn a_failed_reading_of_the_spec_leaves_out_no_declaration() {
    let dir = TempDir::new().expect("a temporary directory");
    let spec = lean_spec(&dir, SPEC);
    let printed = [
            r#"formal-range {"name":"Demo.double_even","text":"def double_even : Prop :=\n  ∀ n, double n % 2 = 0"}"#,
            r#"formal-range {"name":"Demo.double_mono","text":"def double_mono : Prop := ∀ a b, a ≤ b → double a ≤ double b"}"#,
        ]
        .join("\n");
    let failed = LeanResult {
        success: false,
        output: serde_json::json!({ "severity": "information", "data": printed }).to_string(),
        ..LeanResult::default()
    };
    let fake = Fake {
        answers: vec![(spec.ranges(""), failed)],
        ..Fake::accepting()
    };
    let session = Sessions::default()
        .open_spec(&fake, &cache(&dir), spec.clone())
        .expect("Lean accepts the spec");
    let keys = session.lock().expect("a fresh session").keys.clone();
    assert_eq!(keys["Demo.double_mono"], spec.key("Demo.double_mono"));
}

#[test]
fn the_files_of_a_proof_are_kept_only_with_the_proof() {
    for undecided in [false, true] {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = Fake {
            result: Some(LeanResult {
                success: true,
                undecided,
                ..LeanResult::default()
            }),
            ..Fake::default()
        };
        let session = Sessions::default()
            .open_spec(&fake, &cache, lean_spec(&dir, SPEC))
            .expect("Lean accepts the spec");
        let mut session = session.lock().expect("a fresh session");
        session
            .check(&Checker::new(&fake, table()), &cache, &proof())
            .expect("the property is registered");
        assert!(session.verified.contains_key("Demo.double_even"));
        let files = ["one file", "another file"];
        session.keep_files(&cache, "Demo.double_even", &files);
        assert_eq!(
            session.came_from(&cache, "Demo.double_even", &files),
            !undecided
        );
    }
}

fn rejecting_at(line: u32) -> Fake {
    Fake {
        result: Some(LeanResult {
            success: false,
            output: String::new(),
            errors: vec![LeanError {
                severity: "error".to_string(),
                data: "omega could not prove the goal".to_string(),
                pos: Some(Pos {
                    line: Some(line),
                    column: Some(2),
                }),
                ..LeanError::default()
            }],
            ..LeanResult::default()
        }),
        ..Fake::default()
    }
}

#[test]
fn the_proofs_of_a_spec_are_checked_at_once() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let session = Sessions::default()
        .open_spec(&Fake::accepting(), &cache, lean_spec(&dir, SPEC))
        .expect("Lean accepts the spec");
    let pausing = Fake {
        pause: Some(Duration::from_millis(50)),
        meet: Some(Arc::new(Barrier::new(2))),
        lanes: 2,
        ..Fake::accepting()
    };
    let mono = PROOF
        .replace(
            "double_even.holds : double_even",
            "double_mono.holds : double_mono",
        )
        .replace("intro n", "intro a b h");
    let proofs = vec![
        ("Demo.double_even".to_string(), PROOF.to_string()),
        ("Demo.double_mono".to_string(), mono),
    ];
    let outcomes = session
        .lock()
        .expect("a fresh session")
        .check(&Checker::new(&pausing, table()), &cache, &proofs)
        .expect("both ids are registered");
    let ids: Vec<&str> = outcomes.iter().map(|outcome| outcome.id.as_str()).collect();
    assert_eq!(ids, ["Demo.double_even", "Demo.double_mono"]);
    assert_eq!(pausing.entered.lock().iter().max(), Some(&2));
}

#[test]
fn a_failed_proof_recovers_alone_once_the_first_runs_are_done() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let session = Sessions::default()
        .open_spec(&Fake::accepting(), &cache, lean_spec(&dir, SPEC))
        .expect("Lean accepts the spec");
    let failing = Fake {
        pause: Some(Duration::from_millis(20)),
        meet: Some(Arc::new(Barrier::new(2))),
        lanes: 2,
        ..Fake::rejecting()
    };
    let mono = PROOF
        .replace(
            "double_even.holds : double_even",
            "double_mono.holds : double_mono",
        )
        .replace("intro n", "intro a b h");
    let proofs = vec![
        ("Demo.double_even".to_string(), PROOF.to_string()),
        ("Demo.double_mono".to_string(), mono),
    ];
    let outcomes = session
        .lock()
        .expect("a fresh session")
        .check(&Checker::new(&failing, table()), &cache, &proofs)
        .expect("both ids are registered");
    assert!(outcomes.iter().all(|outcome| !outcome.verified()));
    let entered = failing.entered.lock().clone();
    assert!(entered.len() > 2, "the recovery chain ran: {entered:?}");
    assert_eq!(entered[..2].iter().max(), Some(&2), "{entered:?}");
    assert!(
        entered[2..].iter().all(|at_once| *at_once == 1),
        "{entered:?}"
    );
}

#[test]
fn a_spec_lean_rejects_opens_no_session() {
    let dir = TempDir::new().expect("a temporary directory");
    let opened =
        Sessions::default().open_spec(&Fake::rejecting(), &cache(&dir), lean_spec(&dir, SPEC));
    assert!(
        matches!(opened, Err(CompareError::Rejected(_))),
        "{:?}",
        opened.err()
    );
}

fn unknown(what: &str) -> LeanResult {
    LeanResult {
        success: false,
        errors: vec![LeanError {
            severity: "error".to_string(),
            data: format!("unknown identifier '{what}'"),
            ..LeanError::default()
        }],
        ..LeanResult::default()
    }
}

fn needing_mathlib(dir: &TempDir, with_mathlib: LeanResult) -> Fake {
    let source = lean_spec(dir, SPEC).source;
    Fake {
        answers: vec![
            (source.clone(), unknown("ℝ")),
            (format!("import Mathlib\n{source}"), with_mathlib),
        ],
        ..Fake::accepting()
    }
}

#[test]
fn a_spec_that_compiles_once_a_proof_imports_mathlib_opens_and_is_remembered() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = needing_mathlib(&dir, Fake::accepting().result.expect("an answer"));
    for _ in 0..2 {
        Sessions::default()
            .open_spec(&fake, &cache, lean_spec(&dir, SPEC))
            .expect("a proof can import Mathlib");
    }
    let source = lean_spec(&dir, SPEC).source;
    let alone = fake
        .seen
        .lock()
        .iter()
        .filter(|code| **code == source)
        .count();
    assert_eq!(alone, 1);
}

#[test]
fn a_spec_whose_run_with_mathlib_gives_no_verdict_opens() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = needing_mathlib(&dir, LeanResult::default());
    let opened = Sessions::default().open_spec(&fake, &cache(&dir), lean_spec(&dir, SPEC));
    assert!(opened.is_ok(), "{:?}", opened.err());
}

#[test]
fn without_mathlib_a_spec_lean_rejects_is_refused_at_once() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = Fake {
        without_mathlib: true,
        ..needing_mathlib(&dir, Fake::accepting().result.expect("an answer"))
    };
    let opened = Sessions::default().open_spec(&fake, &cache(&dir), lean_spec(&dir, SPEC));
    assert!(
        matches!(opened, Err(CompareError::Rejected(_))),
        "{:?}",
        opened.err()
    );
    let tried = fake
        .seen
        .lock()
        .iter()
        .any(|code| code.starts_with("import Mathlib\n"));
    assert!(!tried);
}

#[test]
fn a_spec_lean_accepted_once_is_not_checked_alone_again() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = Fake::accepting();
    let source = lean_spec(&dir, SPEC).source;
    for _ in 0..2 {
        Sessions::default()
            .open_spec(&fake, &cache, lean_spec(&dir, SPEC))
            .expect("Lean accepts the spec");
    }
    let alone = fake
        .seen
        .lock()
        .iter()
        .filter(|code| **code == source)
        .count();
    assert_eq!(alone, 1);
}

#[test]
fn every_property_of_the_spec_is_work() {
    let dir = TempDir::new().expect("a temporary directory");
    let session = Sessions::default()
        .open_spec(&Fake::default(), &cache(&dir), lean_spec(&dir, SPEC))
        .expect("Lean evaluates the spec");
    let session = session.lock().expect("a fresh session");
    assert_eq!(session.work_ids(), ["Demo.double_even", "Demo.double_mono"]);
}

#[test]
fn lean_sees_the_proof_after_the_spec_and_held_to_its_statement() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = Fake::accepting();
    let session = Sessions::default()
        .open_spec(&Fake::default(), &cache, lean_spec(&dir, SPEC))
        .expect("Lean evaluates the spec");
    session
        .lock()
        .expect("a fresh session")
        .check(&Checker::new(&fake, table()), &cache, &proof())
        .expect("the property is registered");

    let seen = fake.seen.lock();
    let code = seen.first().expect("Lean was asked");
    assert!(
        code.starts_with("import Mathlib\nnamespace Demo\n"),
        "{code}"
    );
    assert!(
        code.ends_with("\n#formal_holds \"Demo.double_even\"\n"),
        "{code}"
    );
}

fn proving(dir: &TempDir, cache: &ProofCache, fake: &Fake) -> Vec<String> {
    let session = Sessions::default()
        .open_spec(&Fake::default(), cache, lean_spec(dir, SPEC))
        .expect("Lean evaluates the spec");
    let mut session = session.lock().expect("a fresh session");
    session
        .prove(
            &Checker::new(fake, table()),
            cache,
            &["Demo.double_even".to_string()],
        )
        .into_iter()
        .map(|outcome| outcome.id)
        .collect()
}

#[test]
fn the_bounds_of_open_invariants_share_the_lanes_and_leave_one_free() {
    let machine = "namespace M\n\nstructure State where\n  n : Nat\n\ninductive Action where\n  | up\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .up => ⟨s.n + 1⟩\n\ndef a (s : State) : Prop := s.n < 7\ndef b (s : State) : Prop := s.n < 8\ndef c (s : State) : Prop := s.n < 9\n\nend M\n";
    for (lanes, together) in [(1, 1), (2, 1), (4, 3)] {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let session = Sessions::default()
            .open_spec(&Fake::default(), &cache, lean_spec(&dir, machine))
            .expect("Lean evaluates the spec");
        let mut session = session.lock().expect("a fresh session");
        let fake = Fake {
            lanes,
            ..Fake::rejecting()
        };
        let ids: Vec<String> = session.work_ids().iter().map(ToString::to_string).collect();
        session.prove(&Checker::new(&fake, table()), &cache, &ids);
        assert_eq!(*fake.bounding.lock(), (0, together), "{lanes} lanes");
    }
}

#[test]
fn a_property_the_tactics_prove_is_recovered() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = Fake::accepting();
    assert_eq!(proving(&dir, &cache, &fake), ["Demo.double_even"]);
    let session = Sessions::default()
        .open_spec(&Fake::default(), &cache, lean_spec(&dir, SPEC))
        .expect("Lean evaluates the spec");
    let session = session.lock().expect("a fresh session");
    assert_eq!(session.origin("Demo.double_even"), Origin::Cache);
}

#[test]
fn the_attempt_on_a_core_spec_opens_with_its_definitions_and_holds_no_mathlib_tactic() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = rejecting_at(5);
    proving(&dir, &cache(&dir), &fake);
    let seen = fake.seen.lock();
    let code = seen.first().expect("Lean was asked");
    assert!(code.contains("simp only [Demo.double,"), "{code}");
    assert!(!code.contains("linarith"), "{code}");
}

fn attempt_line(dir: &TempDir) -> u32 {
    let index = lean_spec(dir, SPEC)
        .compose(
            "Demo.double_even",
            "theorem Demo.double_even.holds : Demo.double_even := by\n  sorry\n",
        )
        .lean_code
        .split('\n')
        .position(|line| line.starts_with("theorem Demo.double_even.holds"))
        .expect("the attempt is in the file");
    u32::try_from(index + 1).expect("a small file")
}

#[test]
fn a_property_lean_answered_no_to_is_not_tried_again() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = rejecting_at(attempt_line(&dir));
    assert_eq!(proving(&dir, &cache, &fake), Vec::<String>::new());
    assert_eq!(proving(&dir, &cache, &fake), Vec::<String>::new());
    assert_eq!(*fake.calls.lock(), 1);
}

#[test]
fn an_error_outside_the_attempt_is_tried_again() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = rejecting_at(1);
    proving(&dir, &cache, &fake);
    proving(&dir, &cache, &fake);
    assert_eq!(*fake.calls.lock(), 2);
}

#[test]
fn a_property_lean_gave_no_answer_on_is_tried_again() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = Fake::default();
    proving(&dir, &cache, &fake);
    proving(&dir, &cache, &fake);
    assert_eq!(*fake.calls.lock(), 2);
}

#[test]
fn an_attempt_that_ran_out_of_time_is_not_tried_again_within_the_hour() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = Fake {
        result: Some(LeanResult {
            errors: vec![LeanError {
                severity: "error".to_string(),
                data: "timeout".to_string(),
                line: Some(0),
                col: Some(0),
                pos: None,
            }],
            ..LeanResult::default()
        }),
        ..Fake::default()
    };
    proving(&dir, &cache, &fake);
    proving(&dir, &cache, &fake);
    assert_eq!(*fake.calls.lock(), 1);
}

#[test]
fn an_error_in_the_proof_names_the_proof_line() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let spec = lean_spec(&dir, SPEC);
    let omega = spec
        .compose("Demo.double_even", PROOF)
        .lean_code
        .split('\n')
        .position(|line| line == "  omega")
        .expect("the proof is in the file");
    let fake = rejecting_at(u32::try_from(omega + 1).expect("it fits"));
    let session = Sessions::default()
        .open_spec(&Fake::default(), &cache, spec)
        .expect("Lean evaluates the spec");
    let outcomes = session
        .lock()
        .expect("a fresh session")
        .check(&Checker::new(&fake, table()), &cache, &proof())
        .expect("the property is registered");
    let outcome = outcomes.first().expect("one outcome");
    assert_eq!((outcome.line, outcome.col), (Some(7), Some(2)));
}

#[test]
fn an_error_in_the_spec_names_no_line() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = rejecting_at(3);
    let session = Sessions::default()
        .open_spec(&Fake::default(), &cache, lean_spec(&dir, SPEC))
        .expect("Lean evaluates the spec");
    let outcomes = session
        .lock()
        .expect("a fresh session")
        .check(&Checker::new(&fake, table()), &cache, &proof())
        .expect("the property is registered");
    let outcome = outcomes.first().expect("one outcome");
    assert_eq!((outcome.line, outcome.col), (None, None));
}

#[test]
fn a_proof_stays_cached_until_the_spec_changes() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = Fake::accepting();
    let sessions = Sessions::default();
    sessions
        .open_spec(&Fake::default(), &cache, lean_spec(&dir, SPEC))
        .expect("Lean evaluates the spec")
        .lock()
        .expect("a fresh session")
        .check(&Checker::new(&fake, table()), &cache, &proof())
        .expect("the property is registered");

    let same = sessions
        .open_spec(&Fake::default(), &cache, lean_spec(&dir, SPEC))
        .expect("Lean evaluates the spec");
    assert_eq!(
        same.lock().expect("a fresh session").cached_ids(),
        ["Demo.double_even"]
    );
    let edited = sessions
        .open_spec(
            &Fake::default(),
            &cache,
            lean_spec(&dir, &SPEC.replace("n + n", "2 * n")),
        )
        .expect("Lean evaluates the spec");
    assert_eq!(
        edited.lock().expect("a fresh session").cached_ids(),
        Vec::<&str>::new()
    );
}
