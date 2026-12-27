//! One proof text that answers several properties.

use tempfile::TempDir;

use super::*;

const BOTH: &str = "theorem S.p.holds : S.p := trivial\ntheorem S.q.holds : S.q := trivial\n";

fn spec(dir: &TempDir) -> LeanSpec {
    let path = dir.path().join("S.lean");
    std::fs::write(
        &path,
        "namespace S\ndef p : Prop := True\ndef q : Prop := True\ndef r : Prop := True\nend S\n",
    )
    .expect("writable");
    LeanSpec::load(&path.to_string_lossy()).expect("it loads")
}

fn checked(fake: &Fake, submissions: &[Submission]) -> Vec<Outcome> {
    let dir = TempDir::new().expect("a temporary directory");
    Checker::new(fake, table()).check_all_against(&spec(&dir), submissions, None)
}

fn shared() -> [Submission; 3] {
    [
        Submission::new("S.p", BOTH),
        Submission::new("S.r", "theorem S.r.holds : S.r := trivial\n"),
        Submission::new("S.q", BOTH),
    ]
}

#[test]
fn it_costs_one_run_that_states_each_of_them() {
    let fake = Fake::default();
    let outcomes = checked(&fake, &shared());
    assert!(outcomes.iter().all(Outcome::verified), "{outcomes:?}");
    let ids: Vec<&str> = outcomes.iter().map(|outcome| outcome.id.as_str()).collect();
    assert_eq!(ids, ["S.p", "S.r", "S.q"]);
    let asked = fake.verified.lock();
    assert_eq!(asked.len(), 2, "{asked:?}");
    assert!(
        asked
            .iter()
            .any(|code| code.contains("#formal_holds \"S.p\"")
                && code.contains("#formal_holds \"S.q\"")),
        "{asked:?}"
    );
}

#[test]
fn an_error_on_a_line_of_the_proof_is_the_error_of_each_of_them() {
    let dir = TempDir::new().expect("a temporary directory");
    let first = spec(&dir)
        .compose("S.p", BOTH)
        .lean_code
        .lines()
        .position(|line| line.starts_with("theorem S.p.holds"))
        .expect("the proof is there");
    let line = u32::try_from(first + 1).expect("a line");
    let fake = Fake::answering(fail("type mismatch", line, 4, "noise"));
    let [p, _, q] = shared();
    let outcomes = checked(&fake, &[p, q]);
    assert_eq!(fake.verify_calls(), 1);
    for outcome in &outcomes {
        assert_eq!(
            (outcome.error.as_str(), outcome.line),
            ("type mismatch", Some(1))
        );
    }
}

#[test]
fn an_error_outside_the_proof_is_settled_for_each_of_them_alone() {
    let fake = Fake::answering(fail("there is no theorem `S.q.holds`", 9999, 0, "noise"));
    let [p, _, q] = shared();
    let outcomes = checked(&fake, &[p, q]);
    assert!(!outcomes.iter().any(Outcome::verified));
    let asked = fake.verified.lock();
    let both = |code: &String| {
        code.contains("#formal_holds \"S.p\"") && code.contains("#formal_holds \"S.q\"")
    };
    assert_eq!(
        asked.iter().filter(|code| both(code)).count(),
        1,
        "{asked:?}"
    );
    assert!(asked.len() > 2, "{asked:?}");
}

#[test]
fn a_run_out_of_time_is_not_repeated_for_each_of_them() {
    let fake = Fake::answering(fail("Lean took more than 120s", 0, 0, ""));
    let [p, _, q] = shared();
    let outcomes = checked(&fake, &[p, q]);
    assert_eq!(fake.verify_calls(), 1);
    for outcome in &outcomes {
        assert!(!outcome.verified());
        assert_eq!(outcome.error, "Lean took more than 120s");
    }
}

#[test]
fn a_failure_of_the_second_check_is_settled_for_each_of_them_alone() {
    let late = format!("{RECHECK_FAILED}con-ron took more than 120s");
    let fake = Fake::answering(fail(&late, 9999, 0, ""));
    let [p, _, q] = shared();
    checked(&fake, &[p, q]);
    assert_eq!(fake.verify_calls(), 3);
}

#[test]
fn an_error_that_names_one_of_them_first_is_settled_for_each_alone() {
    let named = fail("`S.q.holds` does not state `S.q`", 9999, 0, "noise");
    let sorry = fail("declaration uses `sorry`", 8, 0, "noise");
    let mixed = LeanResult {
        errors: [named.errors, sorry.errors].concat(),
        ..named
    };
    let fake = Fake::answering(mixed);
    let [p, _, q] = shared();
    checked(&fake, &[p, q]);
    assert_eq!(fake.verify_calls(), 3);
}

#[test]
fn a_failed_tactic_is_recovered_once_for_all_of_them() {
    let dir = TempDir::new().expect("a temporary directory");
    let spec = spec(&dir);
    let proof = "theorem S.p.holds : S.p := trivial\ntheorem S.q.holds : S.q := by\n  omega\n";
    let composed = spec.compose("S.p", proof).lean_code;
    let at = composed
        .lines()
        .position(|line| line == "  omega")
        .expect("it is there");
    let fake = Scripted {
        asked: Shared::default(),
        line: u32::try_from(at + 1).expect("a line"),
    };
    let outcomes = Checker::new(&fake, table()).check_all_against(
        &spec,
        &[Submission::new("S.p", proof), Submission::new("S.q", proof)],
        None,
    );
    assert!(
        outcomes
            .iter()
            .all(|outcome| outcome.verified() && outcome.recovered),
        "{outcomes:?}"
    );
    assert_eq!(*fake.asked.lock(), 2);
}

struct Scripted {
    asked: Shared<usize>,
    line: u32,
}

impl Verifier for Scripted {
    fn verify(&self, _lean_code: &str, _timeout: Option<Duration>) -> LeanResult {
        let mut asked = self.asked.lock();
        *asked += 1;
        if *asked == 1 {
            fail("omega failed", self.line, 2, "")
        } else {
            ok()
        }
    }

    fn verify_batch(
        &self,
        _entries: &mut [BatchEntry],
        _timeout: Option<Duration>,
    ) -> Option<Vec<(String, LeanResult)>> {
        None
    }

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
}
