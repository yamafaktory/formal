//! The walk through the states of a machine.

use std::fs;

use serde_json::json;

use super::*;

const SPEC: &str = "namespace Bounded\n\ninductive Action where\n  | inc\n  | reset\n\nstructure State where\n  count : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨min (s.count + 1) 2⟩\n  | .reset => ⟨0⟩\n\ndef count_at_most_two : State → Prop := fun s => s.count ≤ 2\n\ndef count_below_two : State → Prop := fun s => s.count < 2\n\nend Bounded\n";

fn lean_spec(dir: &TempDir) -> LeanSpec {
    written(dir, SPEC)
}

fn written(dir: &TempDir, text: &str) -> LeanSpec {
    let path = dir.path().join("Bounded.lean");
    fs::write(&path, text).expect("the spec is written");
    LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads")
}

fn told(fake: &Fake) -> Vec<(String, Duration)> {
    fake.told.lock().clone()
}

#[test]
fn a_native_walk_stops_at_two_million_states_after_two_minutes() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = compiled("", 1);
    Sessions::default()
        .open_spec(&fake, &cache(&dir), lean_spec(&dir))
        .expect("the spec compares nothing");
    assert_eq!(
        told(&fake),
        [("2000000".to_string(), Duration::from_mins(2))]
    );
}

#[test]
fn a_spec_that_raises_its_states_gets_a_longer_native_walk() {
    let dir = TempDir::new().expect("a temporary directory");
    let text = SPEC.replace(
        "end Bounded",
        "def states : Nat := 5_000_000\n\nend Bounded",
    );
    let fake = compiled("", 1);
    Sessions::default()
        .open_spec(&fake, &cache(&dir), written(&dir, &text))
        .expect("the spec compares nothing");
    assert_eq!(
        told(&fake),
        [("5000000".to_string(), Duration::from_mins(5))]
    );
}

#[test]
fn a_spec_that_lowers_its_states_keeps_two_minutes() {
    let dir = TempDir::new().expect("a temporary directory");
    let text = SPEC.replace("end Bounded", "def states : Nat := 1000\n\nend Bounded");
    let fake = compiled("", 1);
    Sessions::default()
        .open_spec(&fake, &cache(&dir), written(&dir, &text))
        .expect("the spec compares nothing");
    assert_eq!(told(&fake), [("1000".to_string(), Duration::from_mins(2))]);
}

fn explorations(fake: &Fake) -> usize {
    fake.seen
        .lock()
        .iter()
        .filter(|code| code.contains("FormalBounded.explore"))
        .count()
}

#[test]
fn an_invariant_that_held_to_the_depth_is_a_bound_and_is_not_explored_again() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = printing(&[
        "formal-bounded Bounded.count_at_most_two.always bounded 10 3\n",
        "formal-bounded Bounded.count_below_two.always falsified [Bounded.Action.inc, Bounded.Action.inc]\n",
    ]);
    let sessions = Sessions::default();
    let session = sessions
        .open_spec(&fake, &cache, lean_spec(&dir))
        .expect("the spec compares nothing");
    let bounded = session.lock().expect("a fresh session").bounded.clone();
    assert_eq!(bounded.len(), 1);
    assert_eq!(
        (bounded[0].id.as_str(), bounded[0].depth, bounded[0].states),
        ("Bounded.count_at_most_two.always", 10, 3)
    );
    sessions
        .open_spec(&fake, &cache, lean_spec(&dir))
        .expect("the spec compares nothing");
    assert_eq!(explorations(&fake), 1);
}

fn compiled(stdout: &str, code: i32) -> Fake {
    Fake {
        computed: Some(Captured {
            code: Some(code),
            stdout: stdout.to_string(),
            stderr: String::new(),
            timed_out: false,
        }),
        ..printing(&[])
    }
}

fn programs(fake: &Fake) -> usize {
    fake.programs.lock().len()
}

#[test]
fn an_invariant_the_walk_held_is_not_called_vacuous_by_the_search() {
    let dir = TempDir::new().expect("a temporary directory");
    let spec = lean_spec(&dir);
    let ids: Vec<&str> = spec.properties.iter().map(String::as_str).collect();
    let line = spec
        .search(&ids)
        .lines
        .into_iter()
        .find(|(id, _)| id == "Bounded.count_at_most_two.always")
        .map(|(_, line)| line)
        .expect("the invariant is searched");
    let gave_up = json!({
        "severity": "warning",
        "data": "Gave up after failing to generate values that fulfill the preconditions 100 times.",
        "pos": { "line": line, "column": 0 },
    });
    let fake = Fake {
        result: Some(LeanResult {
            success: true,
            output: gave_up.to_string(),
            errors: Vec::new(),
            ..LeanResult::default()
        }),
        ..compiled(
            "formal-bounded Bounded.count_at_most_two.always bounded 10 3\u{1e}",
            0,
        )
    };
    let session = Sessions::default()
        .open_spec(&fake, &cache(&dir), spec)
        .expect("the spec compares nothing");
    let session = session.lock().expect("a fresh session");
    assert_eq!(session.bounded.len(), 1);
    assert_eq!(session.vacuous, Vec::<String>::new());
}

#[test]
fn a_native_walk_answers_and_the_interpreter_never_runs() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = compiled(
        "formal-bounded Bounded.count_at_most_two.always bounded 10 3\u{1e}formal-bounded Bounded.count_below_two.always falsified [Bounded.Action.inc,\n Bounded.Action.inc]\u{1e}formal-bounded Bounded.step idle 10 3\u{1e}",
        0,
    );
    let sessions = Sessions::default();
    let session = sessions
        .open_spec(&fake, &cache, lean_spec(&dir))
        .expect("the spec compares nothing");
    {
        let session = session.lock().expect("a fresh session");
        assert_eq!(session.bounded.len(), 1);
        let [refutation] = session.refuted.as_slice() else {
            panic!("one refutation, got {:?}", session.refuted);
        };
        assert_eq!(
            refutation.counterexample,
            ["actions := [Bounded.Action.inc,\n Bounded.Action.inc]"]
        );
    }
    sessions
        .open_spec(&fake, &cache, lean_spec(&dir))
        .expect("the spec compares nothing");
    assert_eq!((programs(&fake), explorations(&fake)), (1, 0));
}

#[test]
fn a_program_that_fails_leaves_the_walk_to_the_interpreter() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = Fake {
        computed: compiled("", 1).computed,
        ..printing(&["formal-bounded Bounded.count_at_most_two.always bounded 10 3\n"])
    };
    let session = Sessions::default()
        .open_spec(&fake, &cache(&dir), lean_spec(&dir))
        .expect("the spec compares nothing");
    assert_eq!(session.lock().expect("a fresh session").bounded.len(), 1);
    assert_eq!((programs(&fake), explorations(&fake)), (1, 1));
}

#[test]
fn a_native_walk_that_timed_out_leaves_what_it_did_not_finish_to_the_interpreter() {
    let dir = TempDir::new().expect("a temporary directory");
    let mut fake = printing(&[
        "formal-bounded Bounded.count_below_two.always falsified [Bounded.Action.inc, Bounded.Action.inc]\n",
    ]);
    fake.computed = Some(Captured {
            code: None,
            stdout: "formal-bounded Bounded.count_at_most_two.always bounded 10 3\u{1e}formal-bounded Bounded.count_below_two.always falsified [Bounded.Action.inc".to_string(),
            stderr: String::new(),
            timed_out: true,
        });
    let session = Sessions::default()
        .open_spec(&fake, &cache(&dir), lean_spec(&dir))
        .expect("the spec compares nothing");
    let session = session.lock().expect("a fresh session");
    assert_eq!(session.bounded.len(), 1);
    let [refutation] = session.refuted.as_slice() else {
        panic!("one refutation, got {:?}", session.refuted);
    };
    assert_eq!(
        refutation.counterexample,
        ["actions := [Bounded.Action.inc, Bounded.Action.inc]"]
    );
    assert_eq!((programs(&fake), explorations(&fake)), (1, 1));
}

fn said(session: &Session, id: &str) -> Vec<String> {
    session
        .stopped
        .iter()
        .filter(|stopped| stopped.id == id)
        .map(|stopped| stopped.stop.to_string())
        .collect()
}

#[test]
fn a_native_walk_out_of_time_keeps_the_last_depth_it_finished_and_says_why() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let mut fake = printing(&[]);
    fake.computed = Some(Captured {
            code: None,
            stdout: String::new(),
            stderr: "formal-bounded Bounded.count_at_most_two.always bounded 1 2\nformal-bounded Bounded.count_at_most_two.always bounded 2 3\n".to_string(),
            timed_out: true,
        });
    let sessions = Sessions::default();
    let session = sessions
        .open_spec(&fake, &cache, lean_spec(&dir))
        .expect("the spec compares nothing");
    {
        let session = session.lock().expect("a fresh session");
        let bounded: Vec<(&str, u32, u32)> = session
            .bounded
            .iter()
            .map(|bound| (bound.id.as_str(), bound.depth, bound.states))
            .collect();
        assert_eq!(bounded, [("Bounded.count_at_most_two.always", 2, 3)]);
        assert_eq!(
            said(&session, "Bounded.count_at_most_two.always"),
            ["stopped: the native walk ran out of its 2 minutes"]
        );
    }
    sessions
        .open_spec(&fake, &cache, lean_spec(&dir))
        .expect("the spec compares nothing");
    assert_eq!(programs(&fake), 2);
}

#[test]
fn an_interpreter_that_walks_deeper_than_a_cut_native_walk_gives_the_answer() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let mut fake = printing(&[
        "formal-bounded Bounded.count_at_most_two.always bounded 10 3\n",
        "formal-bounded Bounded.count_below_two.always falsified [Bounded.Action.inc, Bounded.Action.inc]\n",
        "formal-bounded Bounded.step idle 10 3\n",
    ]);
    fake.computed = Some(Captured {
        code: None,
        stdout: String::new(),
        stderr: "formal-bounded Bounded.count_at_most_two.always bounded 1 2\n".to_string(),
        timed_out: true,
    });
    let sessions = Sessions::default();
    let session = sessions
        .open_spec(&fake, &cache, lean_spec(&dir))
        .expect("the spec compares nothing");
    {
        let session = session.lock().expect("a fresh session");
        let depths: Vec<u32> = session.bounded.iter().map(|bound| bound.depth).collect();
        assert_eq!(depths, [10]);
        assert_eq!(
            said(&session, "Bounded.count_at_most_two.always"),
            Vec::<String>::new()
        );
    }
    sessions
        .open_spec(&fake, &cache, lean_spec(&dir))
        .expect("the spec compares nothing");
    assert_eq!(explorations(&fake), 1);
}

#[test]
fn a_walk_cut_at_its_state_limit_says_so() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = printing(&["formal-bounded Bounded.count_at_most_two.always bounded 3 100001\n"]);
    let session = Sessions::default()
        .open_spec(&fake, &cache(&dir), lean_spec(&dir))
        .expect("the spec compares nothing");
    let session = session.lock().expect("a fresh session");
    assert_eq!(
        said(&session, "Bounded.count_at_most_two.always"),
        ["stopped: the walk reached its limit of 100000 states"]
    );
}

#[test]
fn a_walk_that_gives_no_answer_says_why() {
    let dir = TempDir::new().expect("a temporary directory");
    let mut fake = Fake {
        result: Some(LeanResult {
            success: false,
            output: "Lean verification timed out after 120s".to_string(),
            errors: vec![LeanError {
                severity: "error".to_string(),
                data: "timeout".to_string(),
                ..LeanError::default()
            }],
            ..LeanResult::default()
        }),
        ..Fake::default()
    };
    fake.computed = Some(Captured {
        code: None,
        stdout: String::new(),
        stderr: String::new(),
        timed_out: true,
    });
    let session = Sessions::default()
        .open_spec(&fake, &cache(&dir), lean_spec(&dir))
        .expect("the spec compares nothing");
    let session = session.lock().expect("a fresh session");
    assert_eq!(session.bounded, []);
    assert_eq!(
        said(&session, "Bounded.count_below_two.always"),
        [
            "not walked: the native walk ran out of its 2 minutes, and the interpreter ran out of time"
        ]
    );
}

#[test]
fn a_walk_without_a_program_names_the_interpreter_error() {
    let dir = TempDir::new().expect("a temporary directory");
    let spec = lean_spec(&dir);
    let mut ids = spec.explorable();
    ids.extend(spec.stepped());
    let ids: Vec<&str> = ids.iter().map(String::as_str).collect();
    let fake = Fake {
            answers: vec![(
                spec.exploration(&ids).lean_code,
                LeanResult {
                    success: false,
                    output: String::new(),
                    errors: vec![LeanError {
                        severity: "error".to_string(),
                        data: "maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>`".to_string(),
                        ..LeanError::default()
                    }],
                    ..LeanResult::default()
                },
            )],
            ..printing(&[])
        };
    let session = Sessions::default()
        .open_spec(&fake, &cache(&dir), lean_spec(&dir))
        .expect("the spec compares nothing");
    let session = session.lock().expect("a fresh session");
    assert_eq!(
        said(&session, "Bounded.count_at_most_two.always"),
        [
            "not walked: the native program did not build, and the interpreter stopped on an error: maximum recursion depth has been reached"
        ]
    );
}

#[test]
fn a_walk_error_keeps_the_lines_lean_indents_under_it() {
    let dir = TempDir::new().expect("a temporary directory");
    let spec = lean_spec(&dir);
    let mut ids = spec.explorable();
    ids.extend(spec.stepped());
    let ids: Vec<&str> = ids.iter().map(String::as_str).collect();
    let fake = Fake {
            answers: vec![(
                spec.exploration(&ids).lean_code,
                LeanResult {
                    success: false,
                    output: String::new(),
                    errors: vec![LeanError {
                        severity: "error".to_string(),
                        data: "failed to synthesize instance of type class\n  Decidable\n    (match s.count with\n    | 0 => True\n    | n => n < 2)\n\nHint: Type class instance resolution failures can be inspected".to_string(),
                        ..LeanError::default()
                    }],
                    ..LeanResult::default()
                },
            )],
            ..printing(&[])
        };
    let session = Sessions::default()
        .open_spec(&fake, &cache(&dir), lean_spec(&dir))
        .expect("the spec compares nothing");
    let session = session.lock().expect("a fresh session");
    assert_eq!(
        said(&session, "Bounded.count_at_most_two.always"),
        [
            "not walked: the native program did not build, and the interpreter stopped on an error: failed to synthesize instance of type class Decidable (match s.count with | 0 => True | n => n < 2)"
        ]
    );
}

#[test]
fn an_answer_the_interpreter_budget_cut_gives_way_to_a_native_walk() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let interpreted =
        printing(&["formal-bounded Bounded.count_at_most_two.always bounded 3 100001\n"]);
    let sessions = Sessions::default();
    sessions
        .open_spec(&interpreted, &cache, lean_spec(&dir))
        .expect("the spec compares nothing");
    let native = compiled(
        "formal-bounded Bounded.count_at_most_two.always bounded 10 3\u{1e}",
        0,
    );
    let session = sessions
        .open_spec(&native, &cache, lean_spec(&dir))
        .expect("the spec compares nothing");
    let bounded = session.lock().expect("a fresh session").bounded.clone();
    assert_eq!(
        (bounded[0].depth, bounded[0].states, programs(&native)),
        (10, 3, 1)
    );
}

#[test]
fn a_violation_the_exploration_found_is_a_refutation_with_its_trace() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = printing(&[
        "formal-bounded Bounded.count_below_two.always falsified [Bounded.Action.inc, Bounded.Action.inc]\n",
    ]);
    let session = Sessions::default()
        .open_spec(&fake, &cache(&dir), lean_spec(&dir))
        .expect("the spec compares nothing");
    let session = session.lock().expect("a fresh session");
    let [refutation] = session.refuted.as_slice() else {
        panic!("one refutation, got {:?}", session.refuted);
    };
    assert_eq!(refutation.id, "Bounded.count_below_two.always");
    assert_eq!(
        refutation.counterexample,
        ["actions := [Bounded.Action.inc, Bounded.Action.inc]"]
    );
    assert_eq!(session.bounded, []);
    assert_eq!(
        session.work_ids(),
        [
            "Bounded.count_at_most_two.always",
            "Bounded.count_below_two.always"
        ]
    );
}

#[test]
fn a_lean_that_printed_nothing_bounds_nothing_and_is_asked_again() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = Fake::default();
    let sessions = Sessions::default();
    for _ in 0..2 {
        let session = sessions
            .open_spec(&fake, &cache, lean_spec(&dir))
            .expect("the spec compares nothing");
        assert_eq!(session.lock().expect("a fresh session").bounded, []);
    }
    assert_eq!(explorations(&fake), 2);
}
