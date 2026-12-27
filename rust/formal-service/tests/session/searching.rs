//! The search for counterexamples, and the goals of a failed proof that they refute.

use std::fs;

use formal_service::{
    checker::Outcome,
    session::{
        NoAnswer,
        Unsearched,
        dead_ends,
    },
};
use serde_json::json;

use super::*;

const SPEC: &str = "namespace Demo\n\ndef double (n : Nat) : Nat := n + n\n\ndef double_odd : Prop := ∀ n, double n % 2 = 1\n\ndef double_mono : Prop := ∀ a b, a ≤ b → double a ≤ double b\n\nend Demo\n";

const FOUND: &str = "\n===================\nFound a counter-example!\nn := 0\nissue: 0 = 1 does not hold\n(0 shrinks)\n-------------------";

fn lean_spec(dir: &TempDir) -> LeanSpec {
    let path = dir.path().join("Demo.lean");
    fs::write(&path, SPEC).expect("the spec is written");
    LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads")
}

fn answering(spec: &LeanSpec, said: &[(&str, &str)]) -> Fake {
    let ids: Vec<&str> = spec.properties.iter().map(String::as_str).collect();
    let search = spec.search(&ids);
    let output: Vec<String> = said
        .iter()
        .map(|(id, data)| {
            let line = search
                .lines
                .iter()
                .find(|(searched, _)| searched == id)
                .map(|(_, line)| *line)
                .expect("the property is searched");
            json!({ "severity": "error", "data": data, "pos": { "line": line, "column": 0 } })
                .to_string()
        })
        .collect();
    Fake {
        result: Some(LeanResult {
            success: false,
            output: output.join("\n"),
            errors: Vec::new(),
            ..LeanResult::default()
        }),
        ..Fake::default()
    }
}

const SPLIT: &str =
    "unsolved goals\ncase left\nn : Nat\n⊢ double n % 2 = 0\n\ncase right\nn : Nat\n⊢ n = 5";

fn goals_answering(spec: &LeanSpec, said: &[(&str, &str)]) -> Fake {
    let goals: Vec<&str> = said.iter().map(|(goal, _)| *goal).collect();
    let search = spec.goal_search(&goals);
    let output: Vec<String> = said
        .iter()
        .zip(&search.lines)
        .map(|((_, data), (_, line))| {
            json!({ "severity": "error", "data": data, "pos": { "line": line, "column": 0 } })
                .to_string()
        })
        .collect();
    Fake {
        answers: vec![(
            search.lean_code,
            LeanResult {
                output: output.join("\n"),
                ..LeanResult::default()
            },
        )],
        ..Fake::default()
    }
}

fn rerunning(mut fake: Fake, spec: &LeanSpec, failed: &[Outcome]) -> Fake {
    fake.answers.extend(failed.iter().map(|outcome| {
        (
            spec.typed_goals(&outcome.id, &outcome.lean_code),
            LeanResult {
                errors: vec![LeanError {
                    severity: "error".to_string(),
                    data: outcome.error.clone(),
                    ..LeanError::default()
                }],
                ..LeanResult::default()
            },
        )
    }));
    fake
}

#[test]
fn a_false_goal_a_failed_proof_leaves_is_a_dead_end_and_the_answer_is_kept() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let spec = lean_spec(&dir);
    let fake = goals_answering(
        &spec,
        &[
            (
                "∀ (n : Nat), double n % 2 = 0",
                "Unable to find a counter-example",
            ),
            ("∀ (n : Nat), n = 5", FOUND),
        ],
    );
    let failed = [Outcome::rejected("Demo.double_odd", "", SPLIT, "")];
    let fake = rerunning(fake, &spec, &failed);
    let found = dead_ends(&fake, &cache, &spec, &failed);
    let [dead] = found.as_slice() else {
        panic!("one dead end, got {found:?}");
    };
    assert_eq!(dead.id, "Demo.double_odd");
    assert_eq!(
        dead.to_string(),
        "dead end: case right fails for n := 0 (0 = 1 does not hold). No tactic proves it, so go back to the step that made it."
    );
    let again = Fake::default();
    assert_eq!(dead_ends(&again, &cache, &spec, &failed), found);
    assert_eq!(*again.calls.lock(), 0);
}

#[test]
fn goals_without_a_case_are_named_by_their_place() {
    let dir = TempDir::new().expect("a temporary directory");
    let spec = lean_spec(&dir);
    let fake = goals_answering(
        &spec,
        &[
            ("∀ (n : Nat), n = 4", FOUND),
            ("∀ (n : Nat), n = 5", FOUND),
            ("∀ (n : Nat), n = 6", FOUND),
        ],
    );
    let two = "unsolved goals\nn : Nat\n⊢ n = 4\n\nn : Nat\n⊢ n = 5";
    let one = "unsolved goals\nn : Nat\n⊢ n = 6";
    let failed = [
        Outcome::rejected("Demo.double_odd", "", two, ""),
        Outcome::rejected("Demo.double_mono", "", one, ""),
    ];
    let fake = rerunning(fake, &spec, &failed);
    let goals: Vec<String> = dead_ends(&fake, &cache(&dir), &spec, &failed)
        .into_iter()
        .map(|dead| format!("{} {}", dead.id, dead.goal))
        .collect();
    assert_eq!(
        goals,
        [
            "Demo.double_odd goal 1",
            "Demo.double_odd goal 2",
            "Demo.double_mono the goal"
        ]
    );
}

#[test]
fn a_goal_whose_text_runs_code_is_never_searched() {
    let dir = TempDir::new().expect("a temporary directory");
    let spec = lean_spec(&dir);
    let error = "unsolved goals\n⊢ IO.println \"x\" = pure ()";
    let failed = [Outcome::rejected("Demo.double_odd", "", error, "")];
    let fake = rerunning(Fake::default(), &spec, &failed);
    assert_eq!(dead_ends(&fake, &cache(&dir), &spec, &failed), []);
    assert_eq!(*fake.seen.lock(), [spec.typed_goals("Demo.double_odd", "")]);
}

#[test]
fn a_counterexample_lean_found_is_a_refutation_and_the_property_stays_work() {
    let dir = TempDir::new().expect("a temporary directory");
    let spec = lean_spec(&dir);
    let fake = answering(
        &spec,
        &[
            ("Demo.double_odd", FOUND),
            ("Demo.double_mono", "Unable to find a counter-example"),
        ],
    );
    let session = Sessions::default()
        .open_spec(&fake, &cache(&dir), spec)
        .expect("the spec compares nothing");
    let session = session.lock().expect("a fresh session");
    let [refutation] = session.refuted.as_slice() else {
        panic!("one refutation, got {:?}", session.refuted);
    };
    assert_eq!(refutation.id, "Demo.double_odd");
    assert_eq!(refutation.counterexample, ["n := 0"]);
    assert_eq!(refutation.issue, "0 = 1 does not hold");
    assert_eq!(session.work_ids(), ["Demo.double_odd", "Demo.double_mono"]);
}

#[test]
fn a_search_that_never_met_the_hypotheses_marks_the_property_vacuous_and_keeps_it_work() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let spec = lean_spec(&dir);
    let fake = answering(
        &spec,
        &[
            ("Demo.double_odd", "Unable to find a counter-example"),
            (
                "Demo.double_mono",
                "Gave up after failing to generate values that fulfill the preconditions 100 times.",
            ),
        ],
    );
    let sessions = Sessions::default();
    for _ in 0..2 {
        let session = sessions
            .open_spec(&fake, &cache, spec.clone())
            .expect("the spec compares nothing");
        let session = session.lock().expect("a fresh session");
        assert_eq!(session.vacuous, ["Demo.double_mono"]);
        assert_eq!(session.refuted, []);
        assert_eq!(session.work_ids(), ["Demo.double_odd", "Demo.double_mono"]);
    }
    let search_file = spec
        .search(&["Demo.double_odd", "Demo.double_mono"])
        .lean_code;
    let searches = fake
        .seen
        .lock()
        .iter()
        .filter(|code| **code == search_file)
        .count();
    assert_eq!(searches, 1);
}

fn ending(data: Option<&str>, limit: Duration) -> Fake {
    Fake {
        result: Some(LeanResult {
            errors: data
                .map(|data| LeanError {
                    severity: "error".to_string(),
                    data: data.to_string(),
                    ..LeanError::default()
                })
                .into_iter()
                .collect(),
            ..LeanResult::default()
        }),
        limit,
        ..Fake::default()
    }
}

#[test]
fn a_search_that_ran_out_of_time_is_run_again_only_under_another_limit() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let spec = lean_spec(&dir);
    for (seconds, runs) in [(6, 4), (6, 0), (90, 4), (90, 0)] {
        let fake = ending(Some("timeout"), Duration::from_secs(seconds));
        let found = search(&fake, &cache, &spec);
        assert_eq!(found.unsearched.len(), spec.properties.len());
        assert!(
            found
                .unsearched
                .iter()
                .all(|lost| lost.why == NoAnswer::Time)
        );
        assert_eq!(fake.seen.lock().len(), runs, "{seconds}");
    }
}

#[test]
fn a_search_that_runs_out_of_time_keeps_what_the_bare_one_finds() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let spec = lean_spec(&dir);
    let bare = answering(
        &spec.bare(),
        &[
            ("Demo.double_odd", FOUND),
            (
                "Demo.double_mono",
                "Failed to create an instance.\nWhat to do:",
            ),
        ],
    );
    let late = Fake {
        answers: vec![(
            spec.search(&["Demo.double_odd", "Demo.double_mono"])
                .lean_code,
            ending(Some("timeout"), Duration::ZERO)
                .result
                .expect("the run ends"),
        )],
        ..bare
    };
    let found = search(&late, &cache, &spec);
    assert_eq!(found.refuted.len(), 1);
    assert_eq!(found.refuted[0].id, "Demo.double_odd");
    assert_eq!(
        found.unsearched,
        [Unsearched {
            id: "Demo.double_mono".to_string(),
            why: NoAnswer::Time,
        }]
    );
}

#[test]
fn a_goal_search_that_ran_out_of_time_is_not_run_again_at_the_next_check() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let spec = lean_spec(&dir);
    let failed = [Outcome::rejected("Demo.double_odd", "", SPLIT, "")];
    let runs = || {
        let late = ending(Some("timeout"), Duration::from_secs(6));
        let fake = rerunning(late, &spec, &failed);
        assert_eq!(dead_ends(&fake, &cache, &spec, &failed), []);
        let seen = fake.seen.lock();
        seen.iter()
            .filter(|code| code.contains("plausible (config"))
            .count()
    };
    assert_eq!(runs(), 4);
    assert_eq!(runs(), 0);
}

#[test]
fn a_remembered_timeout_is_not_remembered_for_longer_by_a_second_open() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let spec = lean_spec(&dir);
    let written = || -> Vec<(std::path::PathBuf, std::time::SystemTime)> {
        let mut files = vec![dir.path().to_path_buf()];
        let mut found = Vec::new();
        while let Some(path) = files.pop() {
            if path.is_dir() {
                files.extend(
                    std::fs::read_dir(&path)
                        .expect("the directory reads")
                        .map(|entry| entry.expect("the entry reads").path()),
                );
            } else {
                let changed = path.metadata().and_then(|found| found.modified());
                found.push((path, changed.expect("the file has a time")));
            }
        }
        found.sort();
        found
    };
    search(
        &ending(Some("timeout"), Duration::from_secs(6)),
        &cache,
        &spec,
    );
    let before = written();
    assert!(before.len() > 1);
    std::thread::sleep(Duration::from_millis(20));
    search(
        &ending(Some("timeout"), Duration::from_secs(6)),
        &cache,
        &spec,
    );
    assert_eq!(written(), before);
}

#[test]
fn a_search_where_lean_died_is_said_and_run_again_only_after_an_hour() {
    for (said, runs) in [(None, [2, 2]), (Some(UNAUDITED), [4, 0])] {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let spec = lean_spec(&dir);
        for runs in runs {
            let fake = ending(said, Duration::from_secs(60));
            let found = search(&fake, &cache, &spec);
            assert_eq!(found.unsearched.len(), spec.properties.len());
            assert!(
                found
                    .unsearched
                    .iter()
                    .all(|lost| lost.why == NoAnswer::Silent)
            );
            assert_eq!(fake.seen.lock().len(), runs);
        }
    }
}

#[test]
fn a_slow_property_leaves_time_for_the_others_on_any_number_of_lanes() {
    for lanes in [1, 2, 4] {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let spec = lean_spec(&dir);
        let last = spec.properties.last().expect("a property").clone();
        let alone = spec.search(&[last.as_str()]);
        let found = json!({
            "severity": "error",
            "data": FOUND,
            "pos": { "line": alone.lines[0].1, "column": 0 },
        });
        let fake = Fake {
            answers: vec![(
                alone.lean_code,
                LeanResult {
                    output: found.to_string(),
                    ..LeanResult::default()
                },
            )],
            takes_its_time: true,
            lanes,
            ..ending(Some("timeout"), Duration::from_millis(600))
        };
        let answers = search(&fake, &cache, &spec);
        assert_eq!(answers.refuted.len(), 1, "{lanes} lanes");
        assert_eq!(answers.refuted[0].id, last);
        assert!(
            answers
                .unsearched
                .iter()
                .all(|lost| lost.why == NoAnswer::Time)
        );
    }
}

#[test]
fn each_property_without_an_answer_says_what_its_own_search_did() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let spec = lean_spec(&dir);
    let first = spec.search(&[spec.properties[0].as_str()]).lean_code;
    let timed_out = ending(Some("timeout"), Duration::ZERO)
        .result
        .expect("the run ends");
    let fake = Fake {
        answers: vec![(first, timed_out)],
        ..ending(Some(UNAUDITED), Duration::from_secs(60))
    };
    for _ in 0..2 {
        let why: Vec<NoAnswer> = search(&fake, &cache, &spec)
            .unsearched
            .into_iter()
            .map(|lost| lost.why)
            .collect();
        assert_eq!(why, [NoAnswer::Time, NoAnswer::Silent]);
    }
}

#[test]
fn a_property_that_kills_lean_costs_no_other_its_answer() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let spec = lean_spec(&dir);
    let alone = spec.search(&["Demo.double_mono"]);
    let found = json!({
        "severity": "error",
        "data": FOUND,
        "pos": { "line": alone.lines[0].1, "column": 0 },
    });
    let fake = Fake {
        answers: vec![(
            alone.lean_code,
            LeanResult {
                output: found.to_string(),
                ..LeanResult::default()
            },
        )],
        ..ending(Some(UNAUDITED), Duration::from_secs(60))
    };
    let answers = search(&fake, &cache, &spec);
    let refuted: Vec<&str> = answers.refuted.iter().map(|one| one.id.as_str()).collect();
    assert_eq!(refuted, ["Demo.double_mono"]);
    assert_eq!(answers.unsearched.len(), spec.properties.len() - 1);
    assert_eq!(fake.seen.lock().len(), 4);
}

#[test]
fn a_search_that_dies_partway_keeps_its_answers_and_asks_only_for_the_rest() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let spec = lean_spec(&dir);
    let mut early = answering(&spec, &[("Demo.double_odd", FOUND)])
        .result
        .expect("the run ends");
    early.errors = [FOUND, UNAUDITED]
        .map(|data| LeanError {
            severity: "error".to_string(),
            data: data.to_string(),
            ..LeanError::default()
        })
        .to_vec();
    let ids: Vec<&str> = spec.properties.iter().map(String::as_str).collect();
    let rest = spec.bare().search(&["Demo.double_mono"]);
    let found = json!({
        "severity": "error",
        "data": FOUND,
        "pos": { "line": rest.lines[0].1, "column": 0 },
    });
    let fake = Fake {
        answers: vec![
            (spec.search(&ids).lean_code, early),
            (
                rest.lean_code,
                LeanResult {
                    output: found.to_string(),
                    ..LeanResult::default()
                },
            ),
        ],
        ..Fake::default()
    };
    let refuted: Vec<String> = search(&fake, &cache, &spec)
        .refuted
        .into_iter()
        .map(|refuted| refuted.id)
        .collect();
    assert_eq!(refuted, ids);
}

#[test]
fn a_statement_that_lean_wraps_is_said_whole_and_an_old_answer_is_asked_again() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let spec = lean_spec(&dir);
    for id in &spec.properties {
        cache.save(&spec.search_key(id), &json!({ "answer": "Unrefuted" }));
    }
    let fake = answering(
        &spec,
        &[
            (
                "Demo.double_odd",
                "Failed to create an instance for `∀ (a : Nat),\n  a = b`.\nWhat to do:",
            ),
            ("Demo.double_mono", "Unable to find a counter-example"),
        ],
    );
    let found = search(&fake, &cache, &spec);
    assert_eq!(
        found.unsearched,
        [Unsearched {
            id: "Demo.double_odd".to_string(),
            why: NoAnswer::Error(
                "Failed to create an instance for `∀ (a : Nat), a = b`.".to_string()
            ),
        }]
    );
}

#[test]
fn a_search_lean_answered_is_not_run_again() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let spec = lean_spec(&dir);
    let fake = answering(
        &spec,
        &[
            ("Demo.double_odd", FOUND),
            ("Demo.double_mono", "Unable to find a counter-example"),
        ],
    );
    let sessions = Sessions::default();
    sessions
        .open_spec(&fake, &cache, spec.clone())
        .expect("the spec compares nothing");
    let search_file = spec
        .search(&["Demo.double_odd", "Demo.double_mono"])
        .lean_code;
    let again = sessions
        .open_spec(&fake, &cache, spec)
        .expect("the spec compares nothing");
    let searches = fake
        .seen
        .lock()
        .iter()
        .filter(|code| **code == search_file)
        .count();
    assert_eq!(searches, 1);
    assert_eq!(again.lock().expect("a fresh session").refuted.len(), 1);
}

#[test]
fn a_lean_that_never_ran_refutes_nothing_and_is_asked_again() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = Fake::default();
    let sessions = Sessions::default();
    let spec = lean_spec(&dir);
    let ids: Vec<&str> = spec.properties.iter().map(String::as_str).collect();
    let search_file = spec.search(&ids).lean_code;
    let session = sessions
        .open_spec(&fake, &cache, lean_spec(&dir))
        .expect("the spec compares nothing");
    assert_eq!(session.lock().expect("a fresh session").refuted, []);
    sessions
        .open_spec(&fake, &cache, lean_spec(&dir))
        .expect("the spec compares nothing");
    let searches = fake
        .seen
        .lock()
        .iter()
        .filter(|code| **code == search_file)
        .count();
    assert_eq!(searches, 2);
}
