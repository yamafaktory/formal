//! The comparison of the code's answers with those of the spec.

use std::fs;

use formal_core::lean_spec::Advice;
use formal_service::session::{
    CompareError,
    SecondModel,
    accepted_key,
};
use serde_json::{
    Value,
    json,
};

use super::*;

const SPEC: &str = "namespace Demo\n\n/-- code: src/double.rs double -/\ndef double (n : Nat) : Nat := n + n\n\ndef double.inputs : List Nat := [0, 1, 2]\n\ndef double_even : Prop := ∀ n, double n % 2 = 0\n\nend Demo\n";

fn lean_spec(dir: &TempDir) -> LeanSpec {
    let path = dir.path().join("Demo.lean");
    fs::write(&path, SPEC).expect("the spec is written");
    LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads")
}

fn printing(data: &str) -> Fake {
    Fake {
        result: Some(LeanResult {
            success: true,
            output: json!({ "severity": "information", "data": data }).to_string(),
            errors: Vec::new(),
            ..LeanResult::default()
        }),
        ..Fake::default()
    }
}

fn evaluating() -> Fake {
    printing("formal-compare Demo.double [[0,0],[1,2],[2,4]]\n")
}

fn answers(code: &[Value]) -> Vec<(String, Vec<Value>)> {
    vec![("Demo.double".to_string(), code.to_vec())]
}

#[test]
fn a_session_on_a_spec_that_compares_holds_the_inputs_lean_printed() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = evaluating();
    let session = Sessions::default()
        .open_spec(&fake, &cache(&dir), lean_spec(&dir))
        .expect("Lean evaluates the spec");
    let session = session.lock().expect("a fresh session");
    assert_eq!(session.evaluated.len(), 1);
    assert_eq!(session.evaluated[0].inputs, [json!(0), json!(1), json!(2)]);
    let seen = fake.seen.lock();
    assert!(
        seen.iter()
            .any(|code| code.contains("#eval IO.println (\"formal-compare Demo.double \"")),
        "{seen:?}"
    );
}

fn weighing(dir: &TempDir, weak: Option<(&str, &str)>) -> Session {
    let spec = lean_spec(dir);
    let mutation = spec.mutation(&spec.mutable());
    let printed = [
        "formal-mutant Demo.double\u{1f}0\u{1f}`-` for `+`\u{1f}false",
        "formal-mutant Demo.double\u{1f}1\u{1f}`n` for `n + n`\u{1f}true",
        "formal-lint Demo.double\u{1f}Nat subtraction stops at 0",
    ]
    .map(|data| json!({ "severity": "information", "data": data }).to_string())
    .join("\n");
    let search = spec.weak_search(&[("Demo.double", 0)], &["Demo.double_even"]);
    let line = search.lines[0].1;
    let fake = Fake {
        answers: vec![
            (
                mutation,
                LeanResult {
                    success: true,
                    output: printed,
                    ..LeanResult::default()
                },
            ),
            (
                search.lean_code,
                LeanResult {
                    success: true,
                    output: weak.map_or_else(String::new, |(severity, data)| {
                        json!({
                            "severity": severity,
                            "data": data,
                            "pos": { "line": line, "column": 0 },
                        })
                        .to_string()
                    }),
                    ..LeanResult::default()
                },
            ),
        ],
        ..evaluating()
    };
    let session = Sessions::default()
        .open_weighed(&fake, &cache(dir), spec)
        .expect("Lean evaluates the spec");
    session.lock().expect("a fresh session").clone()
}

fn advice(subject: &str, said: &str) -> Advice {
    Advice {
        subject: subject.to_string(),
        said: said.to_string(),
    }
}

#[test]
fn a_mutant_with_the_specs_answers_says_the_inputs_are_too_few() {
    let dir = TempDir::new().expect("a temporary directory");
    let session = weighing(&dir, None);
    assert_eq!(
        session.too_few,
        [advice(
            "Demo.double",
            "inputs too few: `n` for `n + n` gives the same answers"
        )]
    );
    assert_eq!(
        session.lints,
        [advice("Demo.double", "Nat subtraction stops at 0")]
    );
}

#[test]
fn a_property_the_search_passes_with_a_mutant_is_too_weak() {
    let dir = TempDir::new().expect("a temporary directory");
    let session = weighing(
        &dir,
        Some(("information", "Unable to find a counter-example")),
    );
    assert_eq!(
        session.too_weak,
        [advice(
            "Demo.double_even",
            "too weak: no counterexample when Demo.double uses `-` for `+`"
        )]
    );
}

#[test]
fn a_property_whose_search_with_a_mutant_errs_is_not_too_weak() {
    let dir = TempDir::new().expect("a temporary directory");
    for data in [
        "Unknown constant `Demo.double_even.formal_weak_0`",
        "Failed to create a testable instance",
    ] {
        let session = weighing(&dir, Some(("error", data)));
        assert_eq!(session.too_weak, [], "{data}");
    }
}

#[test]
fn the_spec_is_evaluated_once_per_text() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = evaluating();
    let sessions = Sessions::default();
    sessions
        .open_spec(&fake, &cache, lean_spec(&dir))
        .expect("Lean evaluates the spec");
    let again = sessions
        .open_spec(&fake, &cache, lean_spec(&dir))
        .expect("the cache answers");
    let evaluations = fake
        .seen
        .lock()
        .iter()
        .filter(|code| code.contains("formal-compare"))
        .count();
    assert_eq!(evaluations, 1);
    assert_eq!(
        again.lock().expect("a fresh session").evaluated[0].answers,
        [json!(0), json!(2), json!(4)]
    );
}

#[test]
fn a_spec_lean_rejects_says_so_though_its_evaluation_fails_too() {
    let dir = TempDir::new().expect("a temporary directory");
    let refused = Sessions::default().open_spec(&Fake::rejecting(), &cache(&dir), lean_spec(&dir));
    assert!(
        matches!(refused, Err(CompareError::Rejected(_))),
        "{:?}",
        refused.map(|_| ())
    );
}

#[test]
fn a_spec_lean_cannot_evaluate_opens_no_session() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let spec = lean_spec(&dir);
    cache.save(
        &accepted_key(&spec.key_source()),
        &json!({ "accepted": true }),
    );
    let refused = Sessions::default().open_spec(&Fake::rejecting(), &cache, spec);
    assert!(
        matches!(refused, Err(CompareError::Evaluation(ref why)) if why == "unsolved goals"),
        "{:?}",
        refused.map(|_| ())
    );
    let silent = Sessions::default().open_spec(&printing("nothing"), &cache, lean_spec(&dir));
    assert!(matches!(silent, Err(CompareError::Evaluation(_))));
}

const TWO: &str = "namespace Demo\n\n/-- code: src/double.rs double -/\ndef double (n : Nat) : Nat := n + n\n\ndef double.inputs : List Nat := [0, 1]\n\ndef double.valid (n : Nat) : Bool := n < 4294967296\n\n/-- code: src/double.rs same -/\ndef same (n : Nat) : Nat := n\n\ndef same.inputs : List Nat := [0]\n\ndef same.valid (n : Nat) : Bool := n < 4294967296\n\ndef double_even : Prop := ∀ n, double n % 2 = 0\n\nend Demo\n";

fn failing_at_the_bounds(
    dir: &TempDir,
    cache: &ProofCache,
    failure: &LeanResult,
) -> (LeanSpec, Fake) {
    let path = dir.path().join("Demo.lean");
    fs::write(&path, TWO).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("it loads");
    cache.save(
        &accepted_key(&spec.key_source()),
        &json!({ "accepted": true }),
    );
    let fake = Fake {
        answers: vec![
            (
                spec.evaluation(&["Demo.double", "Demo.same"]),
                failure.clone(),
            ),
            (spec.evaluation(&["Demo.double"]), failure.clone()),
        ],
        result: Some(LeanResult {
            success: true,
            output: ["Demo.double [[0,0],[1,2]]", "Demo.same [[0,0]]"]
                .map(|line| {
                    json!({ "severity": "information", "data": format!("formal-compare {line}\n") })
                        .to_string()
                })
                .join("\n"),
            ..LeanResult::default()
        }),
        ..Fake::default()
    };
    (spec, fake)
}

fn remembered_without_bounds(dir: &TempDir) -> Vec<Value> {
    fs::read_dir(dir.path().join("cache"))
        .expect("the cache is a directory")
        .filter_map(|entry| fs::read_to_string(entry.ok()?.path()).ok())
        .filter_map(|text| serde_json::from_str::<Value>(&text).ok())
        .filter(|entry| entry["found"] == json!(["Demo.double"]))
        .collect()
}

#[test]
fn only_the_function_that_fails_at_its_bounds_is_drawn_without_them_and_says_so() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let failure = Fake::rejecting().result.expect("a result");
    let (spec, fake) = failing_at_the_bounds(&dir, &cache, &failure);
    for _ in 0..2 {
        let session = Sessions::default()
            .open_spec(&fake, &cache, spec.clone())
            .expect("Lean evaluates the spec without the bounds");
        let session = session.lock().expect("a fresh session");
        assert_eq!(session.evaluated[0].inputs, [json!(0), json!(1)]);
        let spec = session.lean_spec.as_ref().expect("a spec");
        assert_eq!(spec.bounded(), ["Demo.same"]);
        let said: Vec<Advice> = spec
            .code_advice(&[])
            .into_iter()
            .filter(|advice| advice.said.contains("bounds"))
            .collect();
        assert_eq!(
            said,
            [advice(
                "Demo.double",
                "no input drawn at the bounds of double.valid: Lean could not evaluate it there"
            )]
        );
    }
    let evaluations = fake
        .seen
        .lock()
        .iter()
        .filter(|code| code.contains("formal-compare"))
        .count();
    assert_eq!(
        evaluations, 4,
        "both, each alone, both again, then the cache"
    );
    let remembered = remembered_without_bounds(&dir);
    assert_eq!(remembered.len(), 1);
    assert_eq!(remembered[0]["until"], Value::Null);
}

#[test]
fn bounds_that_ran_out_of_time_are_tried_again_later() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let (spec, fake) = failing_at_the_bounds(&dir, &cache, &LeanResult::default());
    Sessions::default()
        .open_spec(&fake, &cache, spec)
        .expect("Lean evaluates the spec without the bounds");
    let remembered = remembered_without_bounds(&dir);
    assert_eq!(remembered.len(), 1);
    assert!(remembered[0]["until"].is_u64(), "{remembered:?}");
}

fn failing(data: &str) -> LeanResult {
    LeanResult {
        errors: vec![LeanError {
            severity: "error".to_string(),
            data: data.to_string(),
            ..LeanError::default()
        }],
        ..LeanResult::default()
    }
}

#[test]
fn a_lean_that_dies_at_the_bounds_is_remembered_for_an_hour_only() {
    for data in ["timeout", UNAUDITED] {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let (spec, fake) = failing_at_the_bounds(&dir, &cache, &failing(data));
        Sessions::default()
            .open_spec(&fake, &cache, spec)
            .expect("Lean evaluates the spec without the bounds");
        let remembered = remembered_without_bounds(&dir);
        assert_eq!(remembered.len(), 1);
        assert!(remembered[0]["until"].is_u64(), "{data}: {remembered:?}");
    }
}

#[test]
fn answers_whose_separation_ran_out_of_time_are_kept_for_an_hour_only() {
    for (separated, forever) in [
        (failing("timeout"), false),
        (failing(UNAUDITED), false),
        (failing("unknown constant"), true),
        (evaluating().result.expect("a result"), true),
    ] {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let spec = lean_spec(&dir);
        let fake = Fake {
            answers: vec![(spec.separation(&["Demo.double"]), separated)],
            ..evaluating()
        };
        let key = spec.answers_key("Demo.double");
        Sessions::default()
            .open_spec(&fake, &cache, spec)
            .expect("Lean evaluates the spec");
        let entry: Value = cache.load(&key).expect("the answers are cached");
        assert_eq!(entry["until"].is_null(), forever, "{entry}");
    }
}

#[test]
fn a_spec_lean_cannot_evaluate_costs_no_other_run() {
    for lanes in [1, 4] {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let spec = lean_spec(&dir);
        cache.save(
            &accepted_key(&spec.key_source()),
            &json!({ "accepted": true }),
        );
        let fake = Fake {
            lanes,
            ..Fake::rejecting()
        };
        let refused = Sessions::default().open_weighed(&fake, &cache, spec);
        assert!(matches!(refused, Err(CompareError::Evaluation(_))));
        assert_eq!(*fake.calls.lock(), 1, "{lanes} lanes: the evaluation");
    }
}

#[test]
fn the_runs_that_open_a_spec_share_the_lanes_and_leave_the_same_cache() {
    let kept = |lanes: usize| {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let failure = Fake::rejecting().result.expect("a result");
        let (spec, fake) = failing_at_the_bounds(&dir, &cache, &failure);
        let fake = Fake {
            lanes,
            pause: Some(Duration::from_millis(50)),
            ..fake
        };
        Sessions::default()
            .open_weighed(&fake, &cache, spec)
            .expect("Lean evaluates the spec without the bounds");
        assert_eq!(fake.entered.lock().iter().max(), Some(&lanes));
        assert_eq!(mutations(&fake), 1);
        let mut entries: Vec<_> = fs::read_dir(dir.path().join("cache"))
            .expect("the cache is a directory")
            .filter_map(|entry| {
                let entry = entry.ok()?;
                Some((entry.file_name(), fs::read_to_string(entry.path()).ok()?))
            })
            .collect();
        entries.sort();
        (entries, *fake.calls.lock())
    };
    let alone = kept(1);
    assert_eq!(kept(2), alone);
    assert_eq!(kept(3), alone);
}

fn mutations(fake: &Fake) -> usize {
    fake.seen
        .lock()
        .iter()
        .filter(|code| code.contains("#formal_mutate "))
        .count()
}

#[test]
fn only_a_weighed_session_asks_for_the_mutation() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = evaluating();
    let cache = cache(&dir);
    let sessions = Sessions::default();
    sessions
        .open_spec(&fake, &cache, lean_spec(&dir))
        .expect("Lean evaluates the spec");
    assert_eq!(mutations(&fake), 0);
    sessions
        .open_weighed(&fake, &cache, lean_spec(&dir))
        .expect("Lean evaluates the spec");
    assert_eq!(mutations(&fake), 1);
}

#[test]
fn a_spec_that_needs_a_missing_mathlib_costs_no_run() {
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("Demo.lean");
    fs::write(&path, format!("import Mathlib\n\n{SPEC}")).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("it loads");
    let fake = Fake {
        without_mathlib: true,
        lanes: 4,
        ..evaluating()
    };
    let refused = Sessions::default().open_weighed(&fake, &cache(&dir), spec);
    assert!(matches!(refused, Err(CompareError::NoMathlib(_))));
    assert_eq!(*fake.calls.lock(), 0);
}

#[test]
fn a_function_with_no_input_to_compare_never_matches() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    fs::create_dir_all(dir.path().join("src")).expect("created");
    fs::write(
        dir.path().join("src/double.rs"),
        "fn double(n: u64) -> u64 { 7 }\n",
    )
    .expect("written");
    for _ in 0..2 {
        let session = Sessions::default()
            .open_spec(
                &printing("formal-compare Demo.double []\n"),
                &cache,
                lean_spec(&dir),
            )
            .expect("Lean evaluates the spec");
        let session = session.lock().expect("a fresh session");
        let comparison = session
            .compare(&cache, &answers(&[]))
            .expect("the function is compared");
        assert_eq!(comparison.matched, Vec::<String>::new());
        assert_eq!(comparison.uncompared, ["Demo.double"]);
        let spec = session.lean_spec.as_ref().expect("a spec");
        let key = spec
            .match_key("Demo.double", &[])
            .expect("formal read the code");
        cache.save(&key, &json!({ "matched": true }));
        assert_eq!(session.kept(&cache), Vec::<&str>::new());
    }
}

#[test]
fn code_that_answers_what_the_spec_answers_matches_and_other_code_differs() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let session = Sessions::default()
        .open_spec(&evaluating(), &cache, lean_spec(&dir))
        .expect("Lean evaluates the spec");
    let session = session.lock().expect("a fresh session");

    let same = session
        .compare(&cache, &answers(&[json!(0), json!(2), json!(4)]))
        .expect("the function is compared");
    assert_eq!(same.matched, ["Demo.double"]);
    assert_eq!(same.differed, []);

    let other = session
        .compare(&cache, &answers(&[json!(0), json!(1), json!(4)]))
        .expect("the function is compared");
    assert_eq!(other.matched, Vec::<String>::new());
    let [difference] = other.differed.as_slice() else {
        panic!("one difference, got {:?}", other.differed);
    };
    assert_eq!(
        (&difference.input, &difference.spec, &difference.code),
        (&json!(1), &json!(2), &json!(1))
    );
}

fn paired(dir: &TempDir) -> (formal_core::lean_spec::Second, ProofCache) {
    let code = dir.path().join("src/double.rs");
    fs::create_dir_all(code.parent().expect("a directory")).expect("created");
    fs::write(&code, "fn double(n: u64) -> u64 {\n    2 * n\n}\n").expect("written");
    let other = dir.path().join("Twice.lean");
    fs::write(
        &other,
        SPEC.replace("Demo", "Twice")
            .replace("n + n", "2 * n + n / 7"),
    )
    .expect("written");
    let second = lean_spec(dir)
        .second(&LeanSpec::load(other.to_str().expect("text")).expect("it loads"))
        .expect("the models pair");
    (second, cache(dir))
}

fn opened(cache: &ProofCache, dir: &TempDir) -> Session {
    let session = Sessions::default()
        .open_spec(&evaluating(), cache, lean_spec(dir))
        .expect("Lean evaluates the spec");
    session.lock().expect("a fresh session").clone()
}

const APART: &str = "formal-apart Demo.double {\"apart\":[[7,14,15]],\"tried\":1029}\n";

#[test]
fn each_input_where_a_second_model_answers_apart_joins_the_inputs_the_code_answers() {
    let dir = TempDir::new().expect("a temporary directory");
    let (second, cache) = paired(&dir);
    let mut session = opened(&cache, &dir);
    session
        .compare(&cache, &answers(&[json!(0), json!(2), json!(4)]))
        .expect("the function is compared");
    assert_eq!(session.kept(&cache), ["Demo.double"]);
    session.pair(&printing(APART), &cache, &second, &[]);
    assert_eq!(
        session.evaluated[0].inputs,
        [json!(0), json!(1), json!(2), json!(7)]
    );
    assert_eq!(
        session.evaluated[0].answers,
        [json!(0), json!(2), json!(4), json!(14)]
    );
    assert_eq!(session.kept(&cache), Vec::<&str>::new());
    session
        .compare(&cache, &answers(&[json!(0), json!(2), json!(4), json!(14)]))
        .expect("the function is compared");
    let mut again = opened(&cache, &dir);
    again.pair(&Fake::default(), &cache, &second, &[]);
    assert_eq!(again.kept(&cache), ["Demo.double"]);
    assert!(
        matches!(&again.paired[0].1, SecondModel::Searched(apart) if apart.tried == 1029),
        "{:?}",
        again.paired
    );
}

#[test]
fn a_search_that_gives_no_answer_is_kept_so_the_inputs_stay_the_same() {
    let dir = TempDir::new().expect("a temporary directory");
    let (second, cache) = paired(&dir);
    let mut session = opened(&cache, &dir);
    session.pair(&printing(""), &cache, &second, &[]);
    assert_eq!(session.paired[0].1, SecondModel::Unanswered);
    let mut again = opened(&cache, &dir);
    again.pair(&printing(APART), &cache, &second, &[]);
    assert_eq!(again.paired[0].1, SecondModel::Unanswered);
    assert_eq!(again.evaluated[0].inputs, [json!(0), json!(1), json!(2)]);
}

fn entries(dir: &TempDir) -> Vec<std::path::PathBuf> {
    fs::read_dir(dir.path().join("cache"))
        .expect("the cache is a directory")
        .filter_map(|entry| Some(entry.ok()?.path()))
        .collect()
}

#[test]
fn a_search_that_lean_did_not_finish_is_tried_again_after_an_hour() {
    for data in ["timeout", UNAUDITED] {
        let dir = TempDir::new().expect("a temporary directory");
        let (second, cache) = paired(&dir);
        let mut session = opened(&cache, &dir);
        let before = entries(&dir);
        let fake = Fake {
            result: Some(failing(data)),
            ..Fake::rejecting()
        };
        session.pair(&fake, &cache, &second, &[]);
        assert_eq!(session.paired[0].1, SecondModel::Unanswered);
        let added: Vec<_> = entries(&dir)
            .into_iter()
            .filter(|path| !before.contains(path))
            .collect();
        assert_eq!(added.len(), 1, "{added:?}");
        let text = fs::read_to_string(&added[0]).expect("the entry reads");
        let mut entry: Value = serde_json::from_str(&text).expect("the entry is JSON");
        assert!(entry["until"].is_u64(), "{data}: {text}");

        let mut soon = opened(&cache, &dir);
        soon.pair(&printing(APART), &cache, &second, &[]);
        assert_eq!(soon.paired[0].1, SecondModel::Unanswered);

        entry["until"] = json!(1);
        fs::write(&added[0], entry.to_string()).expect("written");
        let mut later = opened(&cache, &dir);
        later.pair(&printing(APART), &cache, &second, &[]);
        assert!(matches!(later.paired[0].1, SecondModel::Searched(_)));
    }
}

#[test]
fn a_second_model_that_fails_at_the_bounds_is_searched_without_them() {
    let dir = TempDir::new().expect("a temporary directory");
    let (_, cache) = paired(&dir);
    let bounded = SPEC.replace(
        "def double_even",
        "def double.valid (n : Nat) : Bool := n < 4294967296\n\ndef double_even",
    );
    fs::write(dir.path().join("Demo.lean"), bounded).expect("written");
    let load = |name: &str| {
        LeanSpec::load(dir.path().join(name).to_str().expect("text")).expect("it loads")
    };
    let spec = load("Demo.lean");
    let second = spec.second(&load("Twice.lean")).expect("the models pair");
    let session = Sessions::default()
        .open_spec(&evaluating(), &cache, spec.clone())
        .expect("Lean evaluates the spec");
    let mut session = session.lock().expect("a fresh session").clone();
    let pairs: Vec<_> = second.pairs.iter().collect();
    let fake = Fake {
        answers: vec![(spec.apart(&second, &pairs), LeanResult::default())],
        ..printing(APART)
    };
    session.pair(&fake, &cache, &second, &[]);
    assert!(
        matches!(&session.paired[0].1, SecondModel::Searched(apart) if apart.tried == 1029),
        "{:?}",
        session.paired
    );
}

#[test]
fn a_pair_lean_proves_equal_is_not_searched() {
    let dir = TempDir::new().expect("a temporary directory");
    let (second, cache) = paired(&dir);
    let mut session = opened(&cache, &dir);
    let fake = printing(APART);
    session.pair(&fake, &cache, &second, &second.spec.properties);
    assert_eq!(session.paired[0].1, SecondModel::Proved);
    assert_eq!(session.evaluated[0].inputs, [json!(0), json!(1), json!(2)]);
    assert!(
        fake.seen
            .lock()
            .iter()
            .all(|code| !code.contains("formal-apart")),
        "{:?}",
        fake.seen.lock()
    );
}

#[test]
fn a_match_holds_while_the_spec_and_the_file_of_the_code_read_the_same() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let code = dir.path().join("src/double.rs");
    fs::create_dir_all(code.parent().expect("a directory")).expect("created");
    let write = |text: &str| fs::write(&code, text).expect("written");
    let open = || {
        Sessions::default()
            .open_spec(&evaluating(), &cache, lean_spec(&dir))
            .expect("Lean evaluates the spec")
    };
    let same = answers(&[json!(0), json!(2), json!(4)]);
    let other = answers(&[json!(0), json!(1), json!(4)]);
    let kept = || {
        let session = open();
        let session = session.lock().expect("a fresh session");
        session
            .compare(&cache, &[])
            .expect("nothing to compare")
            .kept
    };
    write("const ONE: u64 = 1;\n\nfn double(n: u64) -> u64 {\n    n + n * ONE\n}\n");
    assert_eq!(kept(), Vec::<String>::new());
    {
        let session = open();
        let session = session.lock().expect("a fresh session");
        write("const ONE: u64 = 1;\n\nfn double(n: u64) -> u64 {\n    2 * n * ONE\n}\n");
        session
            .compare(&cache, &same)
            .expect("the function is compared");
    }
    assert_eq!(kept(), Vec::<String>::new());
    let session = open();
    let session = session.lock().expect("a fresh session");
    session
        .compare(&cache, &same)
        .expect("the function is compared");
    assert_eq!(session.kept(&cache), ["Demo.double"]);
    assert_eq!(kept(), ["Demo.double"]);
    write("const ONE: u64 = 2;\n\nfn double(n: u64) -> u64 {\n    2 * n * ONE\n}\n");
    assert_eq!(session.kept(&cache), Vec::<&str>::new());
    assert_eq!(kept(), Vec::<String>::new());
    write("const ONE: u64 = 1;\n\nfn double(n: u64) -> u64 {\n    2 * n * ONE\n}\n");
    assert_eq!(kept(), ["Demo.double"]);
    session
        .compare(&cache, &other)
        .expect("the function is compared");
    assert_eq!(kept(), Vec::<String>::new());
}

#[test]
fn an_unknown_function_or_a_wrong_count_of_answers_is_refused() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let session = Sessions::default()
        .open_spec(&evaluating(), &cache, lean_spec(&dir))
        .expect("Lean evaluates the spec");
    let session = session.lock().expect("a fresh session");

    let unknown = session.compare(
        &cache,
        &[
            ("Demo.triple".to_string(), Vec::new()),
            ("Demo.double".to_string(), vec![json!(0)]),
        ],
    );
    assert!(
        matches!(unknown, Err(CompareError::Unknown(ref names)) if names == &["Demo.triple"]),
        "{unknown:?}"
    );
    let short = session.compare(&cache, &answers(&[json!(0)]));
    assert!(
        matches!(
            short,
            Err(CompareError::Count {
                answers: 1,
                inputs: 3,
                ..
            })
        ),
        "{short:?}"
    );
}
