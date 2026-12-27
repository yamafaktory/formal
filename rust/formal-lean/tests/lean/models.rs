//! Two models of the same code, and the inputs that tell them apart.

use formal_core::lean_spec::read_apart;

use super::*;

const OTHER: &str = "namespace Other\n\n/-- code: small.py small -/\ndef small (n : Nat) : Bool := BODY\n\ndef small.inputs : List Nat := [3]\n\ndef small_true : Prop := small 0 = true\n\nend Other\n";

fn two_models(dir: &std::path::Path, body: &str) -> (LeanSpec, formal_core::lean_spec::Second) {
    pair_of_models(dir, THRESHOLD, body)
}

fn pair_of_models(
    dir: &std::path::Path,
    first: &str,
    body: &str,
) -> (LeanSpec, formal_core::lean_spec::Second) {
    fs::write(dir.join("small.py"), "def small(n):\n    return n < 60\n").expect("written");
    fs::write(dir.join("Threshold.lean"), first).expect("written");
    fs::write(dir.join("Other.lean"), OTHER.replace("BODY", body)).expect("written");
    let load = |name: &str| {
        LeanSpec::load(dir.join(name).to_str().expect("the path is text")).expect("the spec loads")
    };
    let first = load("Threshold.lean");
    let second = first.second(&load("Other.lean")).expect("the models pair");
    (first, second)
}

#[test]
fn two_models_that_answer_apart_print_the_inputs_where_they_do() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let (first, second) = two_models(dir.path(), "n ≤ 60");
    let joint = runner.verify(&second.spec.source, Some(Duration::from_mins(2)));
    assert!(joint.success, "{:?}", joint.errors);
    let result = runner.verify(
        &first.apart(&second, &second.pairs.iter().collect::<Vec<_>>()),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let apart = read_apart("Threshold.small", &printed).expect("Lean printed the search");
    assert_eq!(
        apart.apart,
        [(
            serde_json::json!(60),
            serde_json::json!(false),
            serde_json::json!(true)
        )]
    );
}

#[test]
fn two_models_that_agree_print_no_input_and_how_many_they_tried() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let (first, second) = two_models(dir.path(), "!(60 ≤ n)");
    let result = runner.verify(
        &first.apart(&second, &second.pairs.iter().collect::<Vec<_>>()),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let apart = read_apart("Threshold.small", &printed).expect("Lean printed the search");
    assert_eq!(apart.apart, []);
    let evaluation = runner.verify(
        &first.evaluation(&["Threshold.small"]),
        Some(Duration::from_mins(2)),
    );
    let printed = evaluation.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let compared: Vec<_> = first.compared.iter().collect();
    let drawn = read_evaluation(&compared, &printed).expect("Lean printed the answers")[0]
        .inputs
        .len();
    assert!(apart.tried as usize > drawn, "{} {drawn}", apart.tried);
}

#[test]
fn a_second_model_is_searched_when_the_first_defines_valid() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let bounded = THRESHOLD.replace(
        "def small_below",
        "def small.valid (n : Nat) : Bool := n < 1000\n\ndef small_below",
    );
    let (first, second) = pair_of_models(dir.path(), &bounded, "n ≤ 60");
    let result = runner.verify(
        &first.apart(&second, &second.pairs.iter().collect::<Vec<_>>()),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let apart = read_apart("Threshold.small", &printed).expect("Lean printed the search");
    assert_eq!(apart.apart.len(), 1, "{:?}", apart.apart);
}

#[test]
fn two_models_that_differ_in_the_sign_of_zero_do_not_answer_apart() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let model = |name: &str, body: &str| {
        let path = dir.path().join(format!("{name}.lean"));
        fs::write(
            &path,
            format!(
                "namespace {name}\n\n/-- code: neg.py neg -/\ndef neg (x : Float) : Float := {body}\n\ndef neg.inputs : List Float := [0.0, 1.5]\n\ndef neg_zero : Prop := (0 : Nat) = 0\n\nend {name}\n"
            ),
        )
        .expect("the spec is written");
        LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads")
    };
    let first = model("First", "-x");
    let second = first
        .second(&model("Other", "0.0 - x"))
        .expect("the models pair");
    let result = runner.verify(
        &first.apart(&second, &second.pairs.iter().collect::<Vec<_>>()),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let apart = read_apart("First.neg", &printed).expect("Lean printed the search");
    assert_eq!(apart.apart, []);
    assert!(apart.tried > 0);
}
