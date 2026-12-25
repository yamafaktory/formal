//! The runner against a real Lean, not a fixture.
//!
//! Nothing else in the port can answer whether formal still checks proofs. These
//! pay a Mathlib import each, so there are few of them and each asks several
//! questions.
//!
//! They do nothing where Lean or the Lake project is not there — a machine that
//! cannot run Lean has no verdict to give.

mod drawn;
mod drawn_types;
mod inputs;
mod learner;
mod models;
mod replay;
mod running;
mod search;
mod tactics;
mod temporal;
mod traces;
mod walk;

use std::{
    fs,
    path::Path,
    time::Duration,
};

use formal_core::lean_spec::{
    Evaluated,
    LeanSpec,
    read_evaluation,
};
use formal_lean::run::Runner;

fn runner() -> Option<Runner> {
    let runner = Runner::from_env();
    let project = &runner.paths().lean_project_dir;
    (project.join("lakefile.toml").is_file() && project.join(".lake").is_dir()).then_some(runner)
}

const THRESHOLD: &str = "namespace Threshold\n\n/-- code: small.py small -/\ndef small (n : Nat) : Bool := n < 60\n\ndef small.inputs : List Nat := [3]\n\ndef small_below : Prop := ∀ n, small n = true → n < 60\n\nend Threshold\n";

fn inputs_of(runner: &Runner, spec: &str, code: &str) -> Vec<Vec<serde_json::Value>> {
    evaluated_of(runner, spec, code)
        .into_iter()
        .map(|evaluated| evaluated.inputs)
        .collect()
}

fn evaluated_of(runner: &Runner, spec: &str, code: &str) -> Vec<Evaluated> {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Drawn.lean");
    fs::write(&path, spec).expect("the spec is written");
    fs::write(dir.path().join("m.rs"), code).expect("the code is written");
    evaluated_at(runner, &path)
}

fn evaluated_at(runner: &Runner, path: &Path) -> Vec<Evaluated> {
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let functions: Vec<&str> = spec
        .compared
        .iter()
        .map(|compared| compared.function.as_str())
        .collect();
    let result = runner.verify(&spec.evaluation(&functions), Some(Duration::from_mins(1)));
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let compared: Vec<_> = spec.compared.iter().collect();
    read_evaluation(&compared, &printed).expect("Lean printed the answers")
}

fn sixteen_constants() -> (Vec<i64>, String) {
    let constants: Vec<i64> = (1..=16).map(|k| 100 * k).collect();
    let shown: Vec<String> = constants.iter().map(i64::to_string).collect();
    (constants, shown.join(" + "))
}
