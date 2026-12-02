//! The runner against a real Lean, not a fixture.
//!
//! Nothing else in the port can answer whether formal still checks proofs. These
//! pay a Mathlib import each, so there are few of them and each asks several
//! questions.
//!
//! They do nothing where Lean or the Lake project is not there — a machine that
//! cannot run Lean has no verdict to give.

use std::{
    fs,
    path::Path,
    time::Duration,
};

use formal_core::hints::Table;
use formal_lean::{
    env::Env,
    run::Runner,
    sandbox::{
        Mode,
        Sandbox,
    },
    toolchain::Toolchain,
    verifier::BatchEntry,
};

fn runner() -> Option<Runner> {
    let runner = Runner::from_env();
    let project = &runner.paths().lean_project_dir;
    (project.join("lakefile.toml").is_file() && project.join(".lake").is_dir()).then_some(runner)
}

#[test]
fn lean_accepts_a_true_theorem_and_rejects_a_false_one() {
    let Some(runner) = runner() else {
        return;
    };

    let accepted = runner.verify("import Mathlib\n\ntheorem t : True := trivial\n", None);
    assert!(accepted.success, "{}", accepted.output);
    assert!(accepted.errors.is_empty(), "{:?}", accepted.errors);

    let rejected = runner.verify(
        "import Mathlib\n\ntheorem t : (1 : Nat) = 2 := by rfl\n",
        None,
    );
    assert!(!rejected.success);
    let first = rejected.first_error().expect("Lean said what was wrong");
    assert_ne!(first.data, "");
    assert_eq!(first.position().0, Some(3), "{first:?}");
}

#[test]
fn a_proof_with_a_hole_in_it_does_not_pass() {
    let Some(runner) = runner() else {
        return;
    };
    let result = runner.verify(
        "import Mathlib\n\ntheorem t : (1 : Nat) = 1 := by sorry\n",
        None,
    );
    assert!(!result.success, "{}", result.output);
    assert!(
        result
            .errors
            .iter()
            .any(|error| error.data.contains("sorry")),
        "{:?}",
        result.errors
    );
}

#[test]
fn a_batch_attributes_each_failure_to_the_proof_that_caused_it() {
    let Some(runner) = runner() else {
        return;
    };
    let mut entries = vec![
        BatchEntry::new("good", "import Mathlib\n\ntheorem good : True := trivial\n"),
        BatchEntry::new(
            "bad",
            "import Mathlib\n\ntheorem bad : (1 : Nat) = 2 := by rfl\n",
        ),
    ];
    let results = runner
        .verify_batch(&mut entries, None)
        .expect("the batch ran");
    let verdicts: Vec<(String, bool)> = results
        .iter()
        .map(|(key, result)| (key.clone(), result.success))
        .collect();
    assert_eq!(
        verdicts,
        [("good".to_string(), true), ("bad".to_string(), false)]
    );

    let failed = &results[1].1;
    let line = failed.first_error().expect("a diagnostic").position().0;
    assert_eq!(
        line,
        Some(3),
        "the position points into the submitted proof, not the batch"
    );
}

#[test]
fn a_run_that_will_not_finish_is_killed_rather_than_waited_on() {
    let Some(runner) = runner() else {
        return;
    };
    let result = runner.verify(
        "import Mathlib\n\ntheorem t : True := by\n  sleep 60000\n  trivial\n",
        Some(Duration::from_secs(2)),
    );
    assert!(!result.success);
    assert!(
        result.output.contains("timed out after 2s"),
        "{}",
        result.output
    );
    assert_eq!(
        result.first_error().map(|e| e.data.as_str()),
        Some("timeout")
    );
}

fn copy(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("writable");
    for entry in fs::read_dir(from).expect("readable") {
        let entry = entry.expect("an entry");
        let target = to.join(entry.file_name());
        if entry.path().is_dir() {
            copy(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).expect("writable");
        }
    }
}

#[test]
fn a_project_without_mathlib_checks_core_lean_and_searches() {
    let Some(full) = runner() else {
        return;
    };
    let home = tempfile::tempdir().expect("a temporary directory");
    let here = std::env::vars().filter(|(key, _)| key != "LEAN_PROJECT_DIR");
    let moved = ("FORMAL_HOME".to_string(), home.path().display().to_string());
    let bare = Runner::resolve(&Env::from_pairs(here.chain([moved])));
    let project = &bare.paths().lean_project_dir;
    copy(
        &full.paths().package_lib("plausible"),
        &bare.paths().package_lib("plausible"),
    );
    fs::copy(
        full.paths().lean_project_dir.join("lean-toolchain"),
        project.join("lean-toolchain"),
    )
    .expect("writable");

    let accepted = bare.verify("theorem t (a b : Nat) : a + b = b + a := by omega\n", None);
    assert!(accepted.success, "{}", accepted.output);

    let refuted = bare.verify(
        "import Plausible\n\nexample (n : Nat) : n < 5 := by plausible\n",
        None,
    );
    assert!(
        refuted.output.contains("Found a counter-example"),
        "{}",
        refuted.output
    );

    let missing = bare.verify("import Mathlib\n\ntheorem t : True := trivial\n", None);
    assert!(!missing.success);
    let hint = missing.hint_for_error(Table::shipped().expect("the table parses"));
    assert!(hint.contains("formal setup --mathlib"), "{hint}");
}

#[test]
fn a_native_program_runs_where_lean_runs_without_bubblewrap() {
    let Some(confined) = runner() else {
        return;
    };
    let without = |mode| {
        let paths = confined.paths().clone();
        let toolchain = Toolchain::resolve(&Env::process());
        let sandbox = Sandbox::new(mode, None, &paths, &toolchain);
        Runner::new(paths, toolchain, sandbox, Duration::from_mins(1))
    };
    let program = "def main : IO Unit := do\n  \
                   let some path ← IO.getEnv \"FORMAL_INPUT\" | return\n  \
                   IO.print (← IO.FS.readFile path)\n";
    let run = |mode| {
        let printed = without(mode).compute(program, "told", Duration::from_mins(1));
        printed.map(|ran| ran.stdout)
    };
    assert_eq!(run(Mode::Auto).as_deref(), Some("told"));
    assert_eq!(run(Mode::Required), None);
}
