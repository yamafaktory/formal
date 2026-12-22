//! What formal does with the command that answers for the code.

use std::{
    fs,
    path::Path,
    process::Command,
};

use formal_lean::{
    env::Env,
    paths::Paths,
    sandbox::Confiner,
};

const SPEC: &str = include_str!("../../../tests/fixtures/check/ring_omega/Ring.lean");
const CODE: &str = include_str!("../../../tests/fixtures/check/ring_omega/ring.py");
const ANSWERS: &str = include_str!("../../../tests/fixtures/check/ring_omega/answers.json");

fn can_run() -> bool {
    let project = Paths::from_env().lean_project_dir;
    project.join("lakefile.toml").is_file()
        && project.join(".lake").is_dir()
        && Confiner::find(&Env::process()).is_some()
}

fn check(dir: &Path, more: &[&str]) -> (String, String, Option<i32>) {
    let output = Command::new(env!("CARGO_BIN_EXE_formal"))
        .current_dir(dir)
        .args(["check", "Ring.lean"])
        .args(more)
        .env("PROOF_CACHE_DIR", dir.join("cache"))
        .env("FORMAL_RESULTS_DIR", dir.join("results"))
        .env_remove("FORMAL_SANDBOX")
        .output()
        .expect("formal runs");
    (
        String::from_utf8(output.stdout).expect("the output is text"),
        String::from_utf8(output.stderr).expect("the errors are text"),
        output.status.code(),
    )
}

#[test]
fn a_command_answers_for_the_code_inside_the_sandbox_unless_told_otherwise() {
    if !can_run() {
        return;
    }
    let dir = tempfile::tempdir().expect("a temporary directory");
    let dir = dir.path();
    fs::write(dir.join("Ring.lean"), SPEC).expect("writable");
    fs::write(dir.join("ring.py"), CODE).expect("writable");
    fs::write(dir.join("answers.json"), ANSWERS).expect("writable");
    let matches = "✓ Ring.wrap  matches ring.py wrap";

    let (said, errors, _) = check(dir, &["--run", "grep -q Ring.wrap && cat answers.json"]);
    assert!(said.contains(matches), "{said}{errors}");
    assert!(!said.contains("ran outside the sandbox"), "{said}");

    let outside = tempfile::tempdir().expect("a temporary directory");
    let secret = outside.path().join("answers.json");
    fs::write(&secret, ANSWERS).expect("writable");
    let read = format!("cat {}", secret.display());
    let write = "echo changed > ring.py; cat answers.json";
    let (said, errors, code) = check(dir, &["--run", &read]);
    assert_eq!((said.as_str(), code), ("", Some(2)), "{errors}");
    assert!(errors.contains("--run-unconfined"), "{errors}");
    check(dir, &["--run", write]);
    assert_eq!(
        fs::read_to_string(dir.join("ring.py")).expect("readable"),
        CODE
    );

    let (said, errors, _) = check(dir, &["--run", &read, "--run-unconfined"]);
    assert!(said.contains(matches), "{said}{errors}");
    assert!(
        said.contains(&format!("! `{read}` ran outside the sandbox")),
        "{said}"
    );

    let wrong = r"sed 's/\[ *-*[0-9]*/[99/' answers.json";
    let (said, _, code) = check(dir, &["--run", wrong]);
    assert!(
        said.contains("✗ Ring.wrap  differs from ring.py wrap"),
        "{said}"
    );
    assert_eq!(code, Some(1));
    for (command, why) in [
        ("echo hello", "expected {"),
        ("echo '{}'", "0 answers for the 103 inputs of Ring.wrap"),
        ("cat /nowhere | cat", "/nowhere"),
    ] {
        let (_, errors, code) = check(dir, &["--run", command]);
        assert_eq!(code, Some(2), "{errors}");
        assert!(errors.contains(why), "{errors}");
        assert!(errors.contains("--run-unconfined"), "{errors}");
    }
}
