//! What formal approve records, and what formal check says when the spec moved from it.

use std::{
    fs,
    path::Path,
    process::Command,
};

use tempfile::TempDir;

const SPEC: &str = include_str!("../../../tests/fixtures/check/ring_omega/Ring.lean");

fn formal(dir: &Path, args: &[&str]) -> (String, String, Option<i32>) {
    let output = Command::new(env!("CARGO_BIN_EXE_formal"))
        .current_dir(dir)
        .args(args)
        .env("HOME", dir)
        .env("PROOF_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("formal runs");
    (
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
        output.status.code(),
    )
}

fn approved(text: &str) -> TempDir {
    let dir = TempDir::new().expect("a temporary directory");
    fs::write(dir.path().join("Ring.lean"), text).expect("the spec is written");
    let (stdout, _, code) = formal(dir.path(), &["approve", "Ring.lean"]);
    assert_eq!(
        (stdout.as_str(), code),
        ("approved Ring.lean in Ring.lock\n", Some(0))
    );
    dir
}

#[test]
fn approve_writes_a_lock_next_to_the_spec() {
    let dir = approved(SPEC);
    let lock = fs::read_to_string(dir.path().join("Ring.lock")).expect("the lock is written");
    assert!(lock.contains("\"Ring.in_range\""), "{lock}");
}

#[test]
fn a_spec_that_moved_from_its_lock_is_not_checked() {
    let dir = approved(SPEC);
    let weaker = SPEC
        .replace("0 ≤ wrap (index, size) ∧ wrap (index, size) < size", "True")
        .replace("end Ring", "def extra : Prop := True\n\nend Ring");
    fs::write(dir.path().join("Ring.lean"), weaker).expect("the spec is edited");
    let (stdout, _, code) = formal(dir.path(), &["check", "Ring.lean"]);
    assert_eq!(
        (stdout.as_str(), code),
        (
            "✗ Ring.lean differs from the spec approved in Ring.lock\n  changed: Ring.in_range\n  added: Ring.extra\nShow the change to whoever approves the spec. Once they approve it, `formal approve Ring.lean` records it.\n",
            Some(3)
        )
    );
}

#[test]
fn a_change_outside_the_declarations_says_so() {
    let dir = approved(SPEC);
    fs::write(
        dir.path().join("Ring.lean"),
        format!("import Std\n\n{SPEC}"),
    )
    .expect("the spec is edited");
    let (stdout, _, code) = formal(dir.path(), &["check", "Ring.lean"]);
    assert_eq!(code, Some(3));
    assert!(
        stdout.contains("  changed: text outside the named declarations\n"),
        "{stdout}"
    );
}

#[test]
fn a_lock_formal_cannot_read_is_refused() {
    let dir = approved(SPEC);
    fs::write(dir.path().join("Ring.lock"), "not a lock").expect("the lock is spoiled");
    let (_, stderr, code) = formal(dir.path(), &["check", "Ring.lean"]);
    assert_eq!(code, Some(2));
    assert!(stderr.starts_with("formal: Ring.lock: "), "{stderr}");
}
