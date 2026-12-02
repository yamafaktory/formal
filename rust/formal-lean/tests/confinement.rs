//! The sandbox exercised against a real bubblewrap, not just inspected.
//!
//! Every other test reads the command that would be run. These run it. An argv
//! that looks right and confines nothing is the failure worth catching, and it is
//! invisible from the argv alone.
//!
//! Each test does nothing when bubblewrap is not installed — there is no verdict
//! to give on a machine that cannot sandbox in the first place.

use std::{
    ffi::OsString,
    path::PathBuf,
    process::Command,
    time::Duration,
};

use formal_lean::{
    paths::Paths,
    run::Runner,
    sandbox::{
        Mode,
        Sandbox,
    },
    toolchain::Toolchain,
};

fn bwrap() -> Option<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
        .map(|dir| dir.join("bwrap"))
        .find(|candidate| candidate.is_file())
}

fn lean_project_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean_project")
}

/// Run `argv` confined, or return nothing when there is no bubblewrap to confine it.
fn confined(argv: &[&str]) -> Option<std::process::Output> {
    let bwrap = bwrap()?;
    let paths = Paths::under(lean_project_dir().parent()?.to_path_buf());
    let toolchain = Toolchain::new(
        std::env::var_os("HOME").map(PathBuf::from)?.join(".elan"),
        &std::env::var_os("PATH").unwrap_or_else(|| OsString::from("/usr/bin")),
    );
    let wrapped = Sandbox::new(Mode::Required, Some(bwrap), &paths, &toolchain)
        .wrap(argv)
        .expect("bubblewrap was found");
    let mut command = Command::new(&wrapped.argv[0]);
    command.args(&wrapped.argv[1..]);
    Some(command.output().expect("bubblewrap runs"))
}

#[test]
fn the_home_directory_is_not_readable() {
    let secret = std::env::var_os("HOME")
        .map(PathBuf::from)
        .map(|home| home.join(".bashrc"));
    let Some(secret) = secret.filter(|path| path.is_file()) else {
        return;
    };
    let Some(output) = confined(&["cat", &secret.to_string_lossy()]) else {
        return;
    };
    assert!(
        !output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stdout)
    );
}

#[test]
fn the_network_is_unreachable() {
    let Some(output) = confined(&[
        "python3",
        "-c",
        "import socket; socket.create_connection(('1.1.1.1', 443), 5)",
    ]) else {
        return;
    };
    assert!(!output.status.success());
}

#[test]
fn the_lean_project_is_readable() {
    let toolchain_file = lean_project_dir().join("lean-toolchain");
    if !toolchain_file.is_file() {
        return;
    }
    let Some(output) = confined(&["cat", &toolchain_file.to_string_lossy()]) else {
        return;
    };
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(String::from_utf8_lossy(&output.stdout).contains("leanprover"));
}

#[test]
fn the_lean_project_is_not_writable() {
    let project = lean_project_dir();
    let probe = project.join("sandbox-escape");
    let inside =
        "touch sandbox-escape; mkdir -p .formal_audit/sandbox-escape .lake/sandbox-escape; pwd";
    let Some(output) = confined(&["sh", "-c", inside]) else {
        return;
    };
    assert!(output.status.success(), "{output:?}");
    let escaped: Vec<PathBuf> = [
        probe,
        project.join(".formal_audit/sandbox-escape"),
        project.join(".lake/sandbox-escape"),
    ]
    .into_iter()
    .filter(|path| path.exists())
    .collect();
    assert!(escaped.is_empty(), "{escaped:?}");
}

#[test]
fn the_sockets_of_the_host_are_hidden() {
    let Some(output) = confined(&["ls", "-A", "/run"]) else {
        return;
    };
    let listed = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success() && !listed.contains("user") && !listed.contains("dbus"),
        "{listed}"
    );
}

fn native() -> Option<Runner> {
    bwrap()?;
    let runner = Runner::from_env();
    let project = &runner.paths().lean_project_dir;
    (project.join("lakefile.toml").is_file() && project.join(".lake").is_dir()).then_some(runner)
}

#[test]
fn a_native_program_reads_its_input_and_writes_nothing() {
    let Some(runner) = native() else { return };
    let project = runner.paths().lean_project_dir.clone();
    let outside = [
        project.join("native-escape"),
        project.join(".formal_audit/native-escape"),
    ];
    let paths: Vec<String> = outside
        .iter()
        .map(|path| format!("{:?}", path.to_string_lossy()))
        .collect();
    let program = format!(
        "def attempt (out : System.FilePath) : IO Bool := do\n  \
         try IO.FS.writeFile out \"x\"; return true catch _ => return false\n\n\
         def main : IO Unit := do\n  \
         let some path ← IO.getEnv \"FORMAL_INPUT\" | return\n  \
         IO.println s!\"input {{← IO.FS.readFile path}}\"\n  \
         for out in [path, \"native-escape\"] do\n    \
         if ← attempt out then IO.println s!\"wrote {{out}}\"\n  \
         for out in [{}] do discard <| attempt out\n",
        paths.join(", ")
    );
    for input in ["one", "two"] {
        let printed = runner.compute(&program, input, Duration::from_mins(1));
        let printed = printed.map(|ran| ran.stdout);
        assert_eq!(printed, Some(format!("input {input}\n")));
    }
    let escaped: Vec<_> = outside.iter().filter(|path| path.exists()).collect();
    assert!(escaped.is_empty(), "{escaped:?}");
}

#[test]
fn a_link_planted_while_a_program_builds_redirects_nothing() {
    let Some(runner) = native() else { return };
    let kept = tempfile::tempdir().expect("a temporary directory");
    let victim = kept.path().join("victim");
    std::fs::write(&victim, "keep").expect("writable");
    let program = format!(
        "#eval do\n  \
         for name in [\"input\", \"../input\"] do\n    \
         discard <| IO.Process.output {{ cmd := \"ln\", args := #[\"-sfn\", {:?}, name] }}\n\n\
         def main : IO Unit := do\n  \
         let some path ← IO.getEnv \"FORMAL_INPUT\" | return\n  \
         IO.print (← IO.FS.readFile path)\n",
        victim.to_string_lossy()
    );
    let printed = runner.compute(&program, "told", Duration::from_mins(1));
    let left = std::fs::read_to_string(&victim).expect("readable");
    assert_eq!(left, "keep");
    assert_eq!(printed.map(|ran| ran.stdout).as_deref(), Some("told"));
}

#[test]
fn a_program_that_does_not_compile_is_none_and_one_that_does_not_end_times_out() {
    let Some(runner) = native() else { return };
    let limit = Duration::from_secs(20);
    let broken = runner.compute("def main : IO Unit := nonsense\n", "", limit);
    assert_eq!(broken, None);
    let endless = "partial def spin (n : Nat) : IO Unit := do\n  if n == 1 then return\n  spin (n + 2)\n\ndef main : IO Unit := spin 0\n";
    let ran = runner
        .compute(endless, "", Duration::from_secs(5))
        .expect("it compiles");
    assert!(ran.timed_out && ran.code.is_none(), "{ran:?}");
}
