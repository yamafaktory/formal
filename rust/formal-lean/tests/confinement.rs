//! The sandbox exercised against a real confiner, not just inspected.
//!
//! Every other test reads the command that would be run. These run it. An argv
//! that looks right and confines nothing is the failure worth catching, and it is
//! invisible from the argv alone.
//!
//! Each test does nothing when no confiner is installed — there is no verdict
//! to give on a machine that cannot sandbox in the first place.

use std::{
    ffi::OsString,
    path::{
        Path,
        PathBuf,
    },
    process::Command,
    time::Duration,
};

use formal_lean::{
    env::Env,
    paths::Paths,
    run::Runner,
    sandbox::{
        Confiner,
        Mode,
        Sandbox,
    },
    toolchain::Toolchain,
};

fn lean_project_dir() -> PathBuf {
    let project = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean_project");
    project.canonicalize().unwrap_or(project)
}

/// Run `argv` confined, or return nothing when there is no confiner.
fn confined(argv: &[&str]) -> Option<std::process::Output> {
    let confiner = Confiner::find(&Env::process())?;
    let paths = Paths::under(lean_project_dir().parent()?.to_path_buf());
    let toolchain = Toolchain::new(
        std::env::var_os("HOME").map(PathBuf::from)?.join(".elan"),
        &std::env::var_os("PATH").unwrap_or_else(|| OsString::from("/usr/bin")),
    );
    let wrapped = Sandbox::new(Mode::Required, Some(confiner), &paths, &toolchain)
        .wrap(argv)
        .expect("a confiner was found");
    let mut command = Command::new(&wrapped.argv[0]);
    command
        .args(&wrapped.argv[1..])
        .current_dir(lean_project_dir());
    Some(command.output().expect("the confiner runs"))
}

#[test]
fn the_home_directory_is_not_readable() {
    let Some(home) = std::env::var_os("HOME").map(PathBuf::from) else {
        return;
    };
    if Confiner::find(&Env::process()).is_none() {
        return;
    }
    let kept = tempfile::tempdir_in(&home).expect("the home directory is writable");
    let secret = kept.path().join("secret");
    std::fs::write(&secret, "secret").expect("writable");
    let firmlinked =
        Path::new("/System/Volumes/Data").join(secret.strip_prefix("/").unwrap_or(&secret));
    let readable = [secret.as_path(), firmlinked.as_path()];
    for path in readable.into_iter().filter(|path| path.is_file()) {
        let Some(output) = confined(&["cat", &path.to_string_lossy()]) else {
            return;
        };
        assert!(
            !output.status.success(),
            "{}: {}",
            path.display(),
            String::from_utf8_lossy(&output.stdout)
        );
    }
}

fn python_runs_confined() -> bool {
    confined(&["python3", "-c", "pass"]).is_some_and(|output| output.status.success())
}

#[test]
fn the_network_is_unreachable() {
    if !python_runs_confined() {
        assert!(
            Confiner::find(&Env::process()).is_none(),
            "python3 does not start confined"
        );
        return;
    }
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
fn the_toolchain_is_not_writable() {
    let Some(elan) = std::env::var_os("HOME").map(|home| PathBuf::from(home).join(".elan")) else {
        return;
    };
    let Some(bin) = std::fs::read_dir(elan.join("toolchains"))
        .into_iter()
        .flatten()
        .flatten()
        .map(|toolchain| toolchain.path().join("bin"))
        .find(|bin| bin.join("con-ron").is_file())
    else {
        return;
    };
    let probe = bin.join("sandbox-escape");
    let Some(output) = confined(&["touch", &probe.to_string_lossy()]) else {
        return;
    };
    let escaped = probe.exists();
    if escaped {
        let _ = std::fs::remove_file(&probe);
    }
    assert!(!escaped, "{output:?}");
}

#[test]
fn the_sockets_of_the_host_are_unreachable() {
    let connect = "import socket, sys; socket.socket(socket.AF_UNIX).connect(sys.argv[1])";
    let sockets = [
        "/run/dbus/system_bus_socket",
        "/private/var/run/mDNSResponder",
        "/private/var/run/syslog",
    ];
    if !python_runs_confined() {
        assert!(
            Confiner::find(&Env::process()).is_none(),
            "python3 does not start confined"
        );
        return;
    }
    let reached = |output: &std::process::Output| output.status.success();
    for socket in sockets.into_iter().filter(|path| Path::new(path).exists()) {
        let open = Command::new("python3")
            .args(["-c", connect, socket])
            .output();
        if !open.is_ok_and(|output| reached(&output)) {
            continue;
        }
        let Some(output) = confined(&["python3", "-c", connect, socket]) else {
            return;
        };
        assert!(!reached(&output), "{socket}");
    }
}

#[test]
fn the_processes_of_the_host_are_hidden() {
    let marker = format!("{}", 7_000_000 + std::process::id());
    let mut host = Command::new("sleep")
        .arg(&marker)
        .spawn()
        .expect("sleep starts");
    let listed = confined(&["ps", "-ax", "-o", "command"]);
    let _ = host.kill();
    let _ = host.wait();
    let Some(output) = listed else { return };
    let listed = String::from_utf8_lossy(&output.stdout);
    assert!(!listed.contains(&marker), "{listed}");
}

#[test]
fn the_sockets_of_the_host_are_hidden() {
    if !Path::new("/run").is_dir() {
        return;
    }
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
    Confiner::find(&Env::process())?;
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
        let printed = runner.compute(&program, input, Duration::from_mins(1), &|| false);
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
    let printed = runner.compute(&program, "told", Duration::from_mins(1), &|| false);
    let left = std::fs::read_to_string(&victim).expect("readable");
    assert_eq!(left, "keep");
    assert_eq!(printed.map(|ran| ran.stdout).as_deref(), Some("told"));
}

#[test]
fn a_program_that_does_not_compile_is_none_and_one_that_does_not_end_times_out() {
    let Some(runner) = native() else { return };
    let limit = Duration::from_secs(20);
    let broken = runner.compute("def main : IO Unit := nonsense\n", "", limit, &|| false);
    assert_eq!(broken, None);
    let endless = "partial def spin (n : Nat) : IO Unit := do\n  if n == 1 then return\n  spin (n + 2)\n\ndef main : IO Unit := spin 0\n";
    let ran = runner
        .compute(endless, "", Duration::from_secs(5), &|| false)
        .expect("it compiles");
    assert!(ran.timed_out && ran.code.is_none(), "{ran:?}");
}
