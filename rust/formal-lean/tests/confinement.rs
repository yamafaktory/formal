//! The sandbox exercised against a real confiner, not just inspected.
//!
//! Every other test reads the command that would be run. These run it. An argv
//! that looks right and confines nothing is the failure worth catching, and it is
//! invisible from the argv alone.
//!
//! Each test does nothing when no confiner is installed — there is no verdict
//! to give on a machine that cannot sandbox in the first place.

use std::{
    path::{
        Path,
        PathBuf,
    },
    process::Command,
    time::{
        Duration,
        Instant,
    },
};

use formal_lean::{
    env::Env,
    paths::Paths,
    run::{
        CodeError,
        Runner,
    },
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
    let wrapped = Sandbox::new(
        Mode::Required,
        Some(confiner),
        &paths,
        &Toolchain::from_env(),
    )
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

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
fn answers_of_the_kernel(calls: &[(&str, libc::c_long, &[libc::c_long])]) -> Option<Vec<String>> {
    let calls: Vec<String> = calls
        .iter()
        .map(|(name, number, args)| format!("({name:?}, {number}, {args:?})"))
        .collect();
    let script = format!(
        "import ctypes, errno\n\
         syscall = ctypes.CDLL(None, use_errno=True).syscall\n\
         for name, number, args in [{}]:\n    \
             ctypes.set_errno(0)\n    \
             found = syscall(ctypes.c_long(number), *map(ctypes.c_long, args))\n    \
             code = ctypes.get_errno()\n    \
             print(name, errno.errorcode[code] if found == -1 else 'done')\n",
        calls.join(", ")
    );
    let output = confined(&["python3", "-c", &script])?;
    assert!(output.status.success(), "{output:?}");
    let lines = String::from_utf8(output.stdout).expect("the answers are text");
    Some(lines.lines().map(str::to_string).collect())
}

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
#[test]
fn the_filter_refuses_the_calls_that_reach_deep_into_the_kernel() {
    let user = libc::c_long::from(libc::CLONE_NEWUSER);
    let child = libc::c_long::from(libc::SIGCHLD);
    if !python_runs_confined() {
        assert!(
            Confiner::find(&Env::process()).is_none(),
            "python3 does not start confined"
        );
        return;
    }
    let Some(found) = answers_of_the_kernel(&[
        ("io_uring_setup", libc::SYS_io_uring_setup, &[1, 0]),
        ("unshare", libc::SYS_unshare, &[user]),
        ("clone", libc::SYS_clone, &[user | child, 0, 0, 0, 0]),
        ("clone3", libc::SYS_clone3, &[0, 0]),
        ("keyctl", libc::SYS_keyctl, &[0, -3, 0]),
        ("open_tree_attr", 467, &[-1, 0, 0, 0, 0]),
        ("alg", libc::SYS_socket, &[38, 5, 0]),
        ("packet", libc::SYS_socket, &[17, 3, 0]),
        ("a pair", libc::SYS_socketpair, &[17, 3, 0, 0]),
    ]) else {
        return;
    };
    assert_eq!(
        found,
        [
            "io_uring_setup ENOSYS",
            "unshare EPERM",
            "clone EPERM",
            "clone3 ENOSYS",
            "keyctl EPERM",
            "open_tree_attr EPERM",
            "alg EAFNOSUPPORT",
            "packet EAFNOSUPPORT",
            "a pair EAFNOSUPPORT",
        ]
    );
}

#[cfg(target_os = "linux")]
#[test]
fn the_filter_lets_a_program_start_threads_processes_and_sockets() {
    if !python_runs_confined() {
        assert!(
            Confiner::find(&Env::process()).is_none(),
            "python3 does not start confined"
        );
        return;
    }
    let script = "import os, socket, subprocess, sys, threading\n\
                  thread = threading.Thread(target=print, args=('thread',), kwargs={'flush': True})\n\
                  thread.start(); thread.join()\n\
                  subprocess.run(['echo', 'process'], check=True)\n\
                  for family in (socket.AF_UNIX, socket.AF_INET, socket.AF_INET6):\n    \
                      socket.socket(family, socket.SOCK_STREAM).close()\n\
                  print('sockets', sorted(int(fd) for fd in os.listdir('/proc/self/fd'))[:3])\n\
                  print('filter', os.path.exists('/proc/self/fd/3') and os.readlink('/proc/self/fd/3'))\n";
    let Some(output) = confined(&["python3", "-c", script]) else {
        return;
    };
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        "thread\nprocess\nsockets [0, 1, 2]\nfilter False\n"
    );
}

/// The probes a confined process could make, or nothing when there is no confiner.
///
/// Each probe that exists on the host afterwards is removed, so that a failure leaves nothing.
fn escaped(probes: &[PathBuf]) -> Option<Vec<PathBuf>> {
    let made: Vec<String> = probes
        .iter()
        .map(|probe| format!("mkdir -p '{}'", probe.display()))
        .collect();
    let output = confined(&["sh", "-c", &format!("{}; true", made.join("; "))])?;
    assert!(output.status.success(), "{output:?}");
    let escaped: Vec<PathBuf> = probes
        .iter()
        .filter(|probe| probe.exists())
        .cloned()
        .collect();
    for probe in &escaped {
        let _ = std::fs::remove_dir(probe);
    }
    Some(escaped)
}

#[test]
fn the_lean_project_is_not_writable() {
    let project = lean_project_dir();
    let probes = ["", ".formal_audit", ".lake"].map(|dir| project.join(dir).join("sandbox-escape"));
    if let Some(escaped) = escaped(&probes) {
        assert!(escaped.is_empty(), "{escaped:?}");
    }
}

#[test]
fn the_toolchain_is_not_writable() {
    let elan = Toolchain::from_env().elan_home;
    let probes: Vec<PathBuf> = std::fs::read_dir(elan.join("toolchains"))
        .into_iter()
        .flatten()
        .flatten()
        .map(|toolchain| toolchain.path().join("bin/sandbox-escape"))
        .chain([elan.join("sandbox-escape")])
        .collect();
    if let Some(escaped) = escaped(&probes) {
        assert!(escaped.is_empty(), "{escaped:?}");
    }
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

#[test]
fn a_program_with_two_errors_ends_at_the_second() {
    let Some(runner) = native() else { return };
    let program = "def one : Nat := nonsense\ndef main : IO Unit := nonsense\n\
                   #eval (IO.sleep 15000 : IO Unit)\n";
    let limit = Duration::from_mins(2);
    let first = runner.compute("def main : IO Unit := return\n", "", limit, &|| false);
    assert!(first.is_some());
    let started = Instant::now();
    let ran = runner.compute(program, "", Duration::from_mins(1), &|| false);
    assert_eq!(ran, None);
    let took = started.elapsed();
    assert!(took < Duration::from_secs(10), "{took:?}");
}

#[cfg(target_os = "linux")]
#[test]
fn a_program_that_takes_too_much_memory_to_compile_is_none() {
    let Some(runner) = native() else { return };
    let greedy = "def grow (n : Nat) : List Nat := Id.run do\n  let mut all := []\n  \
                  for i in [0:n] do all := i :: all\n  return all\n\n\
                  #eval (grow 200000000).length\n\ndef main : IO Unit := IO.println \"done\"\n";
    let ran = runner.compute(greedy, "", Duration::from_mins(1), &|| false);
    assert_eq!(ran, None);
}

fn asking(seconds: &str) -> Option<Runner> {
    Confiner::find(&Env::process())?;
    let asked = [("LEAN_TIMEOUT", seconds), ("FORMAL_SANDBOX", "auto")];
    let asked = asked.map(|(key, value)| (key.to_string(), value.to_string()));
    Some(Runner::resolve(&Env::from_pairs(
        std::env::vars().chain(asked),
    )))
}

#[test]
fn the_command_for_the_code_reads_its_directory_and_its_inputs_alone() {
    let Some(runner) = asking("20") else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let elsewhere = tempfile::tempdir().expect("a temporary directory");
    let secret = elsewhere.path().join("secret");
    std::fs::write(&secret, "secret").expect("writable");
    std::fs::write(dir.path().join("code"), "code").expect("writable");
    let ask = |command: &str, dir: &Path, confined| runner.run_code(command, "[1]", dir, confined);

    let said =
        ask("cat code; cat; echo why >&2 # a comment", dir.path(), true).expect("it answers");
    assert_eq!(
        (said.answers.as_str(), said.errors.as_str()),
        ("code[1]", "why")
    );
    let read = format!("cat {}", secret.display());
    assert!(matches!(
        ask(&read, dir.path(), true),
        Err(CodeError::Failed { code: Some(1), .. })
    ));
    assert_eq!(
        ask(&read, dir.path(), false).expect("it answers").answers,
        "secret"
    );
    assert!(ask("echo changed > code", dir.path(), true).is_err());
    assert!(matches!(
        ask("cat", Path::new("/"), true),
        Err(CodeError::Exposes { .. })
    ));
}

#[test]
fn a_command_for_the_code_that_does_not_end_or_prints_without_end_is_stopped() {
    let Some(runner) = asking("5") else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let ask = |command: &str| runner.run_code(command, "[]", dir.path(), true);
    assert!(matches!(ask("sleep 60"), Err(CodeError::TimedOut(_))));
    assert!(matches!(ask("yes"), Err(CodeError::TooLong)));
    let long = ask("head -c 100000 /dev/zero | tr '\\0' x >&2; exit 3");
    assert!(
        matches!(&long, Err(CodeError::Failed { code: Some(3), errors }) if errors.len() == 2000),
        "{long:?}"
    );
}
