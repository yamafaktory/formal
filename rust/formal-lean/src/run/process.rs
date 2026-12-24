//! A process with a time limit, and what it printed.

use std::{
    collections::BTreeMap,
    ffi::OsString,
    io::Read,
    os::unix::process::CommandExt,
    path::Path,
    process::{
        Command,
        Stdio,
    },
    sync::{
        Arc,
        Mutex,
        PoisonError,
    },
    thread,
    thread::JoinHandle,
    time::{
        Duration,
        Instant,
    },
};

use rustix::process::{
    Pid,
    Signal,
    kill_process_group,
};

/// How often a running Lean is asked whether it has finished.
const POLL: Duration = Duration::from_millis(20);

/// How long the pipes get to close once the deadline has passed and the group has
/// been killed. Enough for the last of what was written to arrive, not enough to
/// matter to a caller that asked for a bound.
const DRAIN_GRACE: Duration = Duration::from_millis(500);

/// What a finished, killed or unstartable process left behind.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Captured {
    /// The exit status, absent when the process was killed or never started.
    pub code: Option<i32>,
    /// Everything it wrote to stdout.
    pub stdout: String,
    /// Everything it wrote to stderr.
    pub stderr: String,
    /// Whether it was killed for running past its deadline.
    pub timed_out: bool,
}

/// Run a command to completion, or kill it when the deadline passes.
///
/// Both pipes are drained on their own threads. A Lean run producing more output
/// than a pipe buffer holds would otherwise block forever on a write while this
/// side blocks forever on a wait, and the timeout would be the only thing that
/// ever ended it.
///
/// The deadline bounds the call and not just the process. Waiting for the pipes
/// to close would hand that bound back to whatever holds them: a grandchild the
/// group kill did not reach, or one the process left behind before exiting
/// cleanly. Once the deadline has passed the readers are left to finish on their
/// own and what they collected so far is what comes back.
///
/// # Errors
///
/// Whatever the operating system said when the process could not be started.
pub fn run_command(
    argv: &[OsString],
    cwd: &Path,
    env: &BTreeMap<OsString, OsString>,
    timeout: Duration,
) -> std::io::Result<Captured> {
    run_command_until(argv, cwd, env, timeout, usize::MAX, &|| false)
}

pub(super) fn run_command_until(
    argv: &[OsString],
    cwd: &Path,
    env: &BTreeMap<OsString, OsString>,
    timeout: Duration,
    most: usize,
    stop: &dyn Fn() -> bool,
) -> std::io::Result<Captured> {
    let (program, rest) = argv.split_first().ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "a command with nothing to run",
        )
    })?;
    let mut child = Command::new(program)
        .args(rest)
        .current_dir(cwd)
        .env_clear()
        .envs(env)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        // Its own process group, so a deadline can reach what it starts as well as
        // the process itself. See `kill_group`.
        .process_group(0)
        .spawn()?;

    let missing = || std::io::Error::other("a pipe the child was given did not exist");
    let out_pipe = child.stdout.take().ok_or_else(missing)?;
    let err_pipe = child.stderr.take().ok_or_else(missing)?;
    let stdout = Arc::new(Mutex::new(Vec::new()));
    let stderr = Arc::new(Mutex::new(Vec::new()));
    let out = drain(out_pipe, most, &stdout);
    let err = drain(err_pipe, most, &stderr);

    let deadline = Instant::now() + timeout;
    let mut timed_out = false;
    let code = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status.code(),
            Err(_) => break None,
            Ok(None) => {}
        }
        if Instant::now() >= deadline || stop() {
            kill_group(child.id());
            let _ = child.kill();
            let _ = child.wait();
            timed_out = true;
            break None;
        }
        thread::sleep(POLL);
    };

    // The process is over, one way or the other. The pipes may not be, so the rest
    // of the deadline is what the reading gets; then the group is killed for still
    // holding them, and given a moment to let go.
    if !drained(&out, &err, deadline) {
        kill_group(child.id());
        drained(&out, &err, Instant::now() + DRAIN_GRACE);
    }

    Ok(Captured {
        code,
        stdout: String::from_utf8_lossy(&collected(&stdout)).into_owned(),
        stderr: String::from_utf8_lossy(&collected(&stderr)).into_owned(),
        timed_out,
    })
}

/// Read a pipe into `sink` until it closes, or until `sink` holds `most` bytes. The pipe closes
/// then, which ends a command that keeps printing.
///
/// In chunks rather than to the end, so that what a reader collected is readable
/// by the deadline whether or not the reader ever finishes.
fn drain(
    mut pipe: impl Read + Send + 'static,
    most: usize,
    sink: &Arc<Mutex<Vec<u8>>>,
) -> JoinHandle<()> {
    let sink = Arc::clone(sink);
    thread::spawn(move || {
        let mut buffer = [0u8; 8192];
        loop {
            match pipe.read(&mut buffer) {
                Ok(0) | Err(_) => break,
                Ok(read) => {
                    let mut sink = guard(&sink);
                    sink.extend_from_slice(&buffer[..read]);
                    if sink.len() >= most {
                        break;
                    }
                }
            }
        }
    })
}

/// Whether both readers reached the end of their pipe before `until`.
fn drained(out: &JoinHandle<()>, err: &JoinHandle<()>, until: Instant) -> bool {
    loop {
        if out.is_finished() && err.is_finished() {
            return true;
        }
        if Instant::now() >= until {
            return false;
        }
        thread::sleep(POLL);
    }
}

/// What a reader has collected so far.
fn collected(sink: &Mutex<Vec<u8>>) -> Vec<u8> {
    std::mem::take(&mut *guard(sink))
}

/// A lock on a buffer, poisoned or not: a reader that panicked mid-pipe has still
/// read everything it wrote there.
fn guard(sink: &Mutex<Vec<u8>>) -> std::sync::MutexGuard<'_, Vec<u8>> {
    sink.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Kill a process and everything it started.
///
/// The child leads its own process group, so signalling the group reaches its
/// descendants too. Killing only the child is not enough: a grandchild inherits
/// the pipe this side is still reading and holds it open. `lake env lean` is
/// exactly that shape, and so is any `sh -c` on a shell that does not exec what
/// it was given.
///
/// Sent here rather than by running `kill`, which asks the host for a binary that
/// need not be installed and, where it is, need not read `-1234` as a group.
pub(crate) fn kill_group(pid: u32) {
    let Ok(raw) = i32::try_from(pid) else {
        return;
    };
    let Some(pid) = Pid::from_raw(raw) else {
        return;
    };
    let _ = kill_process_group(pid, Signal::KILL);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn env() -> BTreeMap<OsString, OsString> {
        BTreeMap::from([(OsString::from("PATH"), OsString::from("/usr/bin:/bin"))])
    }

    fn sh(script: &str) -> Vec<OsString> {
        vec!["/bin/sh".into(), "-c".into(), script.into()]
    }

    mod running {
        use super::*;

        #[test]
        fn output_and_status_come_back() {
            let captured = run_command(
                &sh("echo out; echo err >&2; exit 3"),
                Path::new("/"),
                &env(),
                Duration::from_secs(10),
            )
            .expect("the shell runs");
            assert_eq!(captured.code, Some(3));
            assert_eq!(captured.stdout, "out\n");
            assert_eq!(captured.stderr, "err\n");
            assert!(!captured.timed_out);
        }

        #[test]
        fn a_process_that_overruns_is_killed_and_says_so() {
            let started = Instant::now();
            let captured = run_command(
                &sh("sleep 30"),
                Path::new("/"),
                &env(),
                Duration::from_millis(200),
            )
            .expect("the shell runs");
            assert!(captured.timed_out);
            assert!(captured.code.is_none());
            assert!(
                started.elapsed() < Duration::from_secs(5),
                "{:?}",
                started.elapsed()
            );
        }

        #[test]
        fn a_deadline_reaches_what_the_process_started_as_well() {
            // `sh -c 'sleep 30 & wait'` keeps a grandchild holding the pipe. Killing
            // only the shell leaves this side reading until the grandchild finishes,
            // which is the whole of the deadline's job undone.
            let started = Instant::now();
            let captured = run_command(
                &sh("sleep 30 & wait"),
                Path::new("/"),
                &env(),
                Duration::from_millis(200),
            )
            .expect("the shell runs");
            assert!(captured.timed_out);
            assert!(
                started.elapsed() < Duration::from_secs(5),
                "{:?}",
                started.elapsed()
            );
        }

        #[test]
        fn a_process_that_leaves_a_child_holding_the_pipe_does_not_stall() {
            // Nothing here overruns: the shell exits at once, and `sleep 30` keeps the
            // pipe. Waiting for the reading to end rather than for the deadline is the
            // same call taking thirty seconds for a process that took none.
            let started = Instant::now();
            let captured = run_command(
                &sh("sleep 30 & exit 0"),
                Path::new("/"),
                &env(),
                Duration::from_millis(200),
            )
            .expect("the shell runs");
            assert_eq!(captured.code, Some(0));
            assert!(
                started.elapsed() < Duration::from_secs(5),
                "{:?}",
                started.elapsed()
            );
        }

        #[test]
        fn more_output_than_a_pipe_buffer_holds_does_not_deadlock() {
            let captured = run_command(
                &sh("head -c 1000000 /dev/zero | tr '\\0' 'x'"),
                Path::new("/"),
                &env(),
                Duration::from_secs(30),
            )
            .expect("the shell runs");
            assert_eq!(captured.stdout.len(), 1_000_000);
            assert!(!captured.timed_out);
        }

        #[test]
        fn the_environment_is_replaced_rather_than_added_to() {
            let captured = run_command(
                &sh("echo ${HOME:-unset}"),
                Path::new("/"),
                &env(),
                Duration::from_secs(10),
            )
            .expect("the shell runs");
            assert_eq!(captured.stdout, "unset\n");
        }

        #[test]
        fn a_command_that_does_not_exist_is_an_error_and_not_a_verdict() {
            let argv = vec![OsString::from("/nonexistent/lean")];
            assert!(run_command(&argv, Path::new("/"), &env(), Duration::from_secs(10)).is_err());
        }

        #[test]
        fn nothing_to_run_is_refused() {
            assert!(run_command(&[], Path::new("/"), &env(), Duration::from_secs(10)).is_err());
        }
    }
}
