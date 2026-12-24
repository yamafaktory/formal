//! Actually invoking Lean.
//!
//! One proof, one file, one process, confined. The parts worth naming separately
//! are the timeout — a Lean run that will not finish has to be killed rather than
//! waited on — and the reading of `lean --json`, which reports a failure the same
//! way whether the proof is wrong or the toolchain is missing.

use std::{
    collections::{
        BTreeMap,
        HashMap,
    },
    ffi::OsString,
    fmt::Write as _,
    io::{
        Read,
        Write,
    },
    os::unix::process::CommandExt,
    path::{
        Path,
        PathBuf,
    },
    process::{
        Command,
        Stdio,
    },
    sync::{
        Arc,
        Mutex,
        OnceLock,
        PoisonError,
        atomic::{
            AtomicBool,
            Ordering,
        },
    },
    thread::{
        self,
        JoinHandle,
    },
    time::{
        Duration,
        Instant,
        SystemTime,
    },
};

use formal_core::{
    lean_text::imports,
    proof_cache::sha256_hex,
    pystr,
};
use rustix::process::{
    Pid,
    Signal,
    kill_process_group,
};
use tempfile::{
    Builder,
    NamedTempFile,
    TempDir,
};
use thiserror::Error;

use crate::{
    audit::{
        self,
        Audit,
    },
    env::Env,
    lanes::{
        in_parallel,
        lanes,
    },
    logger::{
        Tag,
        log,
    },
    paths::Paths,
    sandbox::{
        NotConfined,
        Sandbox,
    },
    toolchain::Toolchain,
    verifier::{
        BatchEntry,
        Exported,
        LeanError,
        LeanResult,
        Proved,
        sweep_stale_temps,
    },
    warm::{
        FORMAL_HEADERS,
        Launch,
        Pools,
        WARM_IMPORT,
        Warmed,
        repl_bin,
        warm_command,
    },
};

/// Replay the export of each verdict that has no problem, on up to `lanes` threads, and add the
/// problem `replay` finds to that verdict. A verdict with no export cannot be replayed.
fn replay_each(
    verdicts: &mut [Verdict],
    lanes: usize,
    replay: impl Fn(&str) -> Option<String> + Sync,
) {
    let problems = in_parallel(verdicts, lanes, |verdict| {
        if !verdict.problems.is_empty() {
            return None;
        }
        verdict
            .export
            .as_deref()
            .map_or_else(|| Some(UNREPLAYED.to_string()), &replay)
    });
    for (verdict, problem) in verdicts.iter_mut().zip(problems) {
        verdict.problems.extend(problem);
    }
}

fn scratch(dir: &Path, suffix: &str, text: &str) -> Result<NamedTempFile, RunError> {
    let unwritable = |source| RunError::Unwritable {
        dir: dir.to_path_buf(),
        source,
    };
    let mut scratch = Builder::new()
        .prefix("tmp_")
        .suffix(suffix)
        .tempfile_in(dir)
        .map_err(unwritable)?;
    scratch
        .write_all(text.as_bytes())
        .and_then(|()| scratch.flush())
        .map_err(unwritable)?;
    Ok(scratch)
}

const TOO_OLD: &str = "\nThe second check needs the exporter that recent Lean releases ship. A Lean \
                       project from an older formal keeps its Lean: move the project away and run \
                       `formal setup`.";

/// How each error of the second check starts.
pub const RECHECK_FAILED: &str = "formal checked this proof again, in a Lean that ran none of its code, \
                              and that check failed: ";

const UNEXPORTED: &str = "the check reported no declarations to check again";

const KERNEL: &str = "con-ron";

const RECHECK_COMMANDS: u32 = 20;

const KERNEL_REFUSED: &str = "con-ron, a kernel written apart from Lean's, refuses it: ";

const KERNEL_UNREAD: &str = "con-ron could not read the export of this proof: ";

const NO_KERNEL: &str = "the toolchain has no con-ron to replay the proof in — run: formal setup";

const UNREPLAYED: &str = "the second check gave no export for con-ron to replay";

fn refused(result: LeanResult, problems: Vec<String>) -> LeanResult {
    if problems.is_empty() {
        return result;
    }
    LeanResult {
        success: false,
        errors: problems
            .into_iter()
            .map(|problem| LeanError {
                severity: "error".to_string(),
                data: format!("{RECHECK_FAILED}{problem}"),
                ..LeanError::default()
            })
            .collect(),
        ..result
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq, serde::Deserialize)]
struct Verdict {
    problems: Vec<String>,
    proved: Vec<Proved>,
    #[serde(skip)]
    export: Option<String>,
}

impl Verdict {
    fn failed(problems: Vec<String>) -> Self {
        Self {
            problems,
            ..Self::default()
        }
    }
}

fn kernel_problem(ran: &Captured, timeout: Duration) -> Option<String> {
    let said = format!("{}\n{}", ran.stdout, ran.stderr);
    let reason = said
        .lines()
        .rev()
        .find(|line| !line.trim().is_empty())
        .unwrap_or("no reason given");
    match ran.code {
        _ if ran.timed_out => Some(format!("{KERNEL} took more than {}s", timeout.as_secs())),
        Some(0) => None,
        Some(1) => Some(format!("{KERNEL_REFUSED}{reason}")),
        _ => Some(format!("{KERNEL_UNREAD}{reason}")),
    }
}

fn recheck_verdicts(stdout: &str, nonce: &str, scopes: &[String]) -> Vec<Verdict> {
    let marker = format!("formal-recheck {nonce} ");
    let replay = format!("formal-replay {nonce} ");
    let messages = stdout
        .lines()
        .filter_map(|line| serde_json::from_str::<audit::Message>(line).ok());
    let mut verdicts: Option<BTreeMap<String, Verdict>> = None;
    let mut exports: BTreeMap<String, String> = BTreeMap::new();
    let mut errors = Vec::new();
    for message in messages {
        match message.severity.as_str() {
            "information" => {
                if let Some(found) = message.data.strip_prefix(&marker) {
                    verdicts = serde_json::from_str(found).ok();
                } else if let Some((scope, export)) = message
                    .data
                    .strip_prefix(&replay)
                    .and_then(|found| found.split_once('\n'))
                {
                    exports.insert(scope.to_string(), export.to_string());
                }
            }
            "error" => errors.push(message.data),
            _ => {}
        }
    }
    let silent = || Verdict::failed(vec!["the second check gave no verdict".to_string()]);
    scopes
        .iter()
        .map(|scope| match &verdicts {
            _ if !errors.is_empty() => Verdict::failed(errors.clone()),
            Some(verdicts) => verdicts.get(scope).map_or_else(silent, |verdict| Verdict {
                export: exports.remove(scope),
                ..verdict.clone()
            }),
            None => silent(),
        })
        .collect()
}

/// How long a Lean run gets before it is killed, unless `LEAN_TIMEOUT` says otherwise.
const DEFAULT_TIMEOUT: Duration = Duration::from_mins(2);

/// How long `lake env env` gets to report the environment it manages.
const LEAN_ENV_TIMEOUT: Duration = Duration::from_secs(30);

const AUDIT_BUILD_TIMEOUT: Duration = Duration::from_mins(2);

const MOST_PROGRAMS: usize = 16;

const COMPILE_MEGABYTES: usize = 3072;

const STALE_PROGRAM_AGE: Duration = Duration::from_hours(24 * 7);

const PROGRAM: &str = "program-";

const BUILDING: &str = "build";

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

/// What the command that answers for the code printed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Said {
    /// Its standard output, which holds the answers.
    pub answers: String,
    /// The last lines of its standard error.
    pub errors: String,
}

/// Why the command that answers for the code gave no answer.
#[derive(Debug, Error)]
pub enum CodeError {
    /// No sandbox can run here, and nobody turned it off.
    #[error("no sandbox can run here. Install bubblewrap, or add --run-unconfined")]
    NoSandbox,
    /// The sandbox cannot confine the command.
    #[error(transparent)]
    Unconfined(NotConfined),
    /// The directory of the command holds one that the sandbox hides.
    #[error(
        "the sandbox hides {}, and the current directory {} holds it. Run formal from the \
         directory of the code, or add --run-unconfined",
        hidden.display(),
        dir.display()
    )]
    Exposes {
        /// The directory of the command.
        dir: PathBuf,
        /// What the sandbox hides.
        hidden: PathBuf,
    },
    /// The command did not end in time.
    #[error("it did not end in {} s, the limit that LEAN_TIMEOUT sets", .0.as_secs())]
    TimedOut(Duration),
    /// The command printed more than formal reads.
    #[error("it printed more than {} MB", MOST_SAID >> 20)]
    TooLong,
    /// The command ended with another exit code than 0.
    #[error("it ended with {}: {errors}", ended(*code))]
    Failed {
        /// The exit code, or nothing when a signal ended it.
        code: Option<i32>,
        /// The last lines of its standard error.
        errors: String,
    },
    /// The command could not start.
    #[error(transparent)]
    Io(#[from] std::io::Error),
}

const MOST_SAID: usize = 64 << 20;

const ERROR_LINES: usize = 5;

const ERROR_CHARS: usize = 2000;

fn ended(code: Option<i32>) -> String {
    code.map_or("a signal".to_string(), |code| format!("exit code {code}"))
}

fn last_lines(text: &str) -> String {
    let lines: Vec<&str> = text
        .lines()
        .filter(|line| !line.trim().is_empty())
        .collect();
    let last = lines[lines.len().saturating_sub(ERROR_LINES)..].join("\n");
    let left_out = last.chars().count().saturating_sub(ERROR_CHARS);
    last.chars().skip(left_out).collect()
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

fn run_command_until(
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

/// Read what `lean --json` printed into a verdict.
///
/// A line that is not a JSON object is output and nothing more — Lean prints
/// plenty of those, and Python read one as a diagnostic and raised.
#[must_use]
pub fn parse_output(captured: &Captured) -> LeanResult {
    let lines: Vec<&str> = captured.stdout.lines().collect();
    let messages: Vec<LeanError> = lines
        .iter()
        .filter_map(|line| serde_json::from_str::<LeanError>(line).ok())
        .collect();

    let mut errors: Vec<LeanError> = messages
        .iter()
        .filter(|message| message.severity == "error")
        .cloned()
        .collect();

    // A sorry is a warning to Lean and a failure here: the proof has a hole in it.
    // Appended after the errors, so the first error stays the first thing Lean said.
    errors.extend(
        messages
            .iter()
            .filter(|message| message.severity == "warning" && message.data.contains("sorry"))
            .map(|message| LeanError {
                severity: "error".to_string(),
                ..message.clone()
            }),
    );

    let mut output = lines.join("\n");
    if !captured.stderr.is_empty() {
        output.push('\n');
        output.push_str(&captured.stderr);
    }
    LeanResult {
        success: captured.code == Some(0) && errors.is_empty(),
        output,
        errors,
        exported: None,
        proved: None,
    }
}

/// Lean was never asked, so there is no verdict on the proof.
///
/// Distinct from a proof Lean rejected, which is a [`LeanResult`] that did not
/// succeed. Every one of these becomes such a result carrying no diagnostics,
/// which is what tells a batch it cannot attribute anything and a caller that
/// nothing was established either way.
#[derive(Debug, Error)]
pub enum RunError {
    /// The directory scratch files go in could not be made.
    #[error("Could not prepare {dir}: {source}")]
    Unprepared {
        /// The directory in question.
        dir: PathBuf,
        /// What the filesystem said.
        source: std::io::Error,
    },

    /// The proof could not be written down for Lean to read.
    #[error("Could not write a scratch file in {dir}: {source}")]
    Unwritable {
        /// The directory in question.
        dir: PathBuf,
        /// What the filesystem said.
        source: std::io::Error,
    },

    /// Confinement was asked for by name and is not available.
    ///
    /// Running anyway would elaborate caller-authored Lean unconfined, which is
    /// the one thing the mode exists to refuse.
    #[error(transparent)]
    Unconfined(#[from] NotConfined),

    /// Lean itself could not be started.
    #[error("Could not run Lean: {0}")]
    Unstartable(#[from] std::io::Error),

    /// The axiom audit could not be compiled, so no verdict could be trusted.
    #[error("formal could not prepare its axiom audit, so it checks nothing: {0}")]
    NoAudit(String),
}

fn audit_dir(project: &Path, lean_version: &str) -> PathBuf {
    let sources = audit::MODULES.map(|(_, text)| text).join("\n");
    let digest = sha256_hex(&format!("{lean_version}\n{sources}"));
    project.join(".formal_audit").join(&digest[..16])
}

fn with_audit_on_lean_path(
    mut env: BTreeMap<OsString, OsString>,
    dir: &Path,
) -> BTreeMap<OsString, OsString> {
    let key = OsString::from("LEAN_PATH");
    let mut path = env.remove(&key).unwrap_or_default();
    if !path.is_empty() {
        path.push(":");
    }
    path.push(dir.as_os_str());
    env.insert(key, path);
    env
}

/// The one Lean a runner uses: the toolchain held to the pin the project had when it was
/// first asked, and the version that Lean gave.
#[derive(Debug)]
struct PinnedLean {
    toolchain: Toolchain,
    paths: Paths,
    pin: OnceLock<Option<String>>,
    version: OnceLock<String>,
}

impl PinnedLean {
    fn env(&self) -> BTreeMap<OsString, OsString> {
        self.toolchain
            .pinned_env(self.pin.get_or_init(|| self.paths.pinned_lean()).as_deref())
    }

    fn version(&self) -> Option<String> {
        if let Some(version) = self.version.get() {
            return Some(version.clone());
        }
        let lean = self.toolchain.which("lean")?;
        let asked = run_command(
            &[lean.into(), "--version".into()],
            &self.paths.lean_project_dir,
            &self.env(),
            LEAN_ENV_TIMEOUT,
        )
        .ok()?;
        (asked.code == Some(0) && !asked.timed_out)
            .then(|| self.version.get_or_init(|| asked.stdout).clone())
    }
}

/// The error of a run that Lean did not finish in time.
pub const TIMED_OUT: &str = "timeout";

fn timed_out(after: Duration) -> LeanResult {
    LeanResult {
        success: false,
        output: format!("Lean verification timed out after {}s", after.as_secs()),
        errors: vec![LeanError {
            severity: "error".to_string(),
            data: TIMED_OUT.to_string(),
            line: Some(0),
            col: Some(0),
            pos: None,
        }],
        exported: None,
        proved: None,
    }
}

fn failed(output: impl Into<String>) -> LeanResult {
    LeanResult {
        success: false,
        output: output.into(),
        errors: Vec::new(),
        exported: None,
        proved: None,
    }
}

/// Everything needed to run Lean, resolved once.
#[derive(Debug)]
pub struct Runner {
    paths: Paths,
    toolchain: Toolchain,
    sandbox: Sandbox,
    timeout: Duration,
    /// The environment `lake` manages, captured at first use.
    ///
    /// `lake env lean` re-invokes lake on every call just to set variables. Asking
    /// once and calling `lean` directly saves about 100ms a run. Absent means the
    /// question could not be answered and every call goes through lake instead.
    lean_env: OnceLock<Option<BTreeMap<OsString, OsString>>>,
    lean: Arc<PinnedLean>,
    prefix: OnceLock<PathBuf>,
    audit: Mutex<Option<PathBuf>>,
    programs: Mutex<HashMap<String, Slot>>,
    unconfined: AtomicBool,
    warm: Pools,
    recheck_warm: Pools,
    lanes: usize,
}

type Slot = Arc<Mutex<Option<Option<Arc<Program>>>>>;

#[derive(Debug)]
struct Program {
    dir: TempDir,
}

fn sweep_stale_programs(root: &Path) {
    let cutoff = SystemTime::now().checked_sub(STALE_PROGRAM_AGE);
    for entry in std::fs::read_dir(root).into_iter().flatten().flatten() {
        if !entry.file_name().to_string_lossy().starts_with(PROGRAM) {
            continue;
        }
        let modified = entry.metadata().and_then(|meta| meta.modified());
        if modified.is_ok_and(|at| cutoff.is_some_and(|cutoff| at < cutoff)) {
            let _ = std::fs::remove_dir_all(entry.path());
        }
    }
}

fn shared_libraries(dir: &Path) -> Vec<OsString> {
    let mut names: Vec<String> = std::fs::read_dir(dir)
        .into_iter()
        .flatten()
        .flatten()
        .filter_map(|entry| entry.file_name().into_string().ok())
        .filter(|name| name.starts_with("libInit_shared") || name.starts_with("libleanshared"))
        .filter_map(|name| Some(name.strip_prefix("lib")?.split('.').next()?.to_string()))
        .collect();
    names.sort();
    names.dedup();
    names
        .iter()
        .map(|name| format!("-l{name}").into())
        .collect()
}

impl Runner {
    /// A runner configured from the process environment.
    #[must_use]
    pub fn from_env() -> Self {
        Self::resolve(&Env::process())
    }

    /// The same, from configuration that was collected rather than read.
    #[must_use]
    pub fn resolve(env: &Env) -> Self {
        let paths = Paths::resolve(env);
        let toolchain = Toolchain::resolve(env);
        let sandbox = Sandbox::resolve(env, &paths, &toolchain);
        let timeout = env
            .number("LEAN_TIMEOUT")
            .map_or(DEFAULT_TIMEOUT, Duration::from_secs);
        Self::new(paths, toolchain, sandbox, timeout)
            .with_warm(crate::warm::processes(env))
            .with_lanes(lanes(env))
    }

    /// A runner told what to use rather than asked to find it.
    #[must_use]
    pub fn new(paths: Paths, toolchain: Toolchain, sandbox: Sandbox, timeout: Duration) -> Self {
        let lean = Arc::new(PinnedLean {
            toolchain: toolchain.clone(),
            paths: paths.clone(),
            pin: OnceLock::new(),
            version: OnceLock::new(),
        });
        Self {
            paths,
            toolchain,
            sandbox,
            timeout,
            lean_env: OnceLock::new(),
            lean,
            prefix: OnceLock::new(),
            audit: Mutex::new(None),
            programs: Mutex::default(),
            unconfined: AtomicBool::new(false),
            warm: Pools::new(0),
            recheck_warm: Pools::new(0),
            lanes: 1,
        }
    }

    /// The same runner, running up to `lanes` Lean runs that do not depend on each other at once.
    #[must_use]
    pub fn with_lanes(mut self, lanes: usize) -> Self {
        self.lanes = lanes;
        self
    }

    /// How many Lean runs that do not depend on each other go at once.
    #[must_use]
    pub fn lanes(&self) -> usize {
        self.lanes
    }

    /// How long a run may take when the caller names no time.
    #[must_use]
    pub const fn timeout(&self) -> Duration {
        self.timeout
    }

    /// The same runner, keeping up to `processes` warm Leans for the proofs that
    /// can use one.
    #[must_use]
    pub fn with_warm(mut self, processes: usize) -> Self {
        self.warm = Pools::new(processes);
        self.recheck_warm = Pools::new(processes.min(1)).with_max_commands(RECHECK_COMMANDS);
        self
    }

    /// Start the warm Leans for the files formal writes for a spec in core Lean, and the second
    /// Lean that checks a spec in core Lean again, in the background, at the first Lean run this
    /// runner makes.
    pub fn start_formal_leans(&self) {
        self.warm.arm(&FORMAL_HEADERS);
        self.recheck_warm.arm(&[""]);
    }

    /// Start the warm Lean now rather than on the first check.
    pub fn warm_up(&self) {
        thread::scope(|scope| {
            scope.spawn(|| {
                self.warm
                    .reading(WARM_IMPORT)
                    .warm_up(|| self.warm_launch());
            });
            self.recheck_warm
                .reading(WARM_IMPORT)
                .warm_up(|| self.warm_launch());
        });
    }

    fn warm_launch(&self) -> Result<Launch, String> {
        let repl = repl_bin(&self.paths.lean_project_dir);
        if !repl.is_file() {
            return Err(format!(
                "{} is not built — run: formal setup",
                repl.display()
            ));
        }
        let env = self.audited_env().map_err(|e| e.to_string())?;
        let wrapped = self.sandbox.wrap(&[repl]).map_err(|e| e.to_string())?;
        self.note_unconfined();
        Ok(Launch {
            argv: wrapped.argv,
            cwd: self.paths.lean_project_dir.clone(),
            env,
        })
    }

    fn note_unconfined(&self) {
        if let Some(reason) = self.sandbox.unconfined()
            && !self.unconfined.swap(true, Ordering::Relaxed)
            && !self.sandbox.turned_off()
        {
            log(Tag::Lean, reason);
        }
    }

    /// Why this runner launched Lean outside the sandbox, or nothing when every launch was
    /// confined or none happened.
    #[must_use]
    pub fn unconfined(&self) -> Option<&'static str> {
        self.unconfined
            .load(Ordering::Relaxed)
            .then(|| self.sandbox.unconfined())
            .flatten()
    }

    /// Where Lean will be run.
    #[must_use]
    pub fn paths(&self) -> &Paths {
        &self.paths
    }

    /// How the Lean process is confined.
    #[must_use]
    pub fn sandbox(&self) -> &Sandbox {
        &self.sandbox
    }

    fn lean_env(&self) -> Option<BTreeMap<OsString, OsString>> {
        if self.paths.core_only() {
            let mut env = self.lean.env();
            env.insert(
                "LEAN_PATH".into(),
                self.paths.package_lib("plausible").into(),
            );
            return Some(env);
        }
        self.lean_env
            .get_or_init(|| {
                let lake = self.toolchain.which("lake")?;
                let argv = vec![lake.into(), OsString::from("env"), OsString::from("env")];
                let pinned = self.lean.env();
                let captured = run_command(
                    &argv,
                    &self.paths.lean_project_dir,
                    &pinned,
                    LEAN_ENV_TIMEOUT,
                )
                .ok()?;
                if captured.code != Some(0) {
                    return None;
                }
                let mut env = pinned;
                for line in pystr::splitlines(&captured.stdout) {
                    if let Some((key, value)) = line.split_once('=') {
                        env.insert(OsString::from(key), OsString::from(value));
                    }
                }
                Some(env)
            })
            .clone()
    }

    fn audited_env(&self) -> Result<BTreeMap<OsString, OsString>, RunError> {
        self.audited().map(|(env, _)| env)
    }

    fn audited(&self) -> Result<(BTreeMap<OsString, OsString>, PathBuf), RunError> {
        if self.toolchain.which("lake").is_none() {
            return Err(RunError::Unstartable(std::io::Error::new(
                std::io::ErrorKind::NotFound,
                "the toolchain has no lake — run: formal setup",
            )));
        }
        let env = self.lean_env().ok_or_else(|| {
            RunError::NoAudit(
                "lake could not report the Lean environment — run: formal setup".into(),
            )
        })?;
        let mut compiled = self.audit.lock().unwrap_or_else(PoisonError::into_inner);
        let dir = if let Some(dir) = &*compiled {
            dir.clone()
        } else {
            let dir = self.compile_audit(&env)?;
            *compiled = Some(dir.clone());
            dir
        };
        Ok((with_audit_on_lean_path(env, &dir), dir))
    }

    /// What the Lean that checks proofs in the project says it is, or nothing when there is no
    /// Lean or it did not answer. Only an answer is kept, so a failure is asked again.
    #[must_use]
    pub fn lean_version(&self) -> Option<String> {
        self.lean.version()
    }

    /// What names the Lean and the packages of the project, asked when it is first called: the
    /// version Lean gives and the project's `lake-manifest.json`. It shares what the runner
    /// learns, so the runner and the caller name the same Lean.
    pub fn lean_identity(&self) -> impl Fn() -> Option<String> + Send + Sync + 'static {
        let lean = Arc::clone(&self.lean);
        move || {
            let version = lean.version()?;
            let packages =
                std::fs::read_to_string(lean.paths.lean_project_dir.join("lake-manifest.json"))
                    .unwrap_or_default();
            Some(format!("{version}{packages}"))
        }
    }

    fn compile_audit(&self, env: &BTreeMap<OsString, OsString>) -> Result<PathBuf, RunError> {
        let project = &self.paths.lean_project_dir;
        let lean: OsString = self
            .toolchain
            .which("lean")
            .ok_or_else(|| RunError::NoAudit("no lean to compile it with".into()))?
            .into();
        let version = self
            .lean_version()
            .ok_or_else(|| RunError::NoAudit("lean did not say which version it is".into()))?;
        let dir = audit_dir(project, &version);
        let olean = |dir: &Path| dir.join(format!("{}.olean", audit::MODULE));
        if olean(&dir).is_file() {
            return Ok(dir);
        }
        let unwritable = |source| RunError::Unwritable {
            dir: dir.clone(),
            source,
        };
        let root = dir.parent().unwrap_or(project);
        std::fs::create_dir_all(root).map_err(unwritable)?;
        let building = Builder::new()
            .prefix(".building-")
            .tempdir_in(root)
            .map_err(unwritable)?;
        let env = with_audit_on_lean_path(env.clone(), building.path());
        for (module, text) in audit::MODULES {
            let source = building.path().join(format!("{module}.lean"));
            std::fs::write(&source, text).map_err(unwritable)?;
            let argv: Vec<OsString> = vec![
                lean.clone(),
                format!("--root={}", building.path().display()).into(),
                "-o".into(),
                building.path().join(format!("{module}.olean")).into(),
                "-i".into(),
                building.path().join(format!("{module}.ilean")).into(),
                "-c".into(),
                building.path().join(format!("{module}.c")).into(),
                source.into(),
            ];
            let captured = run_command(&argv, project, &env, AUDIT_BUILD_TIMEOUT)?;
            if captured.code != Some(0) {
                let older = if module == audit::CHECK_MODULE {
                    TOO_OLD
                } else {
                    ""
                };
                return Err(RunError::NoAudit(format!(
                    "Lean could not compile {module}: {}{}{older}",
                    captured.stdout, captured.stderr
                )));
            }
        }
        if std::fs::rename(building.path(), &dir).is_err() && !olean(&dir).is_file() {
            return Err(RunError::NoAudit(format!(
                "could not move it to {}",
                dir.display()
            )));
        }
        Ok(dir)
    }

    fn lean_command(&self, path: &Path, options: &[&str]) -> Vec<OsString> {
        let lean = self
            .toolchain
            .which("lean")
            .map_or_else(|| OsString::from("lean"), Into::into);
        [lean, OsString::from("--json")]
            .into_iter()
            .chain(options.iter().map(OsString::from))
            .chain([path.into()])
            .collect()
    }

    /// Write `lean_code` to a scratch file and check it.
    ///
    /// Every way of failing to run Lean at all — no toolchain, no sandbox where
    /// one was required, an unwritable project — comes back as a failure carrying
    /// no diagnostics, which is what tells a batch it cannot attribute anything
    /// and a caller that Lean never gave a verdict.
    pub fn verify(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        self.try_verify(lean_code, timeout)
            .unwrap_or_else(|e| failed(e.to_string()))
    }

    /// The same, with the reasons Lean could not be run left typed.
    ///
    /// # Errors
    ///
    /// [`RunError`] for anything that stopped Lean being asked. A proof Lean
    /// rejected is not one of them — that is a [`LeanResult`] that did not succeed.
    pub fn try_verify(
        &self,
        lean_code: &str,
        timeout: Option<Duration>,
    ) -> Result<LeanResult, RunError> {
        self.audited_run(lean_code, timeout, &Audit::new(), &|| false)
    }

    /// The same as [`Runner::verify`], but `stop` ends a run in a Lean of its own early. Such a run
    /// counts as one that ran out of time.
    pub fn verify_until(
        &self,
        lean_code: &str,
        timeout: Option<Duration>,
        stop: &dyn Fn() -> bool,
    ) -> LeanResult {
        self.audited_run(lean_code, timeout, &Audit::new(), stop)
            .unwrap_or_else(|e| failed(e.to_string()))
    }

    /// Check a proof, and keep what its file declares for [`Runner::recheck`].
    pub fn check(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        self.audited_run(lean_code, timeout, &Audit::new().exporting(), &|| false)
            .unwrap_or_else(|e| failed(e.to_string()))
    }

    fn audited_run(
        &self,
        lean_code: &str,
        timeout: Option<Duration>,
        audit: &Audit,
        stop: &dyn Fn() -> bool,
    ) -> Result<LeanResult, RunError> {
        if lean_code.trim().is_empty() {
            return Ok(failed("Empty Lean code"));
        }
        if audit::leaves_an_in_open(lean_code) {
            return Ok(audit::unaudited());
        }

        let effective = timeout.unwrap_or(self.timeout);
        let warm =
            warm_command(lean_code).map(|(header, command)| (header, audit.called_after(&command)));
        let (captured, warmed) = self.lean_on(
            &self.warm,
            warm,
            &audit.cold_file(lean_code),
            effective,
            stop,
        )?;
        if captured.timed_out {
            return Ok(timed_out(effective));
        }
        let mut judged = audit.judge(parse_output(&captured));
        if !warmed {
            judged = Audit::from_cold_file(judged);
        }
        if let Some(exported) = &mut judged.exported {
            exported.header = imports(lean_code.trim_start_matches('\u{feff}'))
                .iter()
                .fold(String::new(), |mut header, import| {
                    let _ = writeln!(header, "import {}", import.module);
                    header
                });
        }
        Ok(judged)
    }

    fn lean_on(
        &self,
        pool: &Pools,
        warm: Option<(String, String)>,
        cold: &str,
        timeout: Duration,
        stop: &dyn Fn() -> bool,
    ) -> Result<(Captured, bool), RunError> {
        let launch = std::cell::OnceCell::new();
        let launched = || launch.get_or_init(|| self.warm_launch()).clone();
        self.warm.start_once(launched);
        self.recheck_warm.start_once(launched);
        if let Some((header, command)) = warm
            && let Some(warmed) = pool.check(&header, &command, timeout, || self.warm_launch())
        {
            let captured = match warmed {
                Warmed::Replied(captured) => captured,
                Warmed::TimedOut => Captured {
                    timed_out: true,
                    ..Captured::default()
                },
            };
            return Ok((captured, true));
        }
        Ok((self.cold(cold, &[], timeout, stop)?, false))
    }

    fn cold(
        &self,
        text: &str,
        options: &[&str],
        timeout: Duration,
        stop: &dyn Fn() -> bool,
    ) -> Result<Captured, RunError> {
        let dir = self.paths.verify_dir();
        std::fs::create_dir_all(&dir).map_err(|source| RunError::Unprepared {
            dir: dir.clone(),
            source,
        })?;
        sweep_stale_temps(&dir);
        let scratch = scratch(&dir, ".lean", text)?;
        let wrapped = self
            .sandbox
            .wrap(&self.lean_command(scratch.path(), options))?;
        self.note_unconfined();
        let env = self.audited_env()?;
        Ok(run_command_until(
            &wrapped.argv,
            &self.paths.lean_project_dir,
            &env,
            timeout,
            usize::MAX,
            stop,
        )?)
    }

    /// What Lean says about an unfinished file, without the audit. It is never a verdict: a file
    /// that this accepts can still rest on an axiom or on a declaration the kernel rejects.
    ///
    /// Lean runs cold here, because it then checks the theorems of the file in parallel. It stops at
    /// no number of errors, because it names the declarations only at the end of the file.
    #[must_use]
    pub fn draft(&self, lean_code: &str) -> LeanResult {
        let file = Audit::imported_before(lean_code);
        match self.cold(&file, &["-DmaxErrors=0"], self.timeout, &|| false) {
            Ok(captured) if captured.timed_out => timed_out(self.timeout),
            Ok(captured) if matches!(captured.code, Some(0 | 1)) => {
                Audit::from_cold_file(parse_output(&captured))
            }
            Ok(captured) => failed(format!(
                "Lean stopped before the end of the file. {}",
                captured.stderr.trim()
            )),
            Err(e) => failed(e.to_string()),
        }
    }

    /// Check a passing result again, in a Lean that runs none of the checked file's code.
    ///
    /// `spec` is the text the second Lean reads first, with its header, and the properties the
    /// proof is for. Without one, the second Lean reads only the imports of the checked file,
    /// then replays what the file declares through the kernel and reads its axioms.
    #[must_use]
    pub fn recheck(
        &self,
        result: LeanResult,
        spec: Option<(&str, &[&str])>,
        timeout: Option<Duration>,
    ) -> LeanResult {
        if !result.success {
            return result;
        }
        let Some(exported) = &result.exported else {
            return refused(result, vec![UNEXPORTED.to_string()]);
        };
        let scope = exported.within.clone().unwrap_or_default();
        let found = self.problems(exported, spec, &[scope], timeout);
        let mut verdict = found.into_iter().next().unwrap_or_default();
        verdict.proved.sort_by(|a, b| a.name.cmp(&b.name));
        let proved = spec.is_none().then_some(verdict.proved);
        refused(LeanResult { proved, ..result }, verdict.problems)
    }

    /// Check every passing proof of one batch again, in a single Lean that runs none of their
    /// code.
    #[must_use]
    pub fn recheck_batch(
        &self,
        results: Vec<(String, LeanResult)>,
        timeout: Option<Duration>,
    ) -> Vec<(String, LeanResult)> {
        let scope = |result: &LeanResult| {
            result
                .exported
                .as_ref()
                .and_then(|exported| exported.within.clone())
                .filter(|_| result.success)
        };
        let scopes: Vec<String> = results
            .iter()
            .filter_map(|(_, result)| scope(result))
            .collect();
        let found = results
            .iter()
            .find_map(|(_, result)| result.exported.as_ref())
            .map_or_else(Vec::new, |exported| {
                self.problems(exported, None, &scopes, timeout)
            });
        let mut found = found.into_iter();
        results
            .into_iter()
            .map(|(key, result)| match scope(&result) {
                Some(within) => {
                    let verdict = found.next().unwrap_or_default();
                    let unscoped = format!("{within}.");
                    let mut proved: Vec<Proved> = verdict
                        .proved
                        .into_iter()
                        .map(|proved| Proved {
                            name: proved
                                .name
                                .strip_prefix(&unscoped)
                                .map_or(proved.name.clone(), ToString::to_string),
                            ..proved
                        })
                        .collect();
                    proved.sort_by(|a, b| a.name.cmp(&b.name));
                    let result = LeanResult {
                        proved: Some(proved),
                        ..result
                    };
                    (key, refused(result, verdict.problems))
                }
                None => (key, self.recheck(result, None, timeout)),
            })
            .collect()
    }

    fn problems(
        &self,
        exported: &Exported,
        spec: Option<(&str, &[&str])>,
        scopes: &[String],
        timeout: Option<Duration>,
    ) -> Vec<Verdict> {
        let timeout = timeout.unwrap_or(self.timeout);
        let ran = self.try_problems(exported, spec, scopes, timeout);
        ran.unwrap_or_else(|e| vec![Verdict::failed(vec![e.to_string()]); scopes.len()])
    }

    fn try_problems(
        &self,
        exported: &Exported,
        spec: Option<(&str, &[&str])>,
        scopes: &[String],
        timeout: Duration,
    ) -> Result<Vec<Verdict>, RunError> {
        let dir = self.paths.verify_dir();
        std::fs::create_dir_all(&dir).map_err(|source| RunError::Unprepared {
            dir: dir.clone(),
            source,
        })?;
        let told = scratch(&dir, ".export", &exported.text)?;
        let nonce = uuid::Uuid::new_v4().simple().to_string();
        let properties = spec.map_or_else(String::new, |(_, ids)| [&[""], ids].concat().join(" "));
        let call = format!(
            "#formal_recheck \"{nonce}\" {:?} \"{}\"{properties}\n",
            told.path().to_string_lossy(),
            scopes.join(" ")
        );
        let trusted = spec.map_or_else(
            || exported.header.clone(),
            |(trusted, _)| format!("{trusted}\n\n"),
        );
        let warm =
            warm_command(&trusted).map(|(header, command)| (header, format!("{command}{call}")));
        let cold = format!("import {}\n{trusted}{call}", audit::CHECK_MODULE);
        let each = u32::try_from(scopes.len()).unwrap_or(u32::MAX).max(1);
        let batch = timeout.saturating_mul(each);
        let (captured, _) = self.lean_on(&self.recheck_warm, warm, &cold, batch, &|| false)?;
        if captured.timed_out {
            let late = format!("the second check took more than {}s", batch.as_secs());
            return Ok(vec![Verdict::failed(vec![late]); scopes.len()]);
        }
        let mut verdicts = recheck_verdicts(&captured.stdout, &nonce, scopes);
        replay_each(&mut verdicts, self.lanes, |export| {
            self.independent(export, timeout)
        });
        Ok(verdicts)
    }

    /// Compile `program` once, then run it where Lean runs: in the sandbox, or outside it
    /// with the same warning.
    /// Once `stop` holds, the compile and the run end, and a compile left unfinished leaves
    /// nothing behind.
    pub fn compute(
        &self,
        program: &str,
        input: &str,
        timeout: Duration,
        stop: &dyn Fn() -> bool,
    ) -> Option<Captured> {
        let built = self.built(program, timeout, stop)?;
        let dir = built.dir.path();
        let mut told = Builder::new().prefix("input-").tempfile_in(dir).ok()?;
        told.write_all(input.as_bytes()).ok()?;
        told.flush().ok()?;
        let binary = dir.join(BUILDING).join("program");
        let wrapped = self.sandbox.wrap_program(&[binary], dir).ok()?;
        self.note_unconfined();
        let env = BTreeMap::from([("FORMAL_INPUT".into(), told.path().into())]);
        run_command_until(&wrapped.argv, dir, &env, timeout, usize::MAX, stop).ok()
    }

    /// Run the shell command that answers for the code, in `dir`, and return what it prints. It
    /// reads `inputs` from its standard input. It runs in the sandbox, which hides the home
    /// directory but for `dir`, unless `confined` is false or `FORMAL_SANDBOX` turns the sandbox
    /// off.
    ///
    /// # Errors
    ///
    /// The [`CodeError`] that says why the command gave no answer.
    pub fn run_code(
        &self,
        command: &str,
        inputs: &str,
        dir: &Path,
        confined: bool,
    ) -> Result<Said, CodeError> {
        let given = Builder::new().prefix("formal-inputs-").tempdir()?;
        let file = given.path().join("inputs.json");
        std::fs::write(&file, inputs)?;
        let shell = [
            OsString::from("/bin/sh"),
            "-c".into(),
            format!("{{ {command}\n}} < \"$FORMAL_INPUTS\"").into(),
        ];
        let argv = if confined {
            self.sandbox.wrap_code(&shell, given.path(), dir)?.argv
        } else {
            shell.to_vec()
        };
        let mut env: BTreeMap<OsString, OsString> = std::env::vars_os().collect();
        env.insert("FORMAL_INPUTS".into(), file.into());
        let ran = run_command_until(&argv, dir, &env, self.timeout, MOST_SAID, &|| false)?;
        if ran.timed_out {
            return Err(CodeError::TimedOut(self.timeout));
        }
        if ran.stdout.len() >= MOST_SAID {
            return Err(CodeError::TooLong);
        }
        let errors = last_lines(&ran.stderr);
        if ran.code == Some(0) {
            return Ok(Said {
                answers: ran.stdout,
                errors,
            });
        }
        Err(CodeError::Failed {
            code: ran.code,
            errors,
        })
    }

    /// Compile `program` now, so that [`Runner::compute`] finds it compiled. Once `stop` is
    /// set, the compile ends and leaves nothing behind.
    pub fn prepare(&self, program: &str, timeout: Duration, stop: &dyn Fn() -> bool) {
        self.built(program, timeout, stop);
    }

    fn built(
        &self,
        program: &str,
        timeout: Duration,
        stop: &dyn Fn() -> bool,
    ) -> Option<Arc<Program>> {
        let slot = {
            let mut programs = self.programs.lock().unwrap_or_else(PoisonError::into_inner);
            let digest = sha256_hex(program);
            if programs.len() >= MOST_PROGRAMS && !programs.contains_key(&digest) {
                programs.clear();
            }
            Arc::clone(programs.entry(digest).or_default())
        };
        let mut built = slot.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(known) = built.as_ref() {
            return known.clone();
        }
        let made = self
            .build(program, timeout, stop)
            .ok()
            .flatten()
            .map(Arc::new);
        if !stop() {
            *built = Some(made.clone());
        }
        made
    }

    fn compile_modules(
        &self,
        leanc: &Path,
        env: &BTreeMap<OsString, OsString>,
        modules: &Path,
    ) -> Result<(), RunError> {
        let unwritable = |source| RunError::Unwritable {
            dir: modules.to_path_buf(),
            source,
        };
        for module in audit::COMPILED {
            let object = modules.join(format!("{module}.o"));
            if object.is_file() {
                continue;
            }
            let part = Builder::new()
                .suffix(".o")
                .tempfile_in(modules)
                .map_err(unwritable)?;
            let argv: Vec<OsString> = vec![
                leanc.into(),
                "-O2".into(),
                "-c".into(),
                "-o".into(),
                part.path().into(),
                modules.join(format!("{module}.c")).into(),
            ];
            let captured = run_command(
                &argv,
                &self.paths.lean_project_dir,
                env,
                AUDIT_BUILD_TIMEOUT,
            )?;
            if captured.code != Some(0) {
                return Err(RunError::NoAudit(captured.stderr));
            }
            part.persist(&object).map_err(|e| unwritable(e.error))?;
        }
        Ok(())
    }

    fn prefix(&self, env: &BTreeMap<OsString, OsString>) -> Result<PathBuf, RunError> {
        if let Some(prefix) = self.prefix.get() {
            return Ok(prefix.clone());
        }
        let lean = self
            .toolchain
            .which("lean")
            .ok_or_else(|| RunError::NoAudit("no lean to ask for its toolchain".into()))?;
        let asked = run_command(
            &[lean.into(), "--print-prefix".into()],
            &self.paths.lean_project_dir,
            env,
            LEAN_ENV_TIMEOUT,
        )?;
        let prefix = asked.stdout.trim();
        if asked.code != Some(0) || prefix.is_empty() {
            return Err(RunError::NoAudit(
                "lean could not name its toolchain".into(),
            ));
        }
        Ok(self.prefix.get_or_init(|| PathBuf::from(prefix)).clone())
    }

    /// Why con-ron, a kernel written apart from Lean's, refuses `export`, or nothing when it
    /// accepts it.
    #[must_use]
    pub fn independent(&self, export: &str, timeout: Duration) -> Option<String> {
        self.try_independent(export, timeout)
            .unwrap_or_else(|e| Some(e.to_string()))
    }

    fn try_independent(&self, export: &str, timeout: Duration) -> Result<Option<String>, RunError> {
        let kernel = self.prefix(&self.audited_env()?)?.join("bin").join(KERNEL);
        if !kernel.is_file() {
            return Ok(Some(NO_KERNEL.to_string()));
        }
        let dir = self.paths.verify_dir();
        let told = scratch(&dir, ".ndjson", export)?;
        let wrapped = self
            .sandbox
            .wrap_program(&[kernel.as_os_str(), told.path().as_os_str()], &dir)?;
        self.note_unconfined();
        let ran = run_command(&wrapped.argv, &dir, &BTreeMap::new(), timeout)?;
        Ok(kernel_problem(&ran, timeout))
    }

    fn build(
        &self,
        program: &str,
        timeout: Duration,
        stop: &dyn Fn() -> bool,
    ) -> Result<Option<Program>, RunError> {
        let (env, modules) = self.audited()?;
        let project = &self.paths.lean_project_dir;
        let prefix = self.prefix(&env)?;
        let leanc = prefix.join("bin/leanc");
        let libraries = prefix.join("lib/lean");
        self.compile_modules(&leanc, &env, &modules)?;

        let root = project.join(".formal_native");
        let unwritable = |source| RunError::Unwritable {
            dir: root.clone(),
            source,
        };
        std::fs::create_dir_all(&root).map_err(unwritable)?;
        if std::fs::symlink_metadata(&root)
            .map_err(unwritable)?
            .is_symlink()
        {
            return Ok(None);
        }
        sweep_stale_programs(&root);
        let dir = Builder::new()
            .prefix(PROGRAM)
            .tempdir_in(&root)
            .map_err(unwritable)?;
        let building = dir.path().join(BUILDING);
        std::fs::create_dir(&building).map_err(unwritable)?;
        let at = |name: &str| building.join(name);
        std::fs::write(at("Program.lean"), program).map_err(unwritable)?;
        let mut link: Vec<OsString> = vec![
            leanc.clone().into(),
            "-o".into(),
            at("program").into(),
            at("Program.o").into(),
        ];
        link.extend(
            audit::COMPILED
                .iter()
                .rev()
                .map(|module| modules.join(format!("{module}.o")).into()),
        );
        link.push(format!("-L{}", libraries.display()).into());
        link.push(format!("-Wl,-rpath,{}", libraries.display()).into());
        link.extend(shared_libraries(&libraries));
        let steps: [Vec<OsString>; 3] = [
            vec![
                "/bin/sh".into(),
                "-c".into(),
                "ulimit -c 0; exec \"$@\"".into(),
                "lean".into(),
                prefix.join("bin/lean").into(),
                "-DmaxErrors=1".into(),
                format!("--memory={COMPILE_MEGABYTES}").into(),
                "-c".into(),
                at("Program.c").into(),
                at("Program.lean").into(),
            ],
            vec![
                leanc.into(),
                "-O1".into(),
                "-c".into(),
                "-o".into(),
                at("Program.o").into(),
                at("Program.c").into(),
            ],
            link,
        ];
        for step in steps {
            let wrapped = self.sandbox.wrap_build(&step, &modules, &building)?;
            self.note_unconfined();
            let captured =
                run_command_until(&wrapped.argv, &building, &env, timeout, usize::MAX, stop)?;
            if captured.code != Some(0) {
                return Ok(None);
            }
        }
        Ok(Some(Program { dir }))
    }

    /// Check several proofs in one invocation, paying one Mathlib import.
    ///
    /// Nothing when the batch itself could not be run, in which case the caller
    /// verifies each proof on its own.
    pub fn verify_batch(
        &self,
        entries: &mut [BatchEntry],
        timeout: Option<Duration>,
    ) -> Option<Vec<(String, LeanResult)>> {
        crate::verifier::verify_batch(entries, |source| self.check(source, timeout))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn said(severity: &str, data: &str) -> String {
        serde_json::json!({ "severity": severity, "data": data }).to_string()
    }

    fn without_a_project() -> (TempDir, Runner) {
        let dir = TempDir::new().expect("a temporary directory");
        let file = dir.path().join("project");
        std::fs::write(&file, "").expect("the file is writable");
        let project = file.to_string_lossy().to_string();
        let runner = Runner::resolve(&Env::from_pairs([("LEAN_PROJECT_DIR", project)]));
        (dir, runner.with_warm(0))
    }

    #[test]
    fn a_second_lean_that_cannot_run_fails_the_proof() {
        let (_dir, runner) = without_a_project();
        let passing = LeanResult {
            success: true,
            exported: Some(Exported::new("")),
            ..LeanResult::default()
        };
        let rechecked = runner.recheck(passing, None, None);
        assert!(!rechecked.success, "{rechecked:?}");
    }

    #[test]
    fn a_con_ron_that_cannot_run_fails_the_proof() {
        let (_dir, runner) = without_a_project();
        let problem = runner.independent("", Duration::from_secs(1));
        assert!(problem.is_some());
    }

    #[test]
    fn a_true_proof_fails_in_a_toolchain_without_con_ron() {
        let runner = Runner::from_env().with_warm(0);
        let project = &runner.paths().lean_project_dir;
        if !project.join("lakefile.toml").is_file() || !project.join(".lake").is_dir() {
            return;
        }
        let empty = TempDir::new().expect("a temporary directory");
        runner
            .prefix
            .set(empty.path().to_path_buf())
            .expect("nothing asked for the toolchain yet");
        let checked = runner.check("theorem t : 1 + 1 = 2 := rfl\n", None);
        assert!(checked.success, "{checked:?}");
        let rechecked = runner.recheck(checked, None, None);
        assert!(!rechecked.success, "{rechecked:?}");
        assert!(
            rechecked
                .errors
                .iter()
                .any(|error| error.data.contains(NO_KERNEL)),
            "{rechecked:?}"
        );
    }

    #[test]
    fn the_second_check_passes_a_scope_only_on_its_own_empty_verdict() {
        let scopes = ["Batch0".to_string(), "Batch1".to_string()];
        let verdicts = |lines: &[String]| recheck_verdicts(&lines.join("\n"), "n0nce", &scopes);
        let problems = |found: &[Verdict]| -> Vec<Vec<String>> {
            found
                .iter()
                .map(|verdict| verdict.problems.clone())
                .collect()
        };
        let both = r#"formal-recheck n0nce {"Batch0":{"problems":[],"proved":[{"name":"Batch0.t","statement":"2 + 2 = 4","uses":[]}]},"Batch1":{"problems":["`u` rests on [sorryAx]"],"proved":[]}}"#;
        let found = verdicts(&[said("information", both)]);
        assert_eq!(
            problems(&found),
            [vec![], vec!["`u` rests on [sorryAx]".to_string()]]
        );
        assert_eq!(
            found[0].proved,
            [Proved {
                name: "Batch0.t".to_string(),
                statement: "2 + 2 = 4".to_string(),
                uses: Vec::new(),
            }]
        );
        let silent = vec!["the second check gave no verdict".to_string()];
        let other = r#"formal-recheck other {"Batch0":{"problems":[],"proved":[]}}"#;
        assert_eq!(
            problems(&verdicts(&[said("information", other)])),
            [silent.clone(), silent.clone()]
        );
        let one = r#"formal-recheck n0nce {"Batch0":{"problems":[],"proved":[]}}"#;
        assert_eq!(
            problems(&verdicts(&[said("information", one)])),
            [vec![], silent]
        );
        let failed = verdicts(&[said("information", one), said("error", "unknown constant")]);
        assert_eq!(
            problems(&failed),
            [
                vec!["unknown constant".to_string()],
                vec!["unknown constant".to_string()]
            ]
        );
    }

    #[test]
    fn con_ron_s_exit_code_says_whether_it_refused_or_could_not_read() {
        let ran = |code: Option<i32>, timed_out: bool| Captured {
            code,
            stdout: "con-ron: rejected: type mismatch in theorem t\n".to_string(),
            stderr: String::new(),
            timed_out,
        };
        let timeout = Duration::from_secs(30);
        assert_eq!(kernel_problem(&ran(Some(0), false), timeout), None);
        assert_eq!(
            kernel_problem(&ran(Some(1), false), timeout).as_deref(),
            Some(
                "con-ron, a kernel written apart from Lean's, refuses it: \
                 con-ron: rejected: type mismatch in theorem t"
            )
        );
        assert_eq!(
            kernel_problem(&ran(Some(2), false), timeout).as_deref(),
            Some(
                "con-ron could not read the export of this proof: \
                 con-ron: rejected: type mismatch in theorem t"
            )
        );
        assert_eq!(
            kernel_problem(&ran(None, true), timeout).as_deref(),
            Some("con-ron took more than 30s")
        );
    }

    #[test]
    fn each_scope_takes_the_full_export_the_second_check_gave_for_it() {
        let scopes = ["Batch0".to_string(), "Batch1".to_string()];
        let verdict = r#"formal-recheck n0nce {"Batch0":{"problems":[],"proved":[]},"Batch1":{"problems":[],"proved":[]}}"#;
        let lines = [
            said(
                "information",
                "formal-replay n0nce Batch0\n{\"meta\":{}}\n{\"in\":1}\n",
            ),
            said("information", "formal-replay other Batch1\n{\"meta\":{}}\n"),
            said("information", verdict),
        ];
        let found = recheck_verdicts(&lines.join("\n"), "n0nce", &scopes);
        assert_eq!(
            found
                .iter()
                .map(|verdict| verdict.export.as_deref())
                .collect::<Vec<_>>(),
            [Some("{\"meta\":{}}\n{\"in\":1}\n"), None]
        );
    }

    #[test]
    fn each_replay_lands_on_its_own_verdict() {
        let verdict = |problems: &[&str], export: Option<&str>| Verdict {
            problems: problems.iter().map(ToString::to_string).collect(),
            export: export.map(ToString::to_string),
            ..Verdict::default()
        };
        let mut verdicts = vec![
            verdict(&[], Some("a")),
            verdict(&["refused"], Some("b")),
            verdict(&[], None),
            verdict(&[], Some("ok")),
            verdict(&[], Some("d")),
        ];
        replay_each(&mut verdicts, 3, |export| {
            (export != "ok").then(|| format!("con-ron rejected {export}"))
        });
        let problems: Vec<Vec<String>> = verdicts.into_iter().map(|v| v.problems).collect();
        assert_eq!(
            problems,
            [
                vec!["con-ron rejected a".to_string()],
                vec!["refused".to_string()],
                vec![UNREPLAYED.to_string()],
                vec![],
                vec!["con-ron rejected d".to_string()],
            ]
        );
    }

    #[test]
    fn the_audit_is_compiled_once_per_lean_under_the_project() {
        let project = Path::new("/lean_project");
        let one = audit_dir(project, "Lean (version 4.35.0)");
        assert!(one.starts_with("/lean_project/.formal_audit"));
        assert_eq!(one, audit_dir(project, "Lean (version 4.35.0)"));
        assert_ne!(one, audit_dir(project, "Lean (version 4.36.0)"));
    }

    #[test]
    fn only_an_old_program_is_swept() {
        let root = TempDir::new().expect("a temporary directory");
        let old = SystemTime::now() - STALE_PROGRAM_AGE - Duration::from_hours(1);
        for (name, aged) in [
            ("program-old", true),
            ("program-new", false),
            ("other", true),
        ] {
            let dir = root.path().join(name);
            std::fs::create_dir(&dir).expect("writable");
            if aged {
                let opened = std::fs::File::open(&dir).expect("readable");
                opened.set_modified(old).expect("writable");
            }
        }
        sweep_stale_programs(root.path());
        let kept =
            ["program-old", "program-new", "other"].map(|name| root.path().join(name).exists());
        assert_eq!(kept, [false, true, true]);
    }

    #[test]
    fn the_audit_joins_the_lean_path_lake_reported() {
        let dir = Path::new("/audit");
        let key = OsString::from("LEAN_PATH");
        let with = with_audit_on_lean_path(
            BTreeMap::from([(key.clone(), OsString::from("/mathlib"))]),
            dir,
        );
        assert_eq!(with[&key], OsString::from("/mathlib:/audit"));
        let without = with_audit_on_lean_path(BTreeMap::new(), dir);
        assert_eq!(without[&key], OsString::from("/audit"));
    }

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

    mod reading {
        use super::*;

        fn message(severity: &str, data: &str, line: u32) -> String {
            serde_json::json!({
                "severity": severity,
                "data": data,
                "pos": { "line": line, "column": 0 },
            })
            .to_string()
        }

        fn captured(code: i32, stdout: &str) -> Captured {
            Captured {
                code: Some(code),
                stdout: stdout.to_string(),
                stderr: String::new(),
                timed_out: false,
            }
        }

        #[test]
        fn a_clean_run_succeeds() {
            let result = parse_output(&captured(0, ""));
            assert!(result.success);
            assert_eq!(result.errors, []);
        }

        #[test]
        fn an_error_is_a_failure_and_keeps_its_position() {
            let result = parse_output(&captured(1, &message("error", "unsolved goals", 12)));
            assert!(!result.success);
            assert_eq!(result.errors.len(), 1);
            assert_eq!(result.errors[0].position(), (Some(12), Some(0)));
        }

        #[test]
        fn a_sorry_lean_reports_as_an_error_fails_and_keeps_its_error() {
            let stdout = r#"{"caption":"","data":"declaration uses `sorry`","endPos":{"column":14,"line":4},"fileName":"Verify/SorryProbe.lean","isSilent":false,"keepFullRange":false,"kind":"hasSorry","pos":{"column":8,"line":4},"severity":"error"}"#;
            let result = parse_output(&captured(1, stdout));
            assert!(!result.success);
            assert_eq!(result.errors.len(), 1);
            assert_eq!(result.errors[0].data, "declaration uses `sorry`");
        }

        #[test]
        fn a_sorry_warning_is_promoted_so_a_hole_is_not_a_pass() {
            let result = parse_output(&captured(
                0,
                &message("warning", "declaration uses sorry", 4),
            ));
            assert!(!result.success);
            assert_eq!(result.errors.len(), 1);
            assert_eq!(result.errors[0].severity, "error");
        }

        #[test]
        fn a_promoted_warning_comes_after_the_real_errors() {
            let stdout = format!(
                "{}\n{}",
                message("warning", "declaration uses sorry", 9),
                message("error", "unsolved goals", 2)
            );
            let result = parse_output(&captured(1, &stdout));
            assert_eq!(result.errors[0].data, "unsolved goals");
            assert_eq!(result.errors[1].data, "declaration uses sorry");
        }

        #[test]
        fn a_line_that_is_not_json_is_output_and_nothing_more() {
            let stdout = format!("some prose Lean printed\n{}", message("error", "boom", 1));
            let result = parse_output(&captured(1, &stdout));
            assert_eq!(result.errors.len(), 1);
            assert!(result.output.starts_with("some prose Lean printed\n"));
        }

        #[test]
        fn a_message_holding_a_unicode_line_separator_stays_one_message() {
            for separator in ['\u{85}', '\u{2028}', '\u{2029}'] {
                let data = format!("before{separator}after");
                let result = parse_output(&captured(1, &message("error", &data, 3)));
                assert_eq!(result.errors.len(), 1, "{separator:?}");
                assert_eq!(result.errors[0].data, data, "{separator:?}");
            }
        }

        #[test]
        fn a_json_line_that_is_not_an_object_is_not_a_diagnostic() {
            let result = parse_output(&captured(0, "5\n[1, 2]\n\"a string\""));
            assert_eq!(result.errors, []);
            assert!(result.success);
        }

        #[test]
        fn a_nonzero_exit_with_nothing_to_report_is_still_a_failure() {
            assert!(!parse_output(&captured(1, "")).success);
        }

        #[test]
        fn stderr_is_appended_to_the_output() {
            let result = parse_output(&Captured {
                code: Some(1),
                stdout: "one".to_string(),
                stderr: "two".to_string(),
                timed_out: false,
            });
            assert_eq!(result.output, "one\ntwo");
        }
    }

    mod configuration {
        use super::*;
        use crate::env::Env;

        #[test]
        fn a_stated_timeout_is_what_lean_gets() {
            let runner = Runner::resolve(&Env::from_pairs([
                ("LEAN_TIMEOUT", "7"),
                ("FORMAL_HOME", "/srv/formal"),
            ]));
            assert_eq!(runner.timeout, Duration::from_secs(7));
            assert_eq!(
                runner.paths().lean_project_dir,
                Path::new("/srv/formal/lean_project")
            );
        }

        #[test]
        fn a_timeout_that_is_not_a_number_leaves_the_default() {
            let runner = Runner::resolve(&Env::from_pairs([("LEAN_TIMEOUT", "soon")]));
            assert_eq!(runner.timeout, DEFAULT_TIMEOUT);
        }

        #[test]
        fn sandboxing_is_off_when_the_configuration_says_so() {
            let runner = Runner::resolve(&Env::from_pairs([("FORMAL_SANDBOX", "off")]));
            assert_eq!(runner.sandbox().describe(), "off (FORMAL_SANDBOX)");
        }
    }

    mod verifying {
        use std::path::PathBuf;

        use tempfile::TempDir;

        use super::*;
        use crate::sandbox::Mode;

        fn runner(home: &Path) -> Runner {
            let paths = Paths::under(home.to_path_buf());
            let toolchain = Toolchain::new(
                PathBuf::from("/nonexistent/elan"),
                &OsString::from("/nonexistent"),
            );
            let sandbox = Sandbox::new(Mode::Off, None, &paths, &toolchain);
            Runner::new(paths, toolchain, sandbox, Duration::from_secs(5))
        }

        fn fake_olean(runner: &Runner, package: &str, name: &str) {
            let lib = runner.paths().package_lib(package);
            std::fs::create_dir_all(&lib).expect("writable");
            std::fs::write(lib.join(name), "").expect("writable");
        }

        #[test]
        fn without_mathlib_lean_gets_plausible_and_lake_is_not_asked() {
            let dir = TempDir::new().expect("a temporary directory");
            let runner = runner(dir.path());
            fake_olean(&runner, "plausible", "Plausible.olean");
            let env = runner.lean_env().expect("no lake is needed");
            assert_eq!(
                env[&OsString::from("LEAN_PATH")],
                runner.paths().package_lib("plausible").into_os_string()
            );
        }

        #[test]
        fn a_runner_keeps_the_lean_the_project_pinned_first() {
            let dir = TempDir::new().expect("a temporary directory");
            let runner = runner(dir.path());
            fake_olean(&runner, "plausible", "Plausible.olean");
            let toolchain = runner.paths().lean_project_dir.join("lean-toolchain");
            let pinned = |runner: &Runner| {
                runner.lean_env().expect("no lake is needed")[&OsString::from("ELAN_TOOLCHAIN")]
                    .clone()
            };
            std::fs::write(&toolchain, "leanprover/lean4:v4.36.0\n").expect("writable");
            let first = pinned(&runner);
            std::fs::write(&toolchain, "leanprover/lean4:v4.37.0\n").expect("writable");
            assert_eq!(pinned(&runner), first);
        }

        #[test]
        fn a_project_that_keeps_its_packages_elsewhere_asks_lake() {
            let dir = TempDir::new().expect("a temporary directory");
            let runner = runner(dir.path());
            assert!(runner.lean_env().is_none(), "this toolchain has no lake");
        }

        #[test]
        fn a_half_fetched_mathlib_is_none_and_a_whole_one_asks_lake() {
            let dir = TempDir::new().expect("a temporary directory");
            let runner = runner(dir.path());
            fake_olean(&runner, "plausible", "Plausible.olean");
            fake_olean(&runner, "mathlib", "Cache.olean");
            assert!(runner.lean_env().is_some());
            fake_olean(&runner, "mathlib", "Mathlib.olean");
            assert!(runner.lean_env().is_none(), "this toolchain has no lake");
        }

        #[test]
        fn empty_code_never_reaches_lean() {
            let dir = TempDir::new().expect("a temporary directory");
            let result = runner(dir.path()).verify("   \n ", None);
            assert_eq!(result.output, "Empty Lean code");
            assert!(!result.success);
            assert!(!dir.path().join("lean_project/Verify").exists());
        }

        #[test]
        fn a_missing_toolchain_is_a_failure_with_no_diagnostics() {
            let dir = TempDir::new().expect("a temporary directory");
            let result = runner(dir.path()).verify("theorem t : True := trivial", None);
            assert!(!result.success);
            assert!(result.errors.is_empty(), "{:?}", result.errors);
            assert!(
                result.output.contains("Could not run Lean"),
                "{}",
                result.output
            );
        }

        #[test]
        fn the_scratch_file_does_not_outlive_the_run() {
            let dir = TempDir::new().expect("a temporary directory");
            runner(dir.path()).verify("theorem t : True := trivial", None);
            let left = std::fs::read_dir(dir.path().join("lean_project/Verify"))
                .expect("the directory was made")
                .count();
            assert_eq!(left, 0);
        }

        #[test]
        fn the_reason_lean_was_never_asked_is_typed() {
            let dir = TempDir::new().expect("a temporary directory");
            let error = runner(dir.path())
                .try_verify("theorem t : True := trivial", None)
                .expect_err("there is no toolchain to find");
            assert!(matches!(error, RunError::Unstartable(_)), "{error:?}");
        }

        #[test]
        fn a_project_directory_that_cannot_be_made_is_reported_as_such() {
            let dir = TempDir::new().expect("a temporary directory");
            let blocked = dir.path().join("blocked");
            std::fs::write(&blocked, "not a directory").expect("the file is writable");
            let error = runner(&blocked)
                .try_verify("theorem t : True := trivial", None)
                .expect_err("nothing can be made under a file");
            assert!(matches!(error, RunError::Unprepared { .. }), "{error:?}");
            assert!(
                error.to_string().starts_with("Could not prepare "),
                "{error}"
            );
        }

        #[test]
        fn a_rejected_proof_is_a_verdict_and_not_a_run_error() {
            let dir = TempDir::new().expect("a temporary directory");
            let result = runner(dir.path())
                .try_verify("  \n ", None)
                .expect("nothing went wrong, there was just nothing to check");
            assert!(!result.success);
            assert_eq!(result.output, "Empty Lean code");
        }

        #[test]
        fn a_sandbox_that_was_required_and_is_missing_stops_the_run() {
            let dir = TempDir::new().expect("a temporary directory");
            let paths = Paths::under(dir.path().to_path_buf());
            let toolchain = Toolchain::new(
                PathBuf::from("/nonexistent/elan"),
                &OsString::from("/usr/bin"),
            );
            let sandbox = Sandbox::new(Mode::Required, None, &paths, &toolchain);
            let runner = Runner::new(paths, toolchain, sandbox, Duration::from_secs(5));
            let result = runner.verify("theorem t : True := trivial", None);
            assert!(!result.success);
            assert!(
                result.output.contains("bubblewrap is not installed"),
                "{}",
                result.output
            );
        }
    }
}
