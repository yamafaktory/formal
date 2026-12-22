//! A Lean that has already read its imports, kept running between checks.

use std::{
    collections::{
        BTreeMap,
        HashMap,
    },
    ffi::OsString,
    io::{
        BufRead,
        BufReader,
        Read,
        Write,
    },
    os::unix::process::CommandExt,
    path::Path,
    process::{
        Child,
        ChildStdin,
        Command,
        Stdio,
    },
    sync::{
        Arc,
        Mutex,
        OnceLock,
        TryLockError,
        atomic::{
            AtomicBool,
            Ordering,
        },
        mpsc::{
            self,
            Receiver,
            RecvTimeoutError,
            Sender,
        },
    },
    thread,
    time::Duration,
};

use formal_core::lean_text::runs_code;
use serde::Deserialize;
use serde_json::{
    Value,
    json,
};

use crate::{
    audit,
    env::Env,
    logger::{
        Tag,
        log,
    },
    run::{
        Captured,
        kill_group,
    },
};

/// The header of a proof that uses Mathlib, the one warm Lean the server starts at once.
pub const WARM_IMPORT: &str = "import Mathlib";

/// The headers of a proof that a warm Lean reads when one asks for it.
const PROOF_IMPORTS: [&str; 2] = [WARM_IMPORT, "import Plausible"];

/// The headers of the files formal writes for a spec in core Lean.
pub const FORMAL_HEADERS: [&str; 4] = [
    "",
    "import FormalGround",
    "import FormalLearn",
    "import Plausible\nimport FormalSearch",
];

const OFF: [&str; 4] = ["off", "none", "0", "false"];

const IMPORT_TIMEOUT: Duration = Duration::from_mins(2);

const MAX_COMMANDS: u32 = 1000;

/// The header of `lean_code` and the command to send a warm Lean that read it, or nothing
/// when the file has to be checked cold.
///
/// Import lines are blanked rather than removed, so every position Lean reports
/// is the one it would have reported for the file.
#[must_use]
pub fn warm_command(lean_code: &str) -> Option<(String, String)> {
    if runs_code(lean_code).is_some() {
        return None;
    }
    let lean_code = lean_code.trim_start_matches('\u{feff}');
    let mut command = String::with_capacity(lean_code.len());
    let mut header = String::new();
    let mut in_header = true;
    for segment in lean_code.split_inclusive('\n') {
        let line = segment.trim_end_matches(['\n', '\r']);
        let trimmed = line.trim();
        if trimmed.starts_with("import") {
            if !in_header {
                return None;
            }
            if !header.is_empty() {
                header.push('\n');
            }
            header.push_str(trimmed);
            command.push_str(&segment[line.len()..]);
            continue;
        }
        if !trimmed.is_empty() {
            in_header = false;
        }
        command.push_str(segment);
    }
    let known = header.is_empty()
        || PROOF_IMPORTS.contains(&header.as_str())
        || FORMAL_HEADERS.contains(&header.as_str());
    known.then_some((header, command))
}

#[derive(Deserialize)]
struct Reply {
    #[serde(default)]
    messages: Vec<Value>,
    env: Option<u64>,
}

/// What `lean --json` would have printed for the same file, from a REPL reply.
///
/// Nothing when the reply is not one the REPL gives for a command it ran.
#[must_use]
pub fn captured_from_reply(reply: &str) -> Option<Captured> {
    let reply: Reply = serde_json::from_str(reply).ok()?;
    reply.env?;
    let mut failed = false;
    let mut lines = Vec::with_capacity(reply.messages.len());
    for mut message in reply.messages {
        let severity = message.get_mut("severity")?;
        match severity.as_str()? {
            "info" => *severity = json!("information"),
            "error" => failed = true,
            _ => {}
        }
        lines.push(message.to_string());
    }
    Some(Captured {
        code: Some(i32::from(failed)),
        stdout: lines.join("\n"),
        stderr: String::new(),
        timed_out: false,
    })
}

/// How to start a warm Lean.
#[derive(Clone, Debug)]
pub struct Launch {
    /// The command, already confined.
    pub argv: Vec<OsString>,
    /// Where it runs.
    pub cwd: std::path::PathBuf,
    /// Its whole environment.
    pub env: BTreeMap<OsString, OsString>,
}

/// What a warm Lean made of a command.
#[derive(Debug)]
pub enum Warmed {
    /// It answered, in the shape a cold run leaves behind.
    Replied(Captured),
    /// It ran past the deadline and was killed.
    TimedOut,
}

enum Asked {
    Answered(String),
    TimedOut,
    Broken,
}

#[derive(Debug)]
struct Session {
    child: Child,
    stdin: ChildStdin,
    replies: Receiver<String>,
    commands: u32,
    base: u64,
}

fn spawn_child(launch: &Launch) -> std::io::Result<Child> {
    let (program, rest) = launch
        .argv
        .split_first()
        .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::InvalidInput, "nothing to run"))?;
    Command::new(program)
        .args(rest)
        .current_dir(&launch.cwd)
        .env_clear()
        .envs(&launch.env)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .process_group(0)
        .spawn()
}

type Spawned = std::io::Result<Child>;

#[derive(Debug)]
struct Spawner {
    requests: Sender<(Launch, Sender<Spawned>)>,
}

impl Spawner {
    fn new() -> Self {
        let (requests, received) = mpsc::channel::<(Launch, Sender<Spawned>)>();
        thread::spawn(move || {
            for (launch, answer) in received {
                let _ = answer.send(spawn_child(&launch));
            }
        });
        Self { requests }
    }

    fn spawn(&self, launch: &Launch) -> Spawned {
        let gone = || std::io::Error::other("the thread that starts warm Leans is gone");
        let (answer, answered) = mpsc::channel();
        self.requests
            .send((launch.clone(), answer))
            .map_err(|_| gone())?;
        answered.recv().map_err(|_| gone())?
    }
}

impl Session {
    fn spawn(launch: &Launch, spawner: &Spawner) -> std::io::Result<Self> {
        let mut child = spawner.spawn(launch)?;
        let missing = || std::io::Error::other("a pipe the child was given did not exist");
        let stdin = child.stdin.take().ok_or_else(missing)?;
        let stdout = child.stdout.take().ok_or_else(missing)?;
        Ok(Self {
            child,
            stdin,
            replies: read_replies(stdout),
            commands: 0,
            base: 0,
        })
    }

    fn ask(&mut self, command: &Value, timeout: Duration) -> Asked {
        let sent = writeln!(self.stdin, "{command}\n").and_then(|()| self.stdin.flush());
        if sent.is_err() {
            return Asked::Broken;
        }
        match self.replies.recv_timeout(timeout) {
            Ok(reply) => Asked::Answered(reply),
            Err(RecvTimeoutError::Timeout) => Asked::TimedOut,
            Err(RecvTimeoutError::Disconnected) => Asked::Broken,
        }
    }

    fn prepare(&mut self, command: &Value, what: &str) -> Result<u64, String> {
        match self.ask(command, IMPORT_TIMEOUT) {
            Asked::Answered(reply) => {
                let env = serde_json::from_str::<Reply>(&reply)
                    .ok()
                    .and_then(|parsed| parsed.env);
                match (captured_from_reply(&reply), env) {
                    (Some(captured), Some(env)) if captured.code == Some(0) => Ok(env),
                    _ => Err(format!("{what} failed: {reply}")),
                }
            }
            Asked::TimedOut => Err(format!(
                "{what} took more than {}s",
                IMPORT_TIMEOUT.as_secs()
            )),
            Asked::Broken => Err(format!("the REPL exited while {what}")),
        }
    }

    fn start(launch: &Launch, spawner: &Spawner, header: &str) -> Result<Self, String> {
        let mut session = Self::spawn(launch, spawner).map_err(|e| e.to_string())?;
        session.base = session.prepare(
            &json!({ "cmd": format!("{header}\nimport {}\nset_option Elab.async true", audit::CHECK_MODULE) }),
            "reading the imports and the axiom audit",
        )?;
        Ok(session)
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        kill_group(self.child.id());
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn read_replies(stdout: impl Read + Send + 'static) -> Receiver<String> {
    let (send, receive) = mpsc::channel();
    thread::spawn(move || {
        let mut reply = String::new();
        for line in BufReader::new(stdout).lines() {
            let Ok(line) = line else {
                return;
            };
            if line.trim().is_empty() {
                if !reply.is_empty() && send.send(std::mem::take(&mut reply)).is_err() {
                    return;
                }
                continue;
            }
            reply.push_str(&line);
            reply.push('\n');
        }
    });
    receive
}

/// Warm Leans that read one header, each taken by whichever check finds it free.
#[derive(Debug)]
pub struct Warm {
    header: String,
    sessions: Vec<Mutex<Option<Session>>>,
    enabled: AtomicBool,
    max_commands: u32,
    spawner: OnceLock<Spawner>,
}

type Slot<'a> = std::sync::MutexGuard<'a, Option<Session>>;

impl Warm {
    /// The same, for Leans that read `header`.
    #[must_use]
    pub fn reading(header: &str, processes: usize) -> Self {
        Self {
            header: header.to_string(),
            sessions: (0..processes).map(|_| Mutex::new(None)).collect(),
            enabled: AtomicBool::new(processes > 0),
            max_commands: MAX_COMMANDS,
            spawner: OnceLock::new(),
        }
    }

    /// The same Leans, each started again after `max_commands` checks.
    #[must_use]
    pub fn with_max_commands(self, max_commands: u32) -> Self {
        Self {
            max_commands,
            ..self
        }
    }

    /// Whether checks may still be sent here.
    #[must_use]
    pub fn enabled(&self) -> bool {
        self.enabled.load(Ordering::Relaxed)
    }

    /// How many warm Leans there may be at once.
    #[must_use]
    pub fn processes(&self) -> usize {
        self.sessions.len()
    }

    /// Start every warm Lean now, side by side, rather than on first use.
    pub fn warm_up(&self, launch: impl Fn() -> Result<Launch, String> + Sync) {
        if !self.enabled() {
            return;
        }
        thread::scope(|scope| {
            for slot in &self.sessions {
                let launch = &launch;
                scope.spawn(move || {
                    if let Some(mut session) = free(slot)
                        && session.is_none()
                    {
                        *session = self.start(launch);
                    }
                });
            }
        });
    }

    /// Check `command`, or nothing when it has to be checked cold instead.
    pub fn check(
        &self,
        command: &str,
        timeout: Duration,
        launch: impl FnOnce() -> Result<Launch, String>,
    ) -> Option<Warmed> {
        if !self.enabled() {
            return None;
        }
        let mut guard = self.take()?;
        if guard.is_none() {
            *guard = self.start(launch);
        }
        let session = guard.as_mut()?;
        let asked = session.ask(&json!({ "cmd": command, "env": session.base }), timeout);
        session.commands += 1;
        let recycle = session.commands >= self.max_commands;
        let warmed = match asked {
            Asked::Answered(reply) => captured_from_reply(&reply).map(Warmed::Replied),
            Asked::TimedOut => Some(Warmed::TimedOut),
            Asked::Broken => None,
        };
        if recycle || !matches!(warmed, Some(Warmed::Replied(_))) {
            *guard = None;
        }
        warmed
    }

    fn take(&self) -> Option<Slot<'_>> {
        let mut unstarted = None;
        for slot in &self.sessions {
            if let Some(guard) = free(slot) {
                if guard.is_some() {
                    return Some(guard);
                }
                unstarted.get_or_insert(guard);
            }
        }
        unstarted
    }

    fn start(&self, launch: impl FnOnce() -> Result<Launch, String>) -> Option<Session> {
        let spawner = self.spawner.get_or_init(Spawner::new);
        match launch().and_then(|launch| Session::start(&launch, spawner, &self.header)) {
            Ok(session) => Some(session),
            Err(reason) => {
                if self.enabled.swap(false, Ordering::Relaxed) {
                    log(
                        Tag::Lean,
                        &format!("warm Lean unavailable, checking cold: {reason}"),
                    );
                }
                None
            }
        }
    }
}

/// A [`Warm`] for each header a check has used, each started on first use.
#[derive(Debug)]
pub struct Pools {
    processes: usize,
    max_commands: u32,
    by_header: Mutex<HashMap<String, Arc<Warm>>>,
    armed: Mutex<&'static [&'static str]>,
}

impl Pools {
    /// Up to `processes` warm Leans for each header; none when zero.
    #[must_use]
    pub fn new(processes: usize) -> Self {
        Self {
            processes,
            max_commands: MAX_COMMANDS,
            by_header: Mutex::default(),
            armed: Mutex::new(&[]),
        }
    }

    /// The same Leans, each started again after `max_commands` checks.
    #[must_use]
    pub fn with_max_commands(self, max_commands: u32) -> Self {
        Self {
            max_commands,
            ..self
        }
    }

    /// The Leans that read `header`.
    #[must_use]
    pub fn reading(&self, header: &str) -> Arc<Warm> {
        let mut pools = self
            .by_header
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        Arc::clone(pools.entry(header.to_string()).or_insert_with(|| {
            Arc::new(Warm::reading(header, self.processes).with_max_commands(self.max_commands))
        }))
    }

    /// Let [`Pools::start_once`] start the Leans for each of `headers`, which it does not until
    /// asked.
    pub fn arm(&self, headers: &'static [&'static str]) {
        *self
            .armed
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner) = headers;
    }

    /// Once armed, start the Leans for each header it was armed with on threads of their own,
    /// the first time only.
    pub fn start_once(&self, launch: impl FnOnce() -> Result<Launch, String>) {
        let headers = std::mem::take(
            &mut *self
                .armed
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner),
        );
        if self.processes == 0 || headers.is_empty() {
            return;
        }
        let Ok(launch) = launch() else {
            return;
        };
        for header in headers {
            let warm = self.reading(header);
            let launch = launch.clone();
            thread::spawn(move || warm.warm_up(|| Ok(launch.clone())));
        }
    }

    /// Check `command` in a Lean that read `header`, or nothing when it has to be checked
    /// cold instead.
    pub fn check(
        &self,
        header: &str,
        command: &str,
        timeout: Duration,
        launch: impl FnOnce() -> Result<Launch, String>,
    ) -> Option<Warmed> {
        if self.processes == 0 {
            return None;
        }
        self.reading(header).check(command, timeout, launch)
    }
}

fn free(slot: &Mutex<Option<Session>>) -> Option<Slot<'_>> {
    match slot.try_lock() {
        Ok(guard) => Some(guard),
        Err(TryLockError::Poisoned(poisoned)) => Some(poisoned.into_inner()),
        Err(TryLockError::WouldBlock) => None,
    }
}

/// How many warm Leans `FORMAL_WARM` asks for: a count, `off` for none, and one
/// when it is unset or says anything else.
#[must_use]
pub fn processes(env: &Env) -> usize {
    let Some(value) = env.get("FORMAL_WARM") else {
        return 1;
    };
    if OFF.contains(&value.to_lowercase().as_str()) {
        return 0;
    }
    value.parse().unwrap_or(1)
}

/// Where `lake build repl` leaves the REPL inside a Lean project.
#[must_use]
pub fn repl_bin(lean_project_dir: &Path) -> std::path::PathBuf {
    lean_project_dir.join(".lake/packages/REPL/.lake/build/bin/repl")
}

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use super::*;

    mod eligibility {
        use super::*;

        #[test]
        fn the_import_is_blanked_and_every_line_keeps_its_number() {
            assert_eq!(
                warm_command("import Mathlib\n\ntheorem t : True := trivial\n"),
                Some((
                    "import Mathlib".to_string(),
                    "\n\ntheorem t : True := trivial\n".to_string()
                ))
            );
        }

        #[test]
        fn a_crlf_header_keeps_its_line_ending() {
            assert_eq!(
                warm_command("import Mathlib\r\ntheorem t : True := trivial"),
                Some((
                    "import Mathlib".to_string(),
                    "\r\ntheorem t : True := trivial".to_string()
                ))
            );
        }

        #[test]
        fn a_proof_without_an_import_is_checked_by_a_lean_that_read_no_header() {
            assert_eq!(
                warm_command("theorem t : True := trivial\n"),
                Some((String::new(), "theorem t : True := trivial\n".to_string()))
            );
        }

        #[test]
        fn the_modules_formal_writes_files_with_are_checked_warm_under_their_header() {
            for module in [
                "FormalGround",
                "FormalLearn",
                "Plausible",
                "Plausible\nimport FormalSearch",
            ] {
                let header = format!("import {module}");
                assert_eq!(
                    warm_command(&format!("{header}\ntheorem t : True := trivial")).map(|w| w.0),
                    Some(header),
                );
            }
        }

        #[test]
        fn a_byte_order_mark_is_dropped_as_the_cold_file_drops_it() {
            assert_eq!(
                warm_command("\u{feff}import Plausible\ntheorem t : True := trivial"),
                Some((
                    "import Plausible".to_string(),
                    "\ntheorem t : True := trivial".to_string()
                ))
            );
            assert_eq!(
                warm_command("\u{feff}theorem t : True := trivial").map(|w| w.1),
                Some("theorem t : True := trivial".to_string())
            );
        }

        #[test]
        fn any_other_import_is_checked_cold() {
            for code in [
                "import Mathlib.Tactic\ntheorem t : True := trivial",
                "import Mathlib\nimport Mathlib.Tactic\ntheorem t : True := trivial",
                "import Mathlib -- everything\ntheorem t : True := trivial",
                "import Mathlib\nimport Mathlib\ntheorem t : True := trivial",
                "import FormalFinite\ntheorem t : True := trivial",
                "import Std.Data.HashSet\ntheorem t : True := trivial",
                "import FormalGround\nimport Mathlib\ntheorem t : True := trivial",
                "import Plausible\nimport FormalLearn\ntheorem t : True := trivial",
            ] {
                assert_eq!(warm_command(code), None, "{code}");
            }
        }

        #[test]
        fn an_import_below_the_header_is_checked_cold() {
            assert_eq!(
                warm_command("import Mathlib\ntheorem t : True := trivial\nimport Mathlib\n"),
                None
            );
        }

        #[test]
        fn anything_that_can_run_code_is_checked_cold() {
            for code in [
                "#eval IO.println \"hi\"",
                "run_cmd pure ()",
                "open Lean Elab in\ntheorem t : True := trivial",
                "elab \"x\" : tactic => pure ()",
                "macro \"x\" : tactic => `(tactic| rfl)",
                "unsafe def f : Nat := 0",
                "#exit",
            ] {
                let code = format!("import Mathlib\n{code}\n");
                assert_eq!(warm_command(&code), None, "{code}");
            }
        }
    }

    #[test]
    fn one_warm_lean_unless_told_otherwise() {
        assert_eq!(processes(&Env::from_pairs::<&str, &str>([])), 1);
        assert_eq!(processes(&Env::from_pairs([("FORMAL_WARM", "on")])), 1);
        assert_eq!(processes(&Env::from_pairs([("FORMAL_WARM", "3")])), 3);
        for value in ["off", "OFF", "0", "false", "none"] {
            assert_eq!(
                processes(&Env::from_pairs([("FORMAL_WARM", value)])),
                0,
                "{value}"
            );
        }
    }

    mod replies {
        use super::*;

        #[test]
        fn a_clean_reply_is_a_clean_run() {
            let captured = captured_from_reply(r#"{"env": 3}"#).expect("a reply");
            assert_eq!(captured.code, Some(0));
            assert_eq!(captured.stdout, "");
        }

        #[test]
        fn an_error_is_a_failing_exit_and_info_is_spelled_as_lean_spells_it() {
            let captured = captured_from_reply(
                r#"{"messages": [
                    {"severity": "info", "pos": {"line": 7, "column": 51}, "data": "Try this: exact h"},
                    {"severity": "error", "pos": {"line": 3, "column": 38}, "data": "omega could not prove the goal"}
                ], "env": 1}"#,
            )
            .expect("a reply");
            assert_eq!(captured.code, Some(1));
            let lines: Vec<Value> = captured
                .stdout
                .lines()
                .map(|line| serde_json::from_str(line).expect("one message a line"))
                .collect();
            assert_eq!(lines[0]["severity"], "information");
            assert_eq!(lines[1]["pos"]["line"], 3);
        }

        #[test]
        fn a_sorry_warning_does_not_fail_the_exit() {
            let captured = captured_from_reply(
                r#"{"messages": [{"severity": "warning", "data": "declaration uses `sorry`"}], "env": 1}"#,
            )
            .expect("a reply");
            assert_eq!(captured.code, Some(0));
        }

        #[test]
        fn a_repl_error_is_not_a_verdict() {
            assert!(captured_from_reply(r#"{"message": "Unknown environment."}"#).is_none());
            assert!(captured_from_reply("not json").is_none());
        }
    }

    mod sessions {
        use super::*;

        const FAKE_REPL: &str = r#"
            answer='{"env": 0}'
            while IFS= read -r line; do
              case "$line" in
                *slow*) sleep 30 ;;
                *crash*) exit 1 ;;
                *broken*) pending='{"message": "Unknown environment."}' ;;
                *fail*) pending='{"messages": [{"severity": "error", "data": "boom"}], "env": 1}' ;;
                '') printf '%s\n\n' "${pending:-$answer}"; pending= ;;
              esac
            done
        "#;

        fn fake() -> Launch {
            Launch {
                argv: vec!["/bin/sh".into(), "-c".into(), FAKE_REPL.into()],
                cwd: "/".into(),
                env: BTreeMap::from([(OsString::from("PATH"), OsString::from("/usr/bin:/bin"))]),
            }
        }

        fn replied(warmed: Option<Warmed>) -> Captured {
            match warmed {
                Some(Warmed::Replied(captured)) => captured,
                other => panic!("expected a reply, got {other:?}"),
            }
        }

        const SECOND: Duration = Duration::from_secs(1);

        #[test]
        fn a_command_is_answered_and_the_session_is_kept() {
            let warm = Warm::reading(WARM_IMPORT, 1);
            assert_eq!(
                replied(warm.check("ok", SECOND, || Ok(fake()))).code,
                Some(0)
            );
            assert_eq!(
                replied(warm.check("fail", SECOND, || Ok(fake()))).code,
                Some(1)
            );
            let started = warm.check("ok", SECOND, || Err("already running".to_string()));
            assert_eq!(replied(started).code, Some(0));
        }

        #[test]
        fn an_overrun_is_killed_and_the_next_check_starts_afresh() {
            let warm = Warm::reading(WARM_IMPORT, 1);
            let started = Instant::now();
            assert!(matches!(
                warm.check("slow", Duration::from_millis(200), || Ok(fake())),
                Some(Warmed::TimedOut)
            ));
            assert!(started.elapsed() < Duration::from_secs(5));
            assert_eq!(
                replied(warm.check("ok", SECOND, || Ok(fake()))).code,
                Some(0)
            );
        }

        #[test]
        fn a_repl_that_dies_or_misanswers_hands_the_check_back() {
            let warm = Warm::reading(WARM_IMPORT, 1);
            assert!(warm.check("crash", SECOND, || Ok(fake())).is_none());
            assert!(warm.check("broken", SECOND, || Ok(fake())).is_none());
            assert!(warm.enabled());
            assert_eq!(
                replied(warm.check("ok", SECOND, || Ok(fake()))).code,
                Some(0)
            );
        }

        #[test]
        fn a_busy_session_hands_the_check_back_rather_than_queueing() {
            let warm = Warm::reading(WARM_IMPORT, 1);
            let _held = warm.sessions[0].lock().expect("an unpoisoned lock");
            assert!(warm.check("ok", SECOND, || Ok(fake())).is_none());
        }

        #[test]
        fn a_second_lean_takes_the_check_the_first_is_too_busy_for() {
            let warm = Warm::reading(WARM_IMPORT, 2);
            replied(warm.check("ok", SECOND, || Ok(fake())));
            let _held = warm.sessions[0].lock().expect("an unpoisoned lock");
            replied(warm.check("ok", SECOND, || Ok(fake())));
            assert!(
                warm.sessions[1]
                    .lock()
                    .expect("an unpoisoned lock")
                    .is_some()
            );
        }

        #[test]
        fn a_running_lean_is_preferred_to_starting_another() {
            let warm = Warm::reading(WARM_IMPORT, 3);
            replied(warm.check("ok", SECOND, || Ok(fake())));
            replied(warm.check("ok", SECOND, || panic!("one is already running")));
        }

        #[test]
        fn a_lean_outlives_the_thread_that_asked_for_it() {
            if !Path::new("/usr/bin/setpriv").is_file() {
                return;
            }
            let dies_with_its_parent = || {
                let mut launch = fake();
                let mut argv: Vec<OsString> = ["/usr/bin/setpriv", "--pdeathsig", "KILL", "--"]
                    .map(OsString::from)
                    .into();
                argv.append(&mut launch.argv);
                launch.argv = argv;
                Ok(launch)
            };
            let warm = Warm::reading(WARM_IMPORT, 1);
            thread::scope(|scope| {
                scope.spawn(|| warm.warm_up(dies_with_its_parent));
            });
            thread::sleep(Duration::from_millis(200));
            replied(warm.check("ok", SECOND, || {
                panic!("the first one should still be running")
            }));
        }

        #[test]
        fn warming_up_starts_every_lean_at_once() {
            let warm = Warm::reading(WARM_IMPORT, 3);
            warm.warm_up(|| Ok(fake()));
            for slot in &warm.sessions {
                assert!(slot.lock().expect("an unpoisoned lock").is_some());
            }
        }

        #[test]
        fn a_session_is_replaced_after_its_quota_of_commands() {
            let warm = Warm::reading(WARM_IMPORT, 1).with_max_commands(2);
            replied(warm.check("ok", SECOND, || Ok(fake())));
            replied(warm.check("ok", SECOND, || Ok(fake())));
            assert!(
                warm.sessions[0]
                    .lock()
                    .expect("an unpoisoned lock")
                    .is_none()
            );
        }

        #[test]
        fn a_launch_that_fails_turns_warm_checking_off() {
            let warm = Warm::reading(WARM_IMPORT, 1);
            assert!(
                warm.check("ok", SECOND, || Err("no REPL".to_string()))
                    .is_none()
            );
            assert!(!warm.enabled());
            assert!(warm.check("ok", SECOND, || Ok(fake())).is_none());
        }

        #[test]
        fn the_headers_start_once_and_in_the_background() {
            let pools = Pools::new(1);
            pools.start_once(|| panic!("not armed yet"));
            pools.arm(&FORMAL_HEADERS);
            pools.start_once(|| Ok(fake()));
            pools.start_once(|| panic!("started once already"));
            for header in FORMAL_HEADERS {
                let warm = pools.reading(header);
                let started = Instant::now();
                while warm.sessions[0]
                    .lock()
                    .map_or(true, |session| session.is_none())
                {
                    assert!(started.elapsed() < Duration::from_secs(5), "{header:?}");
                    thread::sleep(Duration::from_millis(10));
                }
            }
        }

        #[test]
        fn only_the_headers_armed_start() {
            let pools = Pools::new(1);
            pools.arm(&[""]);
            pools.start_once(|| Ok(fake()));
            let started: Vec<String> = pools
                .by_header
                .lock()
                .expect("an unpoisoned lock")
                .keys()
                .cloned()
                .collect();
            assert_eq!(started, vec![String::new()]);
        }

        #[test]
        fn switched_off_it_never_launches() {
            let warm = Warm::reading(WARM_IMPORT, 0);
            assert!(
                warm.check("ok", SECOND, || panic!("nothing to launch"))
                    .is_none()
            );
        }
    }
}
