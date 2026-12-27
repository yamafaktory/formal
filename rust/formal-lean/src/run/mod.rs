//! Actually invoking Lean.
//!
//! One proof, one file, one process, confined. The parts worth naming separately
//! are the timeout — a Lean run that will not finish has to be killed rather than
//! waited on — and the reading of `lean --json`, which reports a failure the same
//! way whether the proof is wrong or the toolchain is missing.

mod check;
mod code;
mod doppio;
mod modules;
mod native;
mod process;
mod second;
#[cfg(test)]
mod testing;
mod verdict;

use std::{
    collections::{
        BTreeMap,
        BTreeSet,
        HashMap,
    },
    ffi::OsString,
    io::Write,
    path::{
        Path,
        PathBuf,
    },
    sync::{
        Arc,
        Mutex,
        OnceLock,
        atomic::{
            AtomicBool,
            Ordering,
        },
    },
    thread,
    time::Duration,
};

pub use code::{
    CodeError,
    Said,
};
pub use doppio::{
    Answer,
    DOPPIO_DIGEST,
    DOPPIO_URL,
    Doppio,
};
use formal_core::pystr;
use native::Program;
pub(crate) use process::kill_group;
pub use process::{
    Captured,
    run_command,
};
pub use second::RECHECK_FAILED;
use tempfile::{
    Builder,
    NamedTempFile,
};
pub use verdict::{
    RunError,
    TIMED_OUT,
    parse_output,
};

use crate::{
    env::Env,
    lanes::lanes,
    logger::{
        Tag,
        log,
    },
    paths::Paths,
    sandbox::Sandbox,
    toolchain::Toolchain,
    warm::{
        FORMAL_HEADERS,
        Launch,
        Pools,
        WARM_IMPORT,
        repl_bin,
    },
};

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

const RECHECK_COMMANDS: u32 = 20;

/// How long a Lean run gets before it is killed, unless `LEAN_TIMEOUT` says otherwise.
const DEFAULT_TIMEOUT: Duration = Duration::from_mins(2);

/// How long `lake env env` gets to report the environment it manages.
const LEAN_ENV_TIMEOUT: Duration = Duration::from_secs(30);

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
    doppio: Option<Doppio>,
    undecided: Mutex<BTreeSet<String>>,
}

type Slot = Arc<Mutex<Option<Option<Arc<Program>>>>>;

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
        let doppio = Doppio::resolve(env, &paths);
        Self::new(paths, toolchain, sandbox, timeout)
            .with_warm(crate::warm::processes(env))
            .with_lanes(lanes(env))
            .with_doppio(doppio)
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
            doppio: None,
            undecided: Mutex::default(),
        }
    }

    /// The same runner, running up to `lanes` Lean runs that do not depend on each other at once.
    #[must_use]
    pub fn with_lanes(mut self, lanes: usize) -> Self {
        self.lanes = lanes;
        self
    }

    /// The same runner, replaying in `doppio` too what con-ron accepts.
    #[must_use]
    pub fn with_doppio(mut self, doppio: Option<Doppio>) -> Self {
        self.doppio = doppio;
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

    /// What the Lean that checks proofs in the project says it is, or nothing when there is no
    /// Lean or it did not answer. Only an answer is kept, so a failure is asked again.
    #[must_use]
    pub fn lean_version(&self) -> Option<String> {
        self.lean.version()
    }

    /// What names the Lean and the packages of the project, asked when it is first called: the
    /// version Lean gives, the project's `lake-manifest.json`, and Doppio when the runner replays
    /// proofs in it. It shares what the runner
    /// learns, so the runner and the caller name the same Lean.
    pub fn lean_identity(&self) -> impl Fn() -> Option<String> + Send + Sync + 'static {
        let lean = Arc::clone(&self.lean);
        let doppio = self.doppio.as_ref().map_or("", |_| DOPPIO_DIGEST);
        move || {
            let version = lean.version()?;
            let packages =
                std::fs::read_to_string(lean.paths.lean_project_dir.join("lake-manifest.json"))
                    .unwrap_or_default();
            Some(format!("{version}{packages}{doppio}"))
        }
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
}

#[cfg(test)]
mod tests {

    use super::{
        testing::runner,
        *,
    };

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

    mod asking {

        use tempfile::TempDir;

        use super::*;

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
    }
}
