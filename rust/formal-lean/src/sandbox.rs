//! Confinement for the Lean subprocess, which elaborates caller-authored code.
//!
//! Lean can execute arbitrary code while elaborating (`#eval`, macros,
//! `initialize`), so proofs are checked inside bubblewrap on Linux and inside
//! `sandbox-exec` on macOS: no network, no home directory, and nothing on disk writable.

use std::{
    ffi::OsString,
    path::{
        Path,
        PathBuf,
    },
};

use thiserror::Error;

use crate::{
    env::Env,
    paths::{
        Paths,
        home_dir,
        resolved,
    },
    run::CodeError,
    toolchain::Toolchain,
};

/// The spellings of a variable that mean "off".
const OFF: [&str; 5] = ["off", "none", "0", "false", ""];

const REQUIRED: [&str; 2] = ["bwrap", "sandbox-exec"];

const NIX_SYSTEM: &str = "/run/current-system";

const SANDBOX_EXEC: &str = "/usr/bin/sandbox-exec";

const BWRAP_HIDDEN: [&str; 4] = ["/tmp", "/run", "/proc", "/dev"];

const SEATBELT_HIDDEN: [&str; 2] = ["/private/tmp", "/private/var/folders"];

/// Whether `value` turns off what its variable stands for.
pub(crate) fn is_off(value: &str) -> bool {
    OFF.contains(&value.trim().to_lowercase().as_str())
}

/// The sandbox cannot confine a command.
#[derive(Clone, Debug, Error)]
pub enum NotConfined {
    /// Sandboxing was asked for by name and cannot be provided.
    #[error(
        "FORMAL_SANDBOX requires a sandbox, but bubblewrap is not installed and sandbox-exec cannot \
         run here"
    )]
    NotInstalled,

    /// The filter of system calls could not be written.
    #[error("formal could not prepare the filter of system calls for its sandbox: {0}")]
    NoFilter(String),
}

/// The program that confines Lean.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Confiner {
    /// bubblewrap, on Linux.
    Bwrap(PathBuf),
    /// `sandbox-exec`, on macOS.
    Seatbelt,
}

impl Confiner {
    /// bubblewrap from `PATH`, or else the `sandbox-exec` that macOS ships, when it can
    /// confine a process here.
    #[must_use]
    pub fn find(env: &Env) -> Option<Self> {
        std::env::split_paths(env.get("PATH").unwrap_or_default())
            .map(|dir| dir.join("bwrap"))
            .find(|candidate| candidate.is_file())
            .map(Self::Bwrap)
            .or_else(|| seatbelt_runs().then_some(Self::Seatbelt))
    }
}

#[derive(Clone, Copy)]
enum Access {
    Read,
    Write,
}

/// What `FORMAL_SANDBOX` asked for.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Mode {
    /// Confine if bubblewrap is there, and say so once if it is not.
    Auto,
    /// Confine or refuse to run.
    Required,
    /// Do not confine.
    Off,
}

impl Mode {
    /// Read the mode from the value of `FORMAL_SANDBOX`, defaulting to `Auto`.
    #[must_use]
    pub fn parse(value: Option<&str>) -> Self {
        let value = value.unwrap_or("auto").trim().to_lowercase();
        if is_off(&value) {
            return Self::Off;
        }
        if REQUIRED.contains(&value.as_str()) {
            Self::Required
        } else {
            Self::Auto
        }
    }

    /// The mode this process was started in.
    #[must_use]
    pub fn from_env() -> Self {
        Self::resolve(&Env::process())
    }

    /// The same, from configuration that was collected rather than read.
    #[must_use]
    pub fn resolve(env: &Env) -> Self {
        Self::parse(env.get("FORMAL_SANDBOX"))
    }
}

/// A command, confined or knowingly not.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Wrapped {
    /// What to actually run.
    pub argv: Vec<OsString>,
}

/// How Lean is confined, and everything the confinement needs to name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Sandbox {
    mode: Mode,
    confiner: Option<Confiner>,
    home: PathBuf,
    elan_home: PathBuf,
    lean_project_dir: PathBuf,
}

impl Sandbox {
    /// The sandbox this process would use.
    #[must_use]
    pub fn from_env(paths: &Paths, toolchain: &Toolchain) -> Self {
        Self::resolve(&Env::process(), paths, toolchain)
    }

    /// The same, from configuration that was collected rather than read.
    #[must_use]
    pub fn resolve(env: &Env, paths: &Paths, toolchain: &Toolchain) -> Self {
        Self::new(Mode::resolve(env), Confiner::find(env), paths, toolchain)
    }

    /// The same, for a stated mode and a stated confiner.
    #[must_use]
    pub fn new(
        mode: Mode,
        confiner: Option<Confiner>,
        paths: &Paths,
        toolchain: &Toolchain,
    ) -> Self {
        Self {
            mode,
            confiner,
            home: resolved(&home_dir()),
            elan_home: resolved(&toolchain.elan_home),
            lean_project_dir: paths.lean_project_dir.clone(),
        }
    }

    /// How to describe the confinement in `formal status`.
    #[must_use]
    pub fn describe(&self) -> String {
        match (self.mode, &self.confiner) {
            (Mode::Off, _) => "off (FORMAL_SANDBOX)".to_string(),
            (_, None) => "unavailable — install bubblewrap".to_string(),
            (_, Some(Confiner::Bwrap(_))) => "bubblewrap".to_string(),
            (_, Some(Confiner::Seatbelt)) => "sandbox-exec".to_string(),
        }
    }

    /// Whether the sandbox was turned off on purpose.
    #[must_use]
    pub fn turned_off(&self) -> bool {
        self.mode == Mode::Off
    }

    /// Why Lean runs outside the sandbox, or nothing when it runs inside.
    #[must_use]
    pub fn unconfined(&self) -> Option<&'static str> {
        match (self.mode, &self.confiner) {
            (Mode::Off, _) => Some("Lean ran outside the sandbox, which FORMAL_SANDBOX turns off."),
            (Mode::Auto, None) => Some(
                "Lean ran outside the sandbox, because no sandbox can run here. FORMAL_SANDBOX=bwrap, \
                 or sandbox-exec on macOS, refuses such a run.",
            ),
            _ => None,
        }
    }

    /// Wrap `cmd` in the confiner, or hand it back when sandboxing is unavailable.
    ///
    /// # Errors
    ///
    /// [`NotConfined`] when the mode requires a confiner and there is none, or when the filter
    /// cannot be written. Auto mode runs without a confiner, and [`Sandbox::unconfined`] says why.
    pub fn wrap<S: AsRef<std::ffi::OsStr>>(&self, cmd: &[S]) -> Result<Wrapped, NotConfined> {
        let project = &self.lean_project_dir;
        self.confine(cmd, &[(Access::Read, project)])
    }

    pub(crate) fn wrap_build<S: AsRef<std::ffi::OsStr>>(
        &self,
        cmd: &[S],
        modules: &Path,
        dir: &Path,
    ) -> Result<Wrapped, NotConfined> {
        self.confine(cmd, &[(Access::Read, modules), (Access::Write, dir)])
    }

    pub(crate) fn wrap_program<S: AsRef<std::ffi::OsStr>>(
        &self,
        cmd: &[S],
        dir: &Path,
    ) -> Result<Wrapped, NotConfined> {
        self.confine(cmd, &[(Access::Read, dir)])
    }

    pub(crate) fn wrap_kernel(
        &self,
        kernel: &Path,
        export: &Path,
        dir: &Path,
    ) -> Result<Wrapped, NotConfined> {
        self.confine(
            &[kernel, export],
            &[(Access::Read, kernel), (Access::Read, dir)],
        )
    }

    pub(crate) fn wrap_code<S: AsRef<std::ffi::OsStr>>(
        &self,
        cmd: &[S],
        inputs: &Path,
        dir: &Path,
    ) -> Result<Wrapped, CodeError> {
        if self.mode != Mode::Off {
            if self.confiner.is_none() {
                return Err(CodeError::NoSandbox);
            }
            if let Some(hidden) = self.hidden_in(dir) {
                return Err(CodeError::Exposes {
                    dir: dir.to_path_buf(),
                    hidden,
                });
            }
        }
        self.confine(cmd, &[(Access::Read, inputs), (Access::Read, dir)])
            .map_err(CodeError::Unconfined)
    }

    fn hidden_in(&self, dir: &Path) -> Option<PathBuf> {
        let dir = resolved(dir);
        let masked: &[&str] = match self.confiner {
            Some(Confiner::Seatbelt) => &SEATBELT_HIDDEN,
            _ => &BWRAP_HIDDEN,
        };
        std::iter::once(self.home.clone())
            .chain(masked.iter().map(PathBuf::from))
            .find(|hidden| resolved(hidden).starts_with(&dir))
    }

    fn confine<S: AsRef<std::ffi::OsStr>>(
        &self,
        cmd: &[S],
        binds: &[(Access, &Path)],
    ) -> Result<Wrapped, NotConfined> {
        let argv: Vec<OsString> = cmd
            .iter()
            .map(|part| part.as_ref().to_os_string())
            .collect();
        if self.mode == Mode::Off {
            return Ok(Wrapped { argv });
        }
        let wrapped = match &self.confiner {
            Some(Confiner::Bwrap(bwrap)) => self.bwrap(bwrap, binds)?,
            Some(Confiner::Seatbelt) => self.seatbelt(binds),
            None if self.mode == Mode::Required => return Err(NotConfined::NotInstalled),
            None => return Ok(Wrapped { argv }),
        };
        Ok(Wrapped {
            argv: wrapped.into_iter().chain(argv).collect(),
        })
    }

    fn bwrap(&self, bwrap: &Path, binds: &[(Access, &Path)]) -> Result<Vec<OsString>, NotConfined> {
        let mut wrapped = filtered(bwrap)?;
        let mut push = |args: &[&dyn AsRef<Path>]| {
            wrapped.extend(args.iter().map(|a| a.as_ref().as_os_str().into()));
        };
        push(&[&"--ro-bind", &"/", &"/"]);
        push(&[&"--dev", &"/dev"]);
        push(&[&"--proc", &"/proc"]);
        push(&[&"--tmpfs", &"/tmp"]);
        // The home tmpfs comes before the project bind, so a project inside the
        // home directory is masked and then restored rather than the other way round.
        push(&[&"--tmpfs", &"/run"]);
        push(&[&"--ro-bind-try", &NIX_SYSTEM, &NIX_SYSTEM]);
        push(&[&"--tmpfs", &self.home]);
        push(&[&"--ro-bind-try", &self.elan_home, &self.elan_home]);
        for (access, path) in binds {
            let bind = match access {
                Access::Read => "--ro-bind",
                Access::Write => "--bind",
            };
            push(&[&bind, path, path]);
        }
        if let Some((_, start)) = binds.last() {
            push(&[&"--chdir", start]);
        }
        for flag in [
            "--unshare-net",
            "--unshare-pid",
            "--unshare-ipc",
            "--unshare-uts",
            "--new-session",
            "--die-with-parent",
            "--cap-drop",
            "ALL",
            "--",
        ] {
            wrapped.push(flag.into());
        }
        Ok(wrapped)
    }

    fn seatbelt(&self, binds: &[(Access, &Path)]) -> Vec<OsString> {
        let mut params: Vec<PathBuf> = Vec::new();
        let mut param = |path: &Path| {
            let index = params
                .iter()
                .position(|known| known == path)
                .unwrap_or_else(|| {
                    params.push(path.to_path_buf());
                    params.len() - 1
                });
            format!("(param \"P{index}\")")
        };
        let hidden: Vec<String> = std::iter::once(param(&self.home))
            .chain(SEATBELT_HIDDEN.iter().map(|dir| format!("\"{dir}\"")))
            .map(|path| format!("(subpath {path})"))
            .collect();
        let restored = std::iter::once((Access::Read, self.elan_home.clone()));
        let binds = binds.iter().map(|(access, path)| (*access, resolved(path)));
        let mut readable = Vec::new();
        let mut writable = Vec::new();
        let mut ancestors = Vec::new();
        for (access, path) in restored.chain(binds) {
            let subpath = format!("(subpath {})", param(&path));
            readable.push(subpath.clone());
            if let Access::Write = access {
                writable.push(subpath);
            }
            for ancestor in path.ancestors().skip(1) {
                let literal = format!("(literal {})", param(ancestor));
                if !ancestors.contains(&literal) {
                    ancestors.push(literal);
                }
            }
        }
        let mut profile = vec![
            "(version 1)".to_string(),
            "(allow default)".to_string(),
            "(deny network*)".to_string(),
            "(deny mach-lookup)".to_string(),
            "(deny signal)".to_string(),
            "(allow signal (target same-sandbox))".to_string(),
            "(deny process-info*)".to_string(),
            "(allow process-info* (target same-sandbox))".to_string(),
            "(deny ipc-posix* ipc-sysv*)".to_string(),
            "(deny file-write*)".to_string(),
            "(allow file-write-data (literal \"/dev/null\"))".to_string(),
            format!("(deny file-read* {})", hidden.join(" ")),
            format!("(allow file-read-metadata {})", ancestors.join(" ")),
            format!("(allow file-read* {})", readable.join(" ")),
        ];
        if !writable.is_empty() {
            profile.push(format!("(allow file-write* {})", writable.join(" ")));
        }
        let mut wrapped: Vec<OsString> =
            vec![SANDBOX_EXEC.into(), "-p".into(), profile.join("\n").into()];
        for (index, path) in params.iter().enumerate() {
            let mut define = OsString::from(format!("P{index}="));
            define.push(path);
            wrapped.extend(["-D".into(), define]);
        }
        wrapped
    }
}

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
fn filtered(bwrap: &Path) -> Result<Vec<OsString>, NotConfined> {
    let filter = crate::filter::path().map_err(|error| NotConfined::NoFilter(error.to_string()))?;
    Ok(vec![
        "/bin/sh".into(),
        "-c".into(),
        "exec 3<\"$0\"; exec \"$@\"".into(),
        filter.into(),
        bwrap.into(),
        "--seccomp".into(),
        "3".into(),
    ])
}

#[cfg(not(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "aarch64")
)))]
fn filtered(bwrap: &Path) -> Result<Vec<OsString>, NotConfined> {
    Ok(vec![bwrap.into()])
}

fn seatbelt_runs() -> bool {
    std::process::Command::new(SANDBOX_EXEC)
        .args(["-p", "(version 1)(allow default)", "/usr/bin/true"])
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .is_ok_and(|status| status.success())
}

#[cfg(test)]
mod tests {
    use std::ffi::OsStr;

    use super::*;

    const CMD: [&str; 3] = ["lean", "--json", "/lean_project/Verify/tmp_x.lean"];

    fn sandbox(mode: Mode, bwrap: Option<&str>) -> Sandbox {
        let paths = Paths::under(PathBuf::from("/srv/formal"));
        let toolchain = Toolchain::new(PathBuf::from("/srv/elan"), &OsString::from("/usr/bin"));
        Sandbox::new(
            mode,
            bwrap.map(|path| Confiner::Bwrap(PathBuf::from(path))),
            &paths,
            &toolchain,
        )
    }

    fn wrapped() -> Vec<OsString> {
        sandbox(Mode::Auto, Some("/usr/bin/bwrap"))
            .wrap(&CMD)
            .expect("bubblewrap is available")
            .argv
    }

    fn contains(argv: &[OsString], run: &[&str]) -> bool {
        argv.windows(run.len())
            .any(|window| window.iter().eq(run.iter().map(OsStr::new)))
    }

    #[test]
    fn every_spelling_of_off_means_off() {
        for value in ["off", "none", "0", "false", "OFF", " off "] {
            assert_eq!(Mode::parse(Some(value)), Mode::Off, "{value}");
        }
    }

    #[test]
    fn naming_either_confiner_requires_one() {
        for value in ["bwrap", "sandbox-exec", "BWRAP"] {
            assert_eq!(Mode::parse(Some(value)), Mode::Required, "{value}");
        }
    }

    #[test]
    fn the_default_is_auto() {
        assert_eq!(Mode::parse(None), Mode::Auto);
        assert_eq!(Mode::parse(Some("auto")), Mode::Auto);
    }

    #[test]
    fn a_command_for_the_code_needs_a_sandbox_and_a_directory_that_holds_nothing_hidden() {
        let ask = |mode, bwrap, dir: &str| {
            sandbox(mode, bwrap).wrap_code(&CMD, Path::new("/tmp/inputs"), Path::new(dir))
        };
        let bwrap = Some("/usr/bin/bwrap");
        assert!(matches!(
            ask(Mode::Auto, None, "/srv/code"),
            Err(CodeError::NoSandbox)
        ));
        let home = home_dir();
        let homes = home.parent().expect("a home has a parent");
        for dir in ["/", "/tmp", "/run", "/proc"]
            .map(Path::new)
            .into_iter()
            .chain([home.as_path(), homes])
        {
            let dir = dir.to_string_lossy();
            assert!(
                matches!(ask(Mode::Auto, bwrap, &dir), Err(CodeError::Exposes { .. })),
                "{dir}"
            );
            assert!(ask(Mode::Off, bwrap, &dir).is_ok(), "{dir}");
        }
        for dir in ["/srv/code", "/tmp/code"] {
            assert!(ask(Mode::Auto, bwrap, dir).is_ok(), "{dir}");
        }
    }

    #[test]
    fn disabled_returns_the_command_unchanged() {
        let result = sandbox(Mode::Off, Some("/usr/bin/bwrap"))
            .wrap(&CMD)
            .expect("off never fails");
        assert_eq!(result.argv, CMD.map(OsString::from));
    }

    #[test]
    fn auto_without_bwrap_runs_unwrapped_and_says_so() {
        let result = sandbox(Mode::Auto, None)
            .wrap(&CMD)
            .expect("auto tolerates the absence");
        assert_eq!(result.argv, CMD.map(OsString::from));
    }

    #[test]
    fn a_confined_run_has_nothing_to_report() {
        assert_eq!(
            sandbox(Mode::Auto, Some("/usr/bin/bwrap")).unconfined(),
            None
        );
        assert_eq!(
            sandbox(Mode::Required, Some("/usr/bin/bwrap")).unconfined(),
            None
        );
    }

    #[test]
    fn a_run_without_a_confiner_says_how_to_refuse_it() {
        assert_eq!(
            sandbox(Mode::Auto, None).unconfined(),
            Some(
                "Lean ran outside the sandbox, because no sandbox can run here. FORMAL_SANDBOX=bwrap, \
                 or sandbox-exec on macOS, refuses such a run."
            )
        );
    }

    #[test]
    fn a_sandbox_turned_off_says_so() {
        assert_eq!(
            sandbox(Mode::Off, Some("/usr/bin/bwrap")).unconfined(),
            Some("Lean ran outside the sandbox, which FORMAL_SANDBOX turns off.")
        );
    }

    #[test]
    fn asking_for_bwrap_by_name_without_bwrap_is_refused() {
        let error = sandbox(Mode::Required, None)
            .wrap(&CMD)
            .expect_err("it is refused");
        assert!(error.to_string().contains("not installed"), "{error}");
    }

    #[test]
    fn the_command_is_preserved_after_the_separator() {
        let argv = wrapped();
        let separator = argv
            .iter()
            .position(|part| part == "--")
            .expect("a separator");
        assert_eq!(argv[separator + 1..], CMD.map(OsString::from));
    }

    #[test]
    fn network_and_namespaces_are_unshared() {
        let argv = wrapped();
        for flag in [
            "--unshare-net",
            "--unshare-pid",
            "--unshare-ipc",
            "--unshare-uts",
        ] {
            assert!(argv.iter().any(|part| part == flag), "{flag}");
        }
    }

    #[test]
    fn it_dies_with_its_parent_and_detaches_the_terminal() {
        let argv = wrapped();
        for flag in ["--die-with-parent", "--new-session"] {
            assert!(argv.iter().any(|part| part == flag), "{flag}");
        }
    }

    #[test]
    fn root_is_bound_read_only_and_home_is_masked() {
        let argv = wrapped();
        assert!(contains(&argv, &["--ro-bind", "/", "/"]));
        assert!(contains(&argv, &["--tmpfs", "/run"]));
        assert!(contains(
            &argv,
            &["--tmpfs", &resolved(&home_dir()).to_string_lossy()]
        ));
    }

    #[test]
    fn the_lean_project_is_read_only() {
        let argv = wrapped();
        assert!(contains(
            &argv,
            &[
                "--ro-bind",
                "/srv/formal/lean_project",
                "/srv/formal/lean_project"
            ]
        ));
        assert!(!argv.iter().any(|part| part == "--bind"));
    }

    #[test]
    fn home_is_masked_before_the_lean_project_is_restored() {
        let paths = Paths::under(home_dir().join("formal"));
        let toolchain = Toolchain::new(PathBuf::from("/srv/elan"), &OsString::from("/usr/bin"));
        let argv = Sandbox::new(
            Mode::Auto,
            Some(Confiner::Bwrap(PathBuf::from("/usr/bin/bwrap"))),
            &paths,
            &toolchain,
        )
        .wrap(&CMD)
        .expect("bubblewrap is available")
        .argv;
        let masked = argv
            .iter()
            .position(|part| part == resolved(&home_dir()).as_os_str())
            .expect("the home tmpfs");
        let restored = argv
            .iter()
            .position(|part| part == paths.lean_project_dir.as_os_str())
            .expect("the project bind");
        assert!(masked < restored);
    }

    #[test]
    fn bubblewrap_binds_the_project_where_lean_is_told_it_is() {
        let root = tempfile::tempdir().expect("a temporary directory");
        std::fs::create_dir_all(root.path().join("up/formal/lean_project")).expect("writable");
        let paths = Paths::under(root.path().join("up/../up/formal"));
        let toolchain = Toolchain::new(PathBuf::from("/srv/elan"), &OsString::from("/usr/bin"));
        let bwrap = Confiner::Bwrap(PathBuf::from("/usr/bin/bwrap"));
        let argv = Sandbox::new(Mode::Auto, Some(bwrap), &paths, &toolchain)
            .wrap(&CMD)
            .expect("bubblewrap is available")
            .argv;
        let project = paths.lean_project_dir.to_string_lossy();
        assert!(
            contains(&argv, &["--ro-bind", &project, &project]),
            "{argv:?}"
        );
        assert!(contains(&argv, &["--chdir", &project]), "{argv:?}");
    }

    #[test]
    fn describe_names_the_reason_there_is_no_sandbox() {
        assert_eq!(
            sandbox(Mode::Off, Some("/usr/bin/bwrap")).describe(),
            "off (FORMAL_SANDBOX)"
        );
        assert_eq!(
            sandbox(Mode::Auto, None).describe(),
            "unavailable — install bubblewrap"
        );
        assert_eq!(
            sandbox(Mode::Auto, Some("/usr/bin/bwrap")).describe(),
            "bubblewrap"
        );
    }

    fn seatbelt(paths: &Paths) -> Sandbox {
        let toolchain = Toolchain::new(PathBuf::from("/srv/elan"), &OsString::from("/usr/bin"));
        Sandbox::new(Mode::Required, Some(Confiner::Seatbelt), paths, &toolchain)
    }

    fn profile_and_params(argv: &[OsString]) -> (String, Vec<(String, String)>) {
        assert_eq!(argv[0], SANDBOX_EXEC);
        assert_eq!(argv[1], "-p");
        let profile = argv[2].to_string_lossy().into_owned();
        let mut params = Vec::new();
        let mut rest = argv[3..].iter();
        while rest.as_slice().first().is_some_and(|part| part == "-D") {
            rest.next();
            let define = rest
                .next()
                .expect("a definition")
                .to_string_lossy()
                .into_owned();
            let (name, value) = define.split_once('=').expect("name=value");
            params.push((name.to_string(), value.to_string()));
        }
        assert_eq!(rest.as_slice(), CMD.map(OsString::from));
        (profile, params)
    }

    fn param(params: &[(String, String)], value: &str) -> String {
        let (name, _) = params
            .iter()
            .find(|(_, path)| path == value)
            .unwrap_or_else(|| panic!("no parameter for {value}: {params:?}"));
        format!("(param \"{name}\")")
    }

    fn rule<'a>(profile: &'a str, start: &str) -> &'a str {
        profile
            .lines()
            .find(|line| line.starts_with(start))
            .unwrap_or_else(|| panic!("no rule {start}: {profile}"))
    }

    #[test]
    fn seatbelt_denies_the_network_services_signals_and_writes() {
        let paths = Paths::under(PathBuf::from("/srv/formal"));
        let argv = seatbelt(&paths)
            .wrap(&CMD)
            .expect("sandbox-exec is available")
            .argv;
        let (profile, _) = profile_and_params(&argv);
        let lines: Vec<&str> = profile.lines().collect();
        assert_eq!(lines[..2], ["(version 1)", "(allow default)"]);
        for denied in [
            "(deny network*)",
            "(deny mach-lookup)",
            "(deny signal)",
            "(deny process-info*)",
            "(deny ipc-posix* ipc-sysv*)",
            "(deny file-write*)",
        ] {
            assert!(lines.contains(&denied), "{denied}: {profile}");
        }
        assert!(!profile.contains("(allow file-write* "), "{profile}");
    }

    #[test]
    fn seatbelt_hides_home_and_temporary_files_then_restores_the_project() {
        let paths = Paths::under(resolved(&home_dir()).join("formal"));
        let argv = seatbelt(&paths)
            .wrap(&CMD)
            .expect("sandbox-exec is available")
            .argv;
        let (profile, params) = profile_and_params(&argv);
        let home = param(&params, &resolved(&home_dir()).to_string_lossy());
        let hidden = rule(&profile, "(deny file-read* ");
        for dir in [
            format!("(subpath {home})"),
            "(subpath \"/private/tmp\")".into(),
        ] {
            assert!(hidden.contains(&dir), "{dir}: {hidden}");
        }
        let project = param(&params, &paths.lean_project_dir.to_string_lossy());
        let elan = param(&params, "/srv/elan");
        let readable = rule(&profile, "(allow file-read* ");
        for restored in [&project, &elan] {
            assert!(
                readable.contains(&format!("(subpath {restored})")),
                "{readable}"
            );
        }
        let lines: Vec<&str> = profile.lines().collect();
        let position = |line: &str| lines.iter().position(|l| *l == line);
        assert!(position(hidden) < position(readable));
        let walked = rule(&profile, "(allow file-read-metadata ");
        let formal = paths.formal_home.to_string_lossy();
        let formal = param(&params, &formal);
        assert!(walked.contains(&format!("(literal {formal})")), "{walked}");
        assert!(walked.contains(&format!("(literal {home})")), "{walked}");
    }

    #[test]
    fn seatbelt_lets_a_build_write_its_own_folder_only() {
        let paths = Paths::under(PathBuf::from("/srv/formal"));
        let (modules, dir) = (Path::new("/srv/modules"), Path::new("/srv/build"));
        let argv = seatbelt(&paths)
            .wrap_build(&CMD, modules, dir)
            .expect("sandbox-exec is available")
            .argv;
        let (profile, params) = profile_and_params(&argv);
        let written = rule(&profile, "(allow file-write* ");
        assert_eq!(
            written,
            format!(
                "(allow file-write* (subpath {}))",
                param(&params, "/srv/build")
            )
        );
        let readable = rule(&profile, "(allow file-read* ");
        assert!(
            readable.contains(&param(&params, "/srv/modules")),
            "{readable}"
        );
    }

    #[test]
    fn seatbelt_allows_the_real_path_of_a_project_reached_through_dot_dot() {
        let root = tempfile::tempdir().expect("a temporary directory");
        let real = resolved(root.path());
        std::fs::create_dir_all(real.join("up/formal/lean_project")).expect("writable");
        let paths = Paths::under(real.join("up/../up/formal"));
        let argv = seatbelt(&paths)
            .wrap(&CMD)
            .expect("sandbox-exec is available")
            .argv;
        let (profile, params) = profile_and_params(&argv);
        let project = param(
            &params,
            &real.join("up/formal/lean_project").to_string_lossy(),
        );
        let readable = rule(&profile, "(allow file-read* ");
        assert!(
            readable.contains(&format!("(subpath {project})")),
            "{readable}"
        );
        let walked = rule(&profile, "(allow file-read-metadata ");
        let up = param(&params, &real.join("up").to_string_lossy());
        assert!(walked.contains(&format!("(literal {up})")), "{walked}");
    }

    #[test]
    fn seatbelt_is_described_by_name() {
        let paths = Paths::under(PathBuf::from("/srv/formal"));
        assert_eq!(seatbelt(&paths).describe(), "sandbox-exec");
    }
}
