//! Doppio, an optional kernel whose own machine code comes with a Lean proof.

use std::{
    path::{
        Path,
        PathBuf,
    },
    time::Duration,
};

use formal_core::proof_cache::sha256_hex_of;

use super::{
    Runner,
    process::Captured,
};
use crate::{
    env::Env,
    logger::{
        Tag,
        log,
    },
    paths::{
        Paths,
        expanduser,
        resolved,
    },
    sandbox::is_off,
};

/// The digest of the only file that the theorem `Doppio.sound` is about.
pub const DOPPIO_DIGEST: &str = "ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa";

/// Where that file is published.
pub const DOPPIO_URL: &str = "https://raw.githubusercontent.com/leanprover/doppio/\
                              519cff12133ef034313107a7b46c8822be52f905/checker/bin/doppio";

/// What Doppio says about an export.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Answer {
    /// It accepts each declaration.
    Accepted,
    /// It refuses a declaration, and never says which one.
    Refused,
    /// It says neither, for this reason.
    Undecided(String),
}

/// A file that should be Doppio.
#[derive(Debug)]
pub struct Doppio {
    path: PathBuf,
}

impl Doppio {
    /// Whether this machine can run Doppio at all.
    pub const RUNS_HERE: bool = cfg!(all(target_os = "linux", target_arch = "x86_64"));

    /// The Doppio in the file at `path`.
    #[must_use]
    pub fn at(path: &Path) -> Self {
        Self {
            path: resolved(path),
        }
    }

    /// The Doppio to use: the file that `FORMAL_DOPPIO` names, or else the one that `formal
    /// setup --doppio` installed. `FORMAL_DOPPIO=off` uses none.
    #[must_use]
    pub fn resolve(env: &Env, paths: &Paths) -> Option<Self> {
        match env.get("FORMAL_DOPPIO") {
            Some(value) if is_off(value) => None,
            Some(path) => Some(Self::at(&expanduser(path))),
            None => Some(paths.doppio())
                .filter(|path| path.is_file())
                .map(|path| Self::at(&path)),
        }
    }

    /// Why this file cannot be used, or nothing when it is the one the theorem is about.
    #[must_use]
    pub fn problem(&self) -> Option<String> {
        let path = self.path.display();
        match std::fs::read(&self.path) {
            Err(e) => Some(format!("{path}: {e}")),
            Ok(bytes) => (sha256_hex_of(&bytes) != DOPPIO_DIGEST).then(|| {
                format!(
                    "{path} is not the file that Doppio's theorem is about, `formal setup --doppio` \
                     installs that one"
                )
            }),
        }
    }
}

fn answer(ran: &Captured, timeout: Duration) -> Answer {
    if ran.timed_out {
        return Answer::Undecided(format!("it took more than {}s", timeout.as_secs()));
    }
    match (ran.code, ran.stdout.trim()) {
        (Some(0), "verdict 0") => Answer::Accepted,
        (Some(1), "verdict 1") => Answer::Refused,
        (code, _) => {
            let said = format!("{}\n{}", ran.stderr, ran.stdout);
            let reason = said
                .lines()
                .find(|line| !line.trim().is_empty())
                .unwrap_or("it printed nothing");
            let status = code.map_or_else(
                || "ended by a signal".to_string(),
                |code| format!("exit status {code}"),
            );
            Answer::Undecided(format!("{reason} ({status})"))
        }
    }
}

impl Runner {
    /// What `doppio` says about `export`, in the sandbox of the other kernels.
    #[must_use]
    pub fn doppio_answer(&self, doppio: &Doppio, export: &str, timeout: Duration) -> Answer {
        if let Some(problem) = doppio.problem() {
            return Answer::Undecided(problem);
        }
        match self.replay(&doppio.path, export, timeout) {
            Ok(ran) => answer(&ran, timeout),
            Err(e) => Answer::Undecided(e.to_string()),
        }
    }

    pub(super) fn note_undecided(&self, reason: &str) {
        let mut undecided = self
            .undecided
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let note =
            format!("Doppio gave no verdict on a proof that the other checks accepted: {reason}");
        if undecided.insert(note.clone()) {
            log(Tag::Lean, &note);
        }
    }

    /// Why Doppio gave no verdict on a proof, once for each reason.
    #[must_use]
    pub fn undecided(&self) -> Vec<String> {
        self.undecided
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .iter()
            .cloned()
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use tempfile::TempDir;

    use super::*;

    const TIMEOUT: Duration = Duration::from_secs(30);

    fn ran(code: i32, stdout: &str, stderr: &str) -> Answer {
        answer(
            &Captured {
                code: Some(code),
                stdout: stdout.to_string(),
                stderr: stderr.to_string(),
                timed_out: false,
            },
            TIMEOUT,
        )
    }

    #[test]
    fn a_verdict_needs_its_exit_status_and_its_printed_line() {
        assert_eq!(ran(0, "verdict 0\n", ""), Answer::Accepted);
        assert_eq!(ran(1, "verdict 1\n", ""), Answer::Refused);
        for (code, stdout, stderr, reason) in [
            (0, "", "", "it printed nothing (exit status 0)"),
            (
                1,
                "",
                "bwrap: execvp doppio",
                "bwrap: execvp doppio (exit status 1)",
            ),
            (2, "verdict 2\n", "", "verdict 2 (exit status 2)"),
            (3, "verdict 3\n", "", "verdict 3 (exit status 3)"),
            (
                125,
                "",
                "doppio: cannot map memory",
                "doppio: cannot map memory (exit status 125)",
            ),
        ] {
            assert_eq!(
                ran(code, stdout, stderr),
                Answer::Undecided(reason.to_string())
            );
        }
    }

    #[test]
    fn a_doppio_out_of_time_gives_no_verdict() {
        let late = Captured {
            code: None,
            stdout: String::new(),
            stderr: String::new(),
            timed_out: true,
        };
        assert_eq!(
            answer(&late, TIMEOUT),
            Answer::Undecided("it took more than 30s".to_string())
        );
    }

    #[test]
    fn a_file_with_another_digest_never_runs() {
        let dir = TempDir::new().expect("a temporary directory");
        let path = dir.path().join("doppio");
        std::fs::write(&path, "#!/bin/sh\necho verdict 0\n").expect("the file is writable");
        let runner = Runner::resolve(&Env::default());
        let said = |path: &Path| match runner.doppio_answer(&Doppio::at(path), "", TIMEOUT) {
            Answer::Undecided(reason) => reason,
            other => panic!("{other:?}"),
        };
        assert!(said(&path).contains("not the file that Doppio's theorem is about"));
        assert!(said(&dir.path().join("none")).contains("none: "));
        let doppio = Doppio::at(&path);
        let before = doppio.problem();
        std::fs::remove_file(&path).expect("the file is there");
        assert_ne!(doppio.problem(), before);
    }

    #[test]
    fn the_variable_wins_over_the_installed_file() {
        let dir = TempDir::new().expect("a temporary directory");
        let paths = Paths::under(resolved(dir.path()));
        let used = |pairs: &[(&str, &str)]| {
            Doppio::resolve(&Env::from_pairs(pairs.iter().copied()), &paths)
                .map(|doppio| doppio.path)
        };
        let named = [("FORMAL_DOPPIO", "/no/doppio")];
        assert_eq!(used(&[]), None);
        assert_eq!(used(&named), Some(PathBuf::from("/no/doppio")));
        std::fs::write(paths.doppio(), "").expect("the file is writable");
        assert_eq!(used(&[]), Some(paths.doppio()));
        assert_eq!(used(&named), Some(PathBuf::from("/no/doppio")));
        assert_eq!(used(&[("FORMAL_DOPPIO", "off")]), None);
    }

    #[test]
    fn the_cache_tells_answers_with_doppio_from_answers_without_it() {
        let named = |doppio: Option<Doppio>| {
            let runner = Runner::from_env().with_doppio(doppio);
            runner.lean_identity()()
        };
        let Some(without) = named(None) else {
            return;
        };
        let with = named(Some(Doppio::at(Path::new("/no/doppio"))));
        assert_ne!(with, Some(without));
    }
}
