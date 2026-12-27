//! Doppio, an optional kernel whose own machine code comes with a Lean proof.

use std::{
    collections::BTreeMap,
    path::{
        Path,
        PathBuf,
    },
    sync::OnceLock,
    time::Duration,
};

use formal_core::proof_cache::sha256_hex_of;

use super::{
    Runner,
    process::{
        Captured,
        run_command,
    },
    scratch,
    verdict::RunError,
};
use crate::{
    env::Env,
    logger::{
        Tag,
        log,
    },
    paths::resolved,
};

/// The digest of the only file that the theorem `Doppio.sound` is about.
pub const DOPPIO_DIGEST: &str = "ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa";

const VARIABLE: &str = "FORMAL_DOPPIO";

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

/// The Doppio that `FORMAL_DOPPIO` names.
#[derive(Debug)]
pub struct Doppio {
    path: PathBuf,
    problem: OnceLock<Option<String>>,
}

impl Doppio {
    /// The Doppio that the configuration names, or nothing when it names none.
    #[must_use]
    pub fn resolve(env: &Env) -> Option<Self> {
        env.get(VARIABLE).map(|path| Self {
            path: resolved(Path::new(path)),
            problem: OnceLock::new(),
        })
    }

    /// Why this file cannot be used, or nothing when it is the one the theorem is about.
    pub fn problem(&self) -> Option<&str> {
        self.problem
            .get_or_init(|| match std::fs::read(&self.path) {
                Err(e) => Some(format!("{VARIABLE} names {}: {e}", self.path.display())),
                Ok(bytes) => (sha256_hex_of(&bytes) != DOPPIO_DIGEST).then(|| {
                    format!(
                        "{VARIABLE} names {}, which is not the file its theorem is about (SHA-256 \
                         {DOPPIO_DIGEST})",
                        self.path.display()
                    )
                }),
            })
            .as_deref()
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
            return Answer::Undecided(problem.to_string());
        }
        self.try_doppio(doppio, export, timeout)
            .unwrap_or_else(|e| Answer::Undecided(e.to_string()))
    }

    fn try_doppio(
        &self,
        doppio: &Doppio,
        export: &str,
        timeout: Duration,
    ) -> Result<Answer, RunError> {
        let dir = self.paths.verify_dir();
        let told = scratch(&dir, ".ndjson", export)?;
        let wrapped = self.sandbox.wrap_tool(
            &[doppio.path.as_os_str(), told.path().as_os_str()],
            &doppio.path,
            &dir,
        )?;
        self.note_unconfined();
        let ran = run_command(&wrapped.argv, &dir, &BTreeMap::new(), timeout)?;
        Ok(answer(&ran, timeout))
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
        let named = |path: &Path| {
            Doppio::resolve(&Env::from_pairs([(VARIABLE, path.to_string_lossy())]))
                .expect("the variable names a file")
        };
        let runner = Runner::resolve(&Env::default());
        let said = |doppio: &Doppio| match runner.doppio_answer(doppio, "", TIMEOUT) {
            Answer::Undecided(reason) => reason,
            other => panic!("{other:?}"),
        };
        assert!(said(&named(&path)).contains("not the file its theorem is about"));
        assert!(said(&named(&dir.path().join("none"))).contains("none: "));
        assert!(Doppio::resolve(&Env::default()).is_none());
    }
}
