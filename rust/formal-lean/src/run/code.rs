//! The command that answers for the code a spec describes.

use std::{
    collections::BTreeMap,
    ffi::OsString,
    path::{
        Path,
        PathBuf,
    },
    time::Duration,
};

use tempfile::Builder;
use thiserror::Error;

use super::{
    Runner,
    process::run_command_until,
};
use crate::sandbox::NotConfined;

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

impl Runner {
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
}
