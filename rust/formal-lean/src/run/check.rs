//! The first check of a proof, a batch or a draft.

use std::{
    fmt::Write as _,
    time::Duration,
};

use formal_core::lean_text::imports;

use super::{
    Runner,
    process::{
        Captured,
        run_command_until,
    },
    scratch,
    verdict::{
        RunError,
        failed,
        parse_output,
        timed_out,
    },
};
use crate::{
    audit,
    audit::Audit,
    verifier::{
        BatchEntry,
        LeanResult,
        sweep_stale_temps,
    },
    warm::{
        Pools,
        Warmed,
        warm_command,
    },
};

impl Runner {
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

    pub(super) fn lean_on(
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
    use std::ffi::OsString;

    use super::{
        super::testing::runner,
        *,
    };
    use crate::{
        paths::Paths,
        sandbox::Sandbox,
        toolchain::Toolchain,
    };

    mod verifying {
        use std::path::PathBuf;

        use tempfile::TempDir;

        use super::*;
        use crate::sandbox::Mode;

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
