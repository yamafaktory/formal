//! What a checker asks of Lean.

use std::time::Duration;

use formal_core::lean_text::imports;
use formal_lean::{
    run::Captured,
    verifier::{
        BatchEntry,
        LeanResult,
        as_auto_tactic_attempt,
    },
};

const COMES_WITH_MATHLIB: [&str; 5] = ["Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets"];

/// What actually runs Lean.
///
/// A trait so the policy above can be tested without one. Python reached for
/// module-level functions and its tests patched them; the seam is the same, it is
/// just written down.
pub trait Verifier: Sync {
    /// Check one proof.
    fn verify(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult;

    /// Check one proof, and give up when `stop` says so.
    fn verify_until(
        &self,
        lean_code: &str,
        timeout: Option<Duration>,
        _stop: &dyn Fn() -> bool,
    ) -> LeanResult {
        self.verify(lean_code, timeout)
    }

    /// Check one proof that someone sent, keeping what [`Verifier::recheck`] needs.
    fn check(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        self.verify(lean_code, timeout)
    }

    /// Ask Lean about an unfinished file. What it accepts is not verified.
    fn draft(&self, lean_code: &str) -> LeanResult {
        self.verify(lean_code, None)
    }

    /// Check several in one invocation, or report that it could not be attributed.
    fn verify_batch(
        &self,
        entries: &mut [BatchEntry],
        timeout: Option<Duration>,
    ) -> Option<Vec<(String, LeanResult)>>;

    /// The first module `lean_code` imports that comes with Mathlib, when Mathlib is not installed.
    fn missing_import(&self, _lean_code: &str) -> Option<String> {
        None
    }

    /// How many checks that do not depend on each other run at once.
    fn lanes(&self) -> usize {
        1
    }

    /// How long a check may take when it names no time of its own.
    fn limit(&self) -> Duration {
        Duration::ZERO
    }

    /// What the native program `program` prints for `input`, or nothing when there is no native
    /// program. Once `stop` holds, the compile and the run end.
    fn compute(
        &self,
        _program: &str,
        _input: &str,
        _timeout: Duration,
        _stop: &dyn Fn() -> bool,
    ) -> Option<Captured> {
        None
    }

    /// Compile the native program `program` now, so that a later `compute` finds it compiled.
    /// Once `stop` holds, the compile ends and leaves nothing behind.
    fn prepare(&self, _program: &str, _timeout: Duration, _stop: &dyn Fn() -> bool) {}

    /// The proof with the tactic chain in place of its own, or nothing if that would mean guessing.
    fn auto_tactic_attempt(&self, lean_code: &str) -> Option<String> {
        as_auto_tactic_attempt(lean_code)
    }

    /// The verdict on `lean_code` once a Lean that runs none of its code has checked a pass
    /// again, reading `spec` first: the text before the proof, and the properties it is for.
    fn recheck(
        &self,
        result: LeanResult,
        lean_code: &str,
        spec: Option<(&str, &[&str])>,
        timeout: Option<Duration>,
    ) -> LeanResult;

    /// The verdicts on one batch once a Lean that runs none of its code has checked each pass
    /// again.
    fn recheck_batch(
        &self,
        results: Vec<(String, LeanResult)>,
        timeout: Option<Duration>,
    ) -> Vec<(String, LeanResult)>;
}

impl Verifier for formal_lean::run::Runner {
    fn verify(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        Self::verify(self, lean_code, timeout)
    }

    fn verify_until(
        &self,
        lean_code: &str,
        timeout: Option<Duration>,
        stop: &dyn Fn() -> bool,
    ) -> LeanResult {
        Self::verify_until(self, lean_code, timeout, stop)
    }

    fn check(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        Self::check(self, lean_code, timeout)
    }

    fn draft(&self, lean_code: &str) -> LeanResult {
        Self::draft(self, lean_code)
    }

    fn verify_batch(
        &self,
        entries: &mut [BatchEntry],
        timeout: Option<Duration>,
    ) -> Option<Vec<(String, LeanResult)>> {
        Self::verify_batch(self, entries, timeout)
    }

    fn compute(
        &self,
        program: &str,
        input: &str,
        timeout: Duration,
        stop: &dyn Fn() -> bool,
    ) -> Option<Captured> {
        Self::compute(self, program, input, timeout, stop)
    }

    fn prepare(&self, program: &str, timeout: Duration, stop: &dyn Fn() -> bool) {
        Self::prepare(self, program, timeout, stop);
    }

    fn recheck(
        &self,
        result: LeanResult,
        _lean_code: &str,
        spec: Option<(&str, &[&str])>,
        timeout: Option<Duration>,
    ) -> LeanResult {
        Self::recheck(self, result, spec, timeout)
    }

    fn recheck_batch(
        &self,
        results: Vec<(String, LeanResult)>,
        timeout: Option<Duration>,
    ) -> Vec<(String, LeanResult)> {
        Self::recheck_batch(self, results, timeout)
    }

    fn missing_import(&self, lean_code: &str) -> Option<String> {
        if !self.paths().core_only() {
            return None;
        }
        imports(lean_code)
            .into_iter()
            .map(|import| import.module)
            .find(|module| {
                let root = module.split('.').next().unwrap_or_default();
                COMES_WITH_MATHLIB.contains(&root)
            })
    }

    fn lanes(&self) -> usize {
        Self::lanes(self)
    }

    fn limit(&self) -> Duration {
        self.timeout()
    }
}
