//! What the tests of the sessions share.

use std::{
    thread,
    time::{
        Duration,
        Instant,
    },
};

use formal_core::lean_spec::LeanSpec;
use formal_lean::{
    run::{
        Captured,
        TIMED_OUT,
    },
    verifier::LeanResult,
};
use tempfile::TempDir;

use crate::{
    cache::ProofCache,
    checker::Verifier,
};

pub(super) const MACHINE: &str = "namespace M\n\ninductive Action where\n  | up\n\nstructure State where\n  n : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .up => ⟨s.n + 1⟩\n\ndef a (s : State) : Prop := 0 ≤ s.n\n\ndef b (s : State) : Prop := s.n < 5\n\nend M\n";

#[derive(Default)]
pub(super) struct Failing {
    pub(super) asked: std::sync::atomic::AtomicUsize,
    pub(super) running: std::sync::atomic::AtomicUsize,
    pub(super) met: std::sync::atomic::AtomicBool,
    pub(super) proves_alone: bool,
    pub(super) waits: bool,
    pub(super) slow_at_first: bool,
    pub(super) slow_program: Option<String>,
}

impl Verifier for Failing {
    fn verify(&self, _lean_code: &str, _timeout: Option<Duration>) -> LeanResult {
        use std::sync::atomic::Ordering::SeqCst;
        let before = self.asked.fetch_add(1, SeqCst);
        if self.slow_at_first && before < 2 {
            thread::sleep(Duration::from_millis(700));
        }
        if self.waits {
            if self.running.fetch_add(1, SeqCst) > 0 {
                self.met.store(true, SeqCst);
            }
            let started = Instant::now();
            while !self.met.load(SeqCst) && started.elapsed() < Duration::from_millis(50) {
                thread::yield_now();
            }
            self.running.fetch_sub(1, SeqCst);
        }
        if !self.proves_alone {
            return LeanResult::default();
        }
        if before < 2 {
            let started = Instant::now();
            while self.asked.load(SeqCst) < 2 {
                if started.elapsed() > Duration::from_secs(10) {
                    return LeanResult::default();
                }
                thread::yield_now();
            }
            return LeanResult {
                errors: vec![formal_lean::verifier::LeanError {
                    severity: "error".to_string(),
                    data: TIMED_OUT.to_string(),
                    line: None,
                    col: None,
                    pos: None,
                }],
                ..LeanResult::default()
            };
        }
        LeanResult {
            success: true,
            ..LeanResult::default()
        }
    }

    fn lanes(&self) -> usize {
        2
    }

    fn compute(
        &self,
        program: &str,
        _input: &str,
        _timeout: Duration,
        _stop: &dyn Fn() -> bool,
    ) -> Option<Captured> {
        if self.slow_program.as_deref() == Some(program) {
            thread::sleep(Duration::from_millis(300));
        }
        None
    }

    fn verify_batch(
        &self,
        _entries: &mut [formal_lean::verifier::BatchEntry],
        _timeout: Option<Duration>,
    ) -> Option<Vec<(String, LeanResult)>> {
        None
    }

    fn recheck(
        &self,
        result: LeanResult,
        _lean_code: &str,
        _spec: Option<(&str, &[&str])>,
        _timeout: Option<Duration>,
    ) -> LeanResult {
        result
    }

    fn recheck_batch(
        &self,
        results: Vec<(String, LeanResult)>,
        _timeout: Option<Duration>,
    ) -> Vec<(String, LeanResult)> {
        results
    }
}

pub(super) fn machine(dir: &TempDir) -> (LeanSpec, ProofCache) {
    let path = dir.path().join("M.lean");
    std::fs::write(&path, MACHINE).expect("writable");
    let spec = LeanSpec::load(&path.to_string_lossy()).expect("it loads");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    (spec, cache)
}

pub(super) fn table() -> &'static formal_core::hints::Table {
    formal_core::hints::Table::shipped().expect("the shipped table is valid")
}
