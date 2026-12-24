//! Tests for the checker — the core an agent drives directly.
//!
//! Two invariants matter here beyond correctness: a malformed proof must never
//! cost a Mathlib import, and an outcome must never carry the full Lean output.
//! Both exist to keep the caller's token bill down, and neither is visible from
//! the return value — so both are asserted on what the verifier was asked, not on
//! what came back.

mod batching;
mod caching;
mod confirming;
mod elapsed;
mod induction;
mod one_proof_of_several_properties;
mod outcomes;
mod recheck;
mod recovery;
#[path = "../support/mod.rs"]
mod support;
mod syntax_screening;

use std::time::Duration;

use formal_core::{
    hints::Table,
    lean_spec::LeanSpec,
};
use formal_lean::{
    run::RECHECK_FAILED,
    verifier::{
        BatchEntry,
        LeanError,
        LeanResult,
        Pos,
    },
};
use formal_service::checker::{
    Checker,
    Outcome,
    Status,
    Submission,
    Verifier,
};
use support::Shared;

const PROOF: &str = "import Mathlib\ntheorem t : True := by trivial";

fn table() -> &'static Table {
    Table::shipped().expect("the shipped table is valid")
}

fn ok() -> LeanResult {
    LeanResult {
        success: true,
        output: "ok".to_string(),
        errors: Vec::new(),
        ..LeanResult::default()
    }
}

fn fail(data: &str, line: u32, col: u32, output: &str) -> LeanResult {
    LeanResult {
        success: false,
        output: output.to_string(),
        errors: vec![LeanError {
            severity: "error".to_string(),
            data: data.to_string(),
            pos: Some(Pos {
                line: Some(line),
                column: Some(col),
            }),
            ..LeanError::default()
        }],
        ..LeanResult::default()
    }
}

fn subs(ids: &[&str]) -> Vec<Submission> {
    ids.iter()
        .map(|id| Submission::new(*id, format!("theorem {id} : True := by trivial")))
        .collect()
}

/// A verifier that answers as told and remembers what it was asked.
#[derive(Default)]
struct Fake {
    single: Option<LeanResult>,
    batch: Option<Vec<(String, LeanResult)>>,
    /// Every proof handed to `verify`, in order.
    verified: Shared<Vec<String>>,
    /// Every set of keys handed to `verify_batch`, in order.
    batched: Shared<Vec<Vec<String>>>,
}

impl Fake {
    fn answering(result: LeanResult) -> Self {
        Self {
            single: Some(result),
            ..Self::default()
        }
    }

    fn batching(pairs: &[(&str, LeanResult)]) -> Self {
        Self {
            batch: Some(
                pairs
                    .iter()
                    .map(|(key, r)| ((*key).to_string(), r.clone()))
                    .collect(),
            ),
            ..Self::default()
        }
    }

    fn verify_calls(&self) -> usize {
        self.verified.lock().len()
    }

    fn batch_calls(&self) -> usize {
        self.batched.lock().len()
    }
}

impl Verifier for Fake {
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

    fn verify(&self, lean_code: &str, _timeout: Option<Duration>) -> LeanResult {
        self.verified.lock().push(lean_code.to_string());
        self.single.clone().unwrap_or_else(ok)
    }

    fn verify_batch(
        &self,
        entries: &mut [BatchEntry],
        _timeout: Option<Duration>,
    ) -> Option<Vec<(String, LeanResult)>> {
        self.batched
            .lock()
            .push(entries.iter().map(|entry| entry.key.clone()).collect());
        self.batch.clone()
    }
}

fn check(fake: &Fake, submissions: &[Submission]) -> Vec<Outcome> {
    Checker::new(fake, table()).check_batch(submissions, None)
}
