//! Check caller-supplied Lean proofs.
//!
//! Syntax screening, one batched Lean run, and the recovery chain. An agent that
//! writes its own Lean drives this directly.
//!
//! Two invariants here are not visible from a return value and exist to keep the
//! caller's bill down: a malformed proof must never cost a Mathlib import, and an
//! outcome must never carry the full Lean output.

mod batch;
mod compose;
mod learn;
mod machine;
mod outcome;
mod recover;
mod verifier;

use std::{
    collections::HashMap,
    sync::{
        Mutex,
        atomic::AtomicBool,
    },
};

use formal_core::hints::Table;
use formal_lean::verifier::LeanResult;
use learn::Assumed;
pub use learn::learned_together;
pub(crate) use learn::{
    learned_names,
    still_held,
};
pub(crate) use machine::FINITE_SIZES;
pub use machine::{
    MEMORY_GOALS,
    Together,
    inductive_together,
};
pub(crate) use outcome::answered;
pub use outcome::{
    Outcome,
    Settled,
    Status,
    Submission,
    can_cache,
    fmt_elapsed,
    same_failure,
};
pub use recover::AUTO_TACTIC_TIMEOUT;
pub use verifier::Verifier;

/// The policy around a Lean run: what to screen, what to batch, what to retry.
#[derive(Debug)]
pub struct Checker<'a, V: Verifier> {
    verifier: &'a V,
    table: &'a Table,
    assumed: Mutex<HashMap<String, Assumed>>,
    stopped: AtomicBool,
    widened: AtomicBool,
    kept_runs: Mutex<HashMap<String, LeanResult>>,
    memory: Mutex<Vec<(u64, usize)>>,
}

impl<'a, V: Verifier> Checker<'a, V> {
    /// A checker over a given verifier and hint table.
    #[must_use]
    pub fn new(verifier: &'a V, table: &'a Table) -> Self {
        Self {
            verifier,
            table,
            assumed: Mutex::default(),
            stopped: AtomicBool::new(false),
            widened: AtomicBool::new(false),
            kept_runs: Mutex::default(),
            memory: Mutex::default(),
        }
    }

    /// The Lean that checks each proof.
    #[must_use]
    pub fn verifier(&self) -> &V {
        self.verifier
    }
}
