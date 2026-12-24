//! What Lean says about the spec itself, before any proof.

use std::path::Path;

use formal_core::{
    hints::Table,
    lean_spec::LeanSpec,
    lean_text::key_text,
    proof_cache::sha256_hex,
};
use formal_lean::{
    audit::UNAUDITED,
    run::TIMED_OUT,
    verifier::{
        LeanError,
        LeanResult,
    },
};

use super::compare::CompareError;
use crate::{
    cache::ProofCache,
    checker::Verifier,
};

const LONGEST_REJECTION: usize = 300;

/// The cache key under which formal remembers that Lean accepted the spec `source` on its own.
#[must_use]
pub fn accepted_key(source: &str) -> String {
    sha256_hex(&format!("accepted spec\n{source}"))
}

pub(super) fn lean_answered(alone: &LeanResult) -> bool {
    alone
        .first_error()
        .is_some_and(|error| of_lean(&error.data))
}

pub(super) fn of_lean(error: &str) -> bool {
    error != TIMED_OUT && error != UNAUDITED
}

/// Why `alone`, Lean's verdict on the spec `source` from the file `spec` that reads `text`,
/// leaves nothing to check, or nothing when Lean accepted it.
#[must_use]
pub fn refusal(alone: &LeanResult, source: &str, text: &str, spec: &Path) -> Option<String> {
    if alone.success {
        return None;
    }
    let first = alone.first_error();
    if !lean_answered(alone) {
        let output = alone.output.trim();
        let why = match first {
            Some(error) if output.is_empty() => &error.data,
            _ => output,
        };
        return Some(format!("could not run Lean on the spec: {why}"));
    }
    first.map(|error| rejection(error, source, text, spec))
}

/// Where Lean's `error` lies in the spec `source` from the file `spec` that reads `text`, and
/// what it says.
#[must_use]
pub fn rejection(error: &LeanError, source: &str, text: &str, spec: &Path) -> String {
    let lines = u32::try_from(text.lines().count()).unwrap_or(u32::MAX);
    let place = match error.position() {
        _ if !source.starts_with(text) => format!("{} or a spec it imports", spec.display()),
        (Some(line), Some(col)) if line <= lines => format!("{}:{line}:{col}", spec.display()),
        _ => spec.display().to_string(),
    };
    let what: String = error
        .data
        .split("\n\n")
        .next()
        .unwrap_or_default()
        .chars()
        .take(LONGEST_REJECTION)
        .collect();
    let hint = Table::shipped()
        .ok()
        .and_then(|table| table.spec_hint_for(&error.data))
        .map_or_default(|hint| format!("\nhint: {hint}"));
    format!("Lean rejected the spec: {place}\n{what}{hint}")
}

pub(super) fn accepted<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &LeanSpec,
) -> Result<(), CompareError> {
    let imported = format!("import Mathlib\n{}", spec.source);
    let keys = [
        accepted_key(&spec.key_source()),
        accepted_key(&key_text(&imported)),
    ];
    if keys
        .iter()
        .any(|key| cache.load::<serde_json::Value>(key).is_some())
    {
        return Ok(());
    }
    let alone = verifier.verify(&spec.source, None);
    let rejected = match alone.first_error() {
        _ if alone.success => {
            cache.save(&keys[0], &serde_json::json!({ "accepted": true }));
            return Ok(());
        }
        Some(error) if lean_answered(&alone) => Box::new(error.clone()),
        _ => return Ok(()),
    };
    if verifier.missing_import(&imported).is_some() {
        return Err(CompareError::Rejected(rejected));
    }
    let with_mathlib = verifier.verify(&imported, None);
    if with_mathlib.success {
        cache.save(&keys[1], &serde_json::json!({ "accepted": true }));
    }
    if with_mathlib.success || !lean_answered(&with_mathlib) {
        return Ok(());
    }
    Err(CompareError::Rejected(rejected))
}
