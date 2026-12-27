//! What formal says about one proof.

use std::time::Duration;

use formal_core::proof_cache::is_word_char;
use formal_lean::verifier::{
    LeanResult,
    Proved,
    check_syntax,
};
use serde::Serialize;

use super::{
    Checker,
    verifier::Verifier,
};

/// What a caller is told when Lean gave up rather than disagreed.
const NO_DIAGNOSTIC_HINT: &str = "Lean failed without reporting a position, which usually means it crashed or hit a \
                                  limit rather than rejecting the proof: a blown `maxRecDepth`, `maxHeartbeats`, or \
                                  a tactic that diverged. Reduce what the tactic has to chew on — case-split by hand \
                                  instead of `decide` over a large finite type, and prefer `simp only [...]` with \
                                  named lemmas over bare `simp`. Raising the limit usually moves the failure rather \
                                  than removing it.";

/// How much of Lean's output is worth keeping when it named no position.
const OUTPUT_TAIL_LINES: usize = 12;

/// One Lean theorem to check, identified by a caller-chosen id.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Submission {
    /// What the caller knows this proof as.
    pub id: String,
    /// The proof.
    pub lean_code: String,
}

impl Submission {
    /// A proof to check under an id.
    #[must_use]
    pub fn new(id: impl Into<String>, lean_code: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            lean_code: lean_code.into(),
        }
    }
}

/// Whether a proof was accepted.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Status {
    /// Lean accepted it.
    Verified,
    /// It was rejected, by Lean or before Lean saw it.
    Failed,
}

/// The verdict on one submission.
///
/// Carries the first error and its hint rather than the full Lean output: a
/// Mathlib failure runs to thousands of tokens, and everything past the first
/// error is noise to whoever has to write the next attempt.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Outcome {
    /// The id it was submitted under.
    pub id: String,
    /// Whether it was accepted.
    pub status: Status,
    /// The proof that was accepted, which is not always the one submitted.
    pub lean_code: String,
    /// The first thing Lean objected to.
    pub error: String,
    /// Where it objected.
    pub line: Option<u32>,
    /// Which column.
    pub col: Option<u32>,
    /// What to do about it.
    pub hint: String,
    /// Whether a Lean verdict is what produced this.
    ///
    /// Set where a [`LeanResult`] becomes an outcome and nowhere else, so a
    /// hand-built outcome — the way a stubbed verifier reaches this code — cannot
    /// claim to have been checked.
    pub checked: bool,
    /// Whether the recovery chain, not the caller, produced the accepted proof.
    pub recovered: bool,
    /// The theorems the second check confirmed, when no spec says what the proof is for.
    pub proved: Vec<Proved>,
    /// Whether Doppio was asked about the proof and gave no verdict.
    pub undecided: bool,
}

impl Outcome {
    /// A verdict that named no Lean run.
    #[must_use]
    pub fn rejected(
        id: impl Into<String>,
        lean_code: impl Into<String>,
        error: impl Into<String>,
        hint: &str,
    ) -> Self {
        Self {
            id: id.into(),
            status: Status::Failed,
            lean_code: lean_code.into(),
            error: error.into(),
            line: None,
            col: None,
            hint: hint.to_string(),
            checked: false,
            recovered: false,
            proved: Vec::new(),
            undecided: false,
        }
    }

    /// Whether Lean accepted the proof.
    #[must_use]
    pub fn verified(&self) -> bool {
        self.status == Status::Verified
    }
}

/// Whether a verdict has earned a place in the durable cache.
///
/// The cache outlives the run, so a wrong entry is served as truth indefinitely.
/// A session verdict only has to be right now; this has to be evidenced. A proof that Doppio
/// gave no verdict on stays out, so that the next check asks Doppio again.
#[must_use]
pub fn can_cache(outcome: &Outcome) -> bool {
    outcome.verified()
        && outcome.checked
        && !outcome.undecided
        && !mentions_sorry(&outcome.lean_code)
        && check_syntax(&outcome.lean_code).0
}

/// Whether two properties failed on the same error of the same proof.
#[must_use]
pub fn same_failure(one: &Outcome, other: &Outcome) -> bool {
    one.status == Status::Failed
        && other.status == Status::Failed
        && one.lean_code == other.lean_code
        && (one.line, one.col, &one.error) == (other.line, other.col, &other.error)
}

fn mentions_sorry(lean_code: &str) -> bool {
    lean_code.match_indices("sorry").any(|(at, word)| {
        let before = lean_code[..at].chars().next_back();
        let after = lean_code[at + word.len()..].chars().next();
        !before.is_some_and(is_word_char) && !after.is_some_and(is_word_char)
    })
}

/// How long something took, for a human reading a log.
#[must_use]
pub fn fmt_elapsed(elapsed: Duration) -> String {
    let seconds = elapsed.as_secs_f64();
    if seconds < 60.0 {
        return format!("{seconds:.1}s");
    }
    let whole = elapsed.as_secs();
    format!("{}m {}s", whole / 60, whole % 60)
}

/// What the checks found, and whether Lean's answers settled it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Settled<T> {
    /// What was found.
    pub found: T,
    /// Whether Lean answered, and did not time out or crash.
    pub by_lean: bool,
}

pub(super) fn refused(lean_code: &str) -> Option<LeanResult> {
    let (ok, refusal) = check_syntax(lean_code);
    (!ok).then(|| LeanResult {
        success: false,
        output: refusal,
        errors: Vec::new(),
        ..LeanResult::default()
    })
}

pub(crate) fn answered(result: &LeanResult) -> bool {
    result
        .first_error()
        .is_some_and(|error| error.position().0.is_some_and(|line| line > 0))
}

impl<V: Verifier> Checker<'_, V> {
    pub(super) fn to_outcome(
        &self,
        entry_id: &str,
        lean_code: &str,
        result: &LeanResult,
        recovered: bool,
    ) -> Outcome {
        let mut outcome = Outcome::rejected(entry_id, lean_code, "", "");
        outcome.checked = true;
        outcome.recovered = recovered;
        if result.success {
            outcome.status = Status::Verified;
            outcome.proved = result.proved.clone().unwrap_or_default();
            outcome.undecided = result.undecided;
            return outcome;
        }

        let Some(error) = result.first_error() else {
            // Lean exited without a diagnostic anyone can act on — a crash, a timeout,
            // a blown recursion limit. Saying "unknown error" and offering no hint left
            // the caller with nothing at all, so hand over whatever Lean did say.
            let lines = result.output.trim().lines().collect::<Vec<_>>();
            let tail = lines[lines.len().saturating_sub(OUTPUT_TAIL_LINES)..].join("\n");
            outcome.error = if tail.is_empty() {
                "Lean produced no output and no diagnostics".to_string()
            } else {
                tail
            };
            outcome.hint = NO_DIAGNOSTIC_HINT.to_string();
            return outcome;
        };

        let (line, col) = error.position();
        outcome.error = if error.data.is_empty() {
            "unknown error".to_string()
        } else {
            error.data.clone()
        };
        outcome.line = line;
        outcome.col = col;
        outcome.hint = result.hint_for_error(self.table);
        outcome
    }
}
