//! What Lean said, and what to hand it next.
//!
//! Everything here is about the text of a proof and the text of a diagnostic.
//! Running Lean itself comes next; this is what surrounds it — screening a proof
//! before paying for an invocation, assembling several proofs into one file so
//! Mathlib is imported once, and moving a position in that file back into the
//! proof the caller actually wrote.

mod batch;
mod result;
mod scratch;
mod syntax;
mod tactics;

pub use batch::{
    BatchEntry,
    build_batch,
    verify_batch,
};
pub use result::{
    Exported,
    LeanError,
    LeanResult,
    Pos,
    Proved,
};
pub use scratch::sweep_stale_temps;
pub use syntax::check_syntax;
pub use tactics::{
    as_auto_tactic_attempt,
    as_premise_search,
    auto_tactics,
    imports_mathlib,
    replace_proof,
    suggested_tactic,
};
