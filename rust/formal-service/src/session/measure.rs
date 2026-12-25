//! Why the measure that a spec states proved nothing.

use formal_core::lean_spec::{
    Breaks,
    THREADS,
};

/// A property whose stated measure gave no proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StatedMeasure {
    /// The property, as `<Namespace>.<name>`.
    pub id: String,
    /// Why it gave none.
    pub stop: MeasureStop,
}

/// Why a stated measure gave no proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MeasureStop {
    /// It fails at a state of the small instance.
    Breaks(Breaks),
    /// The search on the small instance gave no answer.
    Unanswered,
    /// The search found a run on which a thread waits for good, and Lean did not accept it.
    Rejected,
    /// It holds on the small instance, and formal cannot write a proof for this machine.
    Unwritten,
    /// It holds on the small instance, and Lean accepted no proof for any number of threads.
    Unproved,
}

impl std::fmt::Display for MeasureStop {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Breaks(breaks) => {
                write!(f, "thread {} waits and {}", breaks.thread, breaks.condition)?;
                if breaks.before.is_empty() || breaks.after.is_empty() {
                    return Ok(());
                }
                let (before, after) = (numbers(&breaks.before), numbers(&breaks.after));
                write!(f, " (the measure is {before}, then {after})")
            }
            Self::Unanswered => write!(
                f,
                "the search gave no answer: the measure must be a `Nat` or a tuple of them, and \
                 Lean must be able to compute it"
            ),
            Self::Rejected => write!(
                f,
                "the search found a run on which a thread waits for good, but Lean did not accept it"
            ),
            Self::Unwritten => write!(
                f,
                "it holds for {THREADS} threads, but formal cannot write a proof: a field of the \
                 state must give each thread a phase from an enumeration"
            ),
            Self::Unproved => write!(
                f,
                "it holds for {THREADS} threads, but Lean accepted no proof for any number of \
                 them: an invariant may be missing, or the proof takes too long"
            ),
        }
    }
}

fn numbers(measure: &[u64]) -> String {
    let parts: Vec<String> = measure.iter().map(u64::to_string).collect();
    match parts.as_slice() {
        [one] => one.clone(),
        _ => format!("({})", parts.join(", ")),
    }
}
