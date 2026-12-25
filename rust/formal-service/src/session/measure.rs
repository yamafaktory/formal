//! Why the measure that a spec states proved nothing.

use formal_core::lean_spec::{
    Breaks,
    HELPED_STATES,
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
    /// Lean did not finish the search on the small instance.
    Unfinished,
    /// It holds on what the search saw, and formal cannot write a proof for this machine.
    Unwritten(Seen),
    /// It holds on what the search saw, and Lean accepted no proof for any number of threads.
    Unproved(Seen),
}

/// How much of the small instance the search saw.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Seen {
    /// Each state.
    Whole,
    /// The first states only.
    Part,
}

impl Seen {
    pub(super) fn of(whole: bool) -> Self {
        if whole { Self::Whole } else { Self::Part }
    }
}

impl std::fmt::Display for Seen {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Whole => write!(f, "it holds for {THREADS} threads"),
            Self::Part => write!(
                f,
                "it holds in the first {HELPED_STATES} states of {THREADS} threads (formal did not \
                 check the rest)"
            ),
        }
    }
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
            Self::Unfinished => write!(
                f,
                "Lean did not finish the search on {THREADS} threads, so formal checked nothing"
            ),
            Self::Unwritten(seen) => write!(
                f,
                "{seen}, but formal cannot write a proof: a field of the state must give each \
                 thread a phase from an enumeration, and an action must take the number of threads"
            ),
            Self::Unproved(seen) => write!(
                f,
                "{seen}, but Lean accepted no proof for any number of threads: an invariant may be missing, or the proof takes too long"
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
