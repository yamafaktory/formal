//! The traces of a real system, held to the machine.

use std::collections::{
    BTreeMap,
    BTreeSet,
};

use formal_core::lean_spec::{
    LeanSpec,
    Recorded,
    Traced,
    cover,
    read_traces,
    unmarked,
};
use formal_lean::{
    lanes::in_parallel,
    verifier::LeanResult,
};
use thiserror::Error;

use crate::{
    cache::ProofCache,
    checker::Verifier,
};

/// One step of a trace recorded from the real system.
#[derive(Clone, Debug, PartialEq, serde::Deserialize)]
#[serde(try_from = "serde_json::Map<String, serde_json::Value>")]
pub struct Step {
    /// The action, in the JSON formal prints for the spec's actions, or nothing when the log
    /// does not say which one the system took.
    pub action: Option<serde_json::Value>,
    /// What the system recorded of the state after the action, or nothing.
    pub state: Option<serde_json::Value>,
}

impl TryFrom<serde_json::Map<String, serde_json::Value>> for Step {
    type Error = String;

    fn try_from(
        mut fields: serde_json::Map<String, serde_json::Value>,
    ) -> Result<Self, Self::Error> {
        let action = fields.remove("action");
        let state = fields.remove("state");
        match fields.keys().next() {
            Some(other) if action.is_none() => Err(format!(
                "a step without an `action` can hold a `state` only, and this one holds `{other}`"
            )),
            _ => Ok(Self { action, state }),
        }
    }
}

/// The first step of a trace where the spec reaches another state than the one recorded.
#[derive(Clone, Debug, PartialEq)]
pub struct Departure {
    /// The trace, counted from 0.
    pub trace: usize,
    /// The step, counted from 0.
    pub step: usize,
    /// The action of that step. When `searched`, one of those formal tried.
    pub action: serde_json::Value,
    /// Whether formal chose the action of this step or of one before it, and no choice fits.
    pub searched: bool,
    /// The state the spec reaches.
    pub spec: serde_json::Value,
    /// The state the trace records.
    pub recorded: serde_json::Value,
}

/// What formal could not compare on a trace the spec allows.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Partial {
    /// The trace, counted from 0.
    pub trace: usize,
    /// How many steps the trace has.
    pub steps: usize,
    /// How many of them record no state.
    pub stateless: usize,
    /// Each field a recorded state leaves out, with the number of states that do.
    pub left_out: BTreeMap<String, usize>,
    /// The functions, which are compared at the recorded arguments only.
    pub functions: BTreeSet<String>,
    /// An action that explains each step that names none. Others can explain it too.
    pub chosen: BTreeMap<usize, serde_json::Value>,
}

/// What came of checking traces against the spec.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct TraceCheck {
    /// The traces whose every recorded value is the one the spec reaches.
    pub allowed: Vec<usize>,
    /// What the allowed traces left out, for each one that left out something.
    pub partial: Vec<Partial>,
    /// The traces where a recorded value is another one, each with its first departure.
    pub departed: Vec<Departure>,
    /// The traces that record no value of any state, so that formal compared nothing.
    pub unrecorded: Vec<usize>,
    /// The traces with too many ways to explain the steps that name no action, each with the
    /// step where formal stopped.
    pub unsettled: Vec<(usize, usize)>,
}

impl TraceCheck {
    /// How many traces were checked.
    #[must_use]
    pub fn total(&self) -> usize {
        self.allowed.len() + self.departed.len() + self.unrecorded.len() + self.unsettled.len()
    }
}

/// Why traces could not be checked against the spec.
#[derive(Clone, Debug, Error)]
pub enum TraceError {
    /// The spec has no `init`, no computable `step` over a named action type, or no invariant
    /// or temporal property.
    #[error(
        "The spec has no machine to check a trace against: it needs `init`, a computable `step` \
         over a named action type, and an invariant or a temporal property"
    )]
    NoMachine,
    /// Lean could not read the actions of one trace.
    #[error("Trace {trace}: Lean could not read its actions: {reason}")]
    Unread {
        /// The trace, counted from 0.
        trace: usize,
        /// What Lean said.
        reason: String,
    },
    /// Lean could not read what a state of one trace records of a function.
    #[error("Trace {trace}: Lean could not read its states: {reason}")]
    Misread {
        /// The trace, counted from 0.
        trace: usize,
        /// What Lean said.
        reason: String,
    },
    /// A step names no action, and formal has none to try.
    #[error(
        "Trace {trace}: step {step} names no action, and formal has no list of actions to try: \
         define `<Action>.samples`"
    )]
    NoCandidates {
        /// The trace, counted from 0.
        trace: usize,
        /// The step, counted from 0.
        step: usize,
    },
    /// Lean did not print the states.
    #[error("Lean could not run the spec on the traces: {0}")]
    Evaluation(String),
    /// formal could not run Lean.
    #[error("formal could not run Lean on the spec: {0}")]
    Unrun(String),
}

pub(super) fn unprinted<E>(
    result: &LeanResult,
    unread: String,
    evaluation: fn(String) -> E,
    unrun: fn(String) -> E,
) -> E {
    if result.success {
        evaluation(unread)
    } else {
        result.first_error().map_or_else(
            || unrun(result.output.clone()),
            |error| evaluation(error.data.clone()),
        )
    }
}

/// How many traces with a step that names no action share a Lean run. Each can take the whole
/// budget, and one run ends after 2 minutes.
const SEARCHED_TOGETHER: usize = 8;

/// Check each trace against the spec: run `step` from `init` along its actions, and compare
/// each recorded value with the one the spec reaches. The states of each trace are cached, and
/// the traces the cache misses run in one Lean file.
///
/// # Errors
///
/// The [`TraceError`] that says why the traces could not be checked.
pub fn check_traces<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &LeanSpec,
    traces: &[Vec<Step>],
) -> Result<TraceCheck, TraceError> {
    if !spec.traceable() {
        return Err(TraceError::NoMachine);
    }
    if spec.known_actions().is_none()
        && let Some((trace, step)) = traces.iter().enumerate().find_map(|(i, trace)| {
            let step = trace.iter().position(|step| step.action.is_none())?;
            Some((i, step))
        })
    {
        return Err(TraceError::NoCandidates { trace, step });
    }
    let recorded: Vec<Recorded> = traces
        .iter()
        .map(|trace| {
            Recorded::new(
                trace
                    .iter()
                    .map(|step| (step.action.as_ref(), step.state.as_ref())),
            )
        })
        .collect();
    let keys: Vec<String> = recorded.iter().map(|trace| spec.trace_key(trace)).collect();
    let mut answers: Vec<Option<Traced>> = keys.iter().map(|key| cache.load(key)).collect();
    let (searched, named): (Vec<usize>, Vec<usize>) = (0..traces.len())
        .filter(|&i| answers[i].is_none())
        .partition(|&i| recorded[i].hides);
    let runs: Vec<Vec<usize>> = std::iter::once(named)
        .chain(searched.chunks(SEARCHED_TOGETHER).map(<[usize]>::to_vec))
        .filter(|run| !run.is_empty())
        .collect();
    let read = in_parallel(&runs, verifier.lanes(), |run| {
        let asked: Vec<&Recorded> = run.iter().map(|&i| &recorded[i]).collect();
        let result = verifier.verify(&spec.trace_check(&asked), None);
        let printed = result.printed();
        let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
        let read = read_traces(asked.len(), &printed).map_err(|unread| {
            unprinted(&result, unread, TraceError::Evaluation, TraceError::Unrun)
        })?;
        for (&i, traced) in run.iter().zip(&read) {
            if matches!(traced, Traced::States { .. } | Traced::TooMany(_)) {
                cache.save(&keys[i], traced);
            }
        }
        Ok(read)
    });
    for (run, read) in runs.iter().zip(read) {
        for (&i, found) in run.iter().zip(read?) {
            answers[i] = Some(found);
        }
    }
    let mut check = TraceCheck::default();
    for (trace, (steps, traced)) in traces.iter().zip(answers.into_iter().flatten()).enumerate() {
        match traced {
            Traced::States { states, taken } => {
                compare_trace(&mut check, trace, steps, &states, &taken);
            }
            Traced::TooMany(step) => check.unsettled.push((trace, step)),
            Traced::Unread(reason) => return Err(TraceError::Unread { trace, reason }),
            Traced::Misread(reason) => return Err(TraceError::Misread { trace, reason }),
        }
    }
    Ok(check)
}

fn compare_trace(
    check: &mut TraceCheck,
    trace: usize,
    steps: &[Step],
    states: &[serde_json::Value],
    taken: &[serde_json::Value],
) {
    let mut partial = Partial {
        trace,
        steps: steps.len(),
        ..Partial::default()
    };
    let mut compared = 0;
    let unexplained = (states.len() < steps.len()).then(|| states.len() - 1);
    for (at, (step, state)) in steps.iter().zip(states).enumerate() {
        if step.action.is_none() {
            partial.chosen.insert(at, taken[at].clone());
        }
        let Some(recorded) = &step.state else {
            partial.stateless += 1;
            continue;
        };
        let coverage = cover(state, recorded);
        if !coverage.same || unexplained == Some(at) {
            check.departed.push(Departure {
                trace,
                step: at,
                action: step.action.clone().unwrap_or_else(|| taken[at].clone()),
                searched: !partial.chosen.is_empty(),
                spec: unmarked(state),
                recorded: recorded.clone(),
            });
            return;
        }
        compared += coverage.compared;
        partial.functions.extend(coverage.functions);
        for field in coverage.left_out {
            *partial.left_out.entry(field).or_default() += 1;
        }
    }
    if compared == 0 && !steps.is_empty() {
        check.unrecorded.push(trace);
        return;
    }
    check.allowed.push(trace);
    if partial.stateless > 0
        || !partial.left_out.is_empty()
        || !partial.functions.is_empty()
        || !partial.chosen.is_empty()
    {
        check.partial.push(partial);
    }
}
