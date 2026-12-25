//! What arrives and what goes back.
//!
//! Separate from the routing because these shapes are the contract: the golden
//! file pins every field name here, and a rename is a decision rather than a
//! refactor.

use std::collections::{
    BTreeMap,
    BTreeSet,
};

use formal_core::property::PropertySpec;
use formal_service::{
    checker::Outcome,
    session::{
        Comparison,
        Session,
        Step,
        TraceCheck,
    },
};
use indexmap::IndexMap;
use serde::{
    Deserialize,
    Serialize,
};
use utoipa::ToSchema;

/// One property, as a caller states it inline.
#[derive(Clone, Debug, Deserialize, ToSchema)]
pub struct PropertySpecIn {
    /// How a human reads the diff.
    pub id: String,
    /// One line of prose for a reviewer.
    pub description: String,
    /// The category of claim.
    #[serde(default)]
    pub kind: String,
    /// The function it is about.
    #[serde(default)]
    pub function: String,
    /// That function's source, as it stood when the property was written.
    #[serde(default)]
    pub function_code: String,
    /// The claim itself.
    #[serde(default)]
    pub formal: String,
    /// What must hold of the inputs.
    #[serde(default)]
    pub preconditions: Vec<String>,
    /// How the code is modelled in Lean.
    #[serde(default)]
    pub assumptions: Vec<String>,
}

impl PropertySpecIn {
    /// The same property, as the rest of formal holds it.
    #[must_use]
    pub fn into_spec(&self) -> PropertySpec {
        PropertySpec {
            id: self.id.clone(),
            description: self.description.clone(),
            kind: self.kind.clone(),
            function: self.function.clone(),
            function_code: self.function_code.clone(),
            formal: self.formal.clone(),
            preconditions: self.preconditions.clone(),
            assumptions: self.assumptions.clone(),
        }
    }
}

/// What to open a session over: properties inline, a spec file, or a Lean spec.
#[derive(Clone, Debug, Default, Deserialize, ToSchema)]
pub struct SessionRequest {
    /// The properties, stated inline.
    #[serde(default)]
    pub properties: Vec<PropertySpecIn>,
    /// An absolute path to a spec file instead.
    #[serde(default)]
    pub spec_file: Option<String>,
    /// An absolute path to a Lean spec instead, with one property per `def … : Prop`.
    #[serde(default)]
    pub spec: Option<String>,
    /// What each spec's `source_file` resolves against; the spec file's own
    /// directory by default.
    #[serde(default)]
    pub root: Option<String>,
}

/// What a cached proof established, so a caller can reject a mismatch.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct CacheHitOut {
    /// The property it settles.
    pub id: String,
    /// How it was described when it was proved.
    pub description: String,
    /// What kind of claim it was.
    pub kind: String,
    /// How the code was modelled in Lean.
    pub assumptions: Vec<String>,
}

/// Where a session stands.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct SessionResponse {
    /// What to name it in later requests.
    pub session_id: String,
    /// What the cache already settled.
    pub cached: Vec<CacheHitOut>,
    /// What still wants a proof.
    pub work: Vec<String>,
    /// Whether there is nothing left to do.
    pub complete: bool,
    /// Properties reported rather than proved, because their source moved.
    pub stale: Vec<String>,
    /// The functions of the Lean spec whose code to compare with the spec.
    pub compare: Vec<CompareOut>,
    /// The properties of the Lean spec the search found a counterexample to.
    pub refuted: Vec<RefutationOut>,
    /// The properties of the Lean spec where a hypothesis failed on each input the search drew.
    /// A part of one that no input reaches proves nothing.
    pub vacuous: Vec<String>,
    /// The properties of the Lean spec the search for a counterexample did not answer.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub unsearched: Vec<UnsearchedOut>,
    /// The invariants that held in every state the bounded check reached, and the liveness
    /// properties that held on a walk that reached every state.
    pub bounded: Vec<BoundOut>,
    /// The invariants a step can break from a state where they hold, so their proofs need stronger ones.
    pub not_inductive: Vec<NotInductiveOut>,
    /// The properties whose stated measure proved nothing, and why.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub measures: Vec<MeasureOut>,
    /// Invariants that are not inductive one by one, and are kept by every step together.
    pub inductive_together: Vec<String>,
    /// The actions of the machine that change no state the walk reached.
    pub idle: Vec<IdleOut>,
    /// The reachability properties some run satisfies, with its actions.
    pub reached: Vec<ReachedOut>,
    /// The reachability properties the walk did not settle.
    pub unreached: Vec<BoundOut>,
}

/// A property that the search for a counterexample did not answer.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct UnsearchedOut {
    /// The property, as `<namespace>.<name>`.
    pub id: String,
    /// Why the search gave no answer.
    pub why: String,
}

/// An action that changes no state the walk reached.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct IdleOut {
    /// The action, as Lean prints it.
    pub action: String,
    /// How deep the check explored.
    pub depth: u32,
    /// How many distinct states it reached.
    pub states: u32,
}

/// A reachability property, and the actions to a state that satisfies it.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct ReachedOut {
    /// The property, as `<namespace>.<name>`.
    pub id: String,
    /// The actions, as Lean prints them.
    pub trace: String,
}

/// An invariant a step breaks from a state where it holds.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct NotInductiveOut {
    /// The property, as `<Namespace>.<name>.always`.
    pub id: String,
    /// The state where the invariant holds, as Lean prints it.
    pub state: String,
    /// The action, as Lean prints it.
    pub action: String,
    /// The state after the action, where the invariant does not hold.
    pub next: String,
}

/// A property whose stated measure proved nothing.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct MeasureOut {
    /// The property, as `<Namespace>.<name>`.
    pub id: String,
    /// Why the measure proved nothing.
    pub why: String,
    /// The state of the small instance where it fails, as Lean prints it.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub state: Option<String>,
    /// The action of the step where it fails, as Lean prints it.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub action: Option<String>,
    /// The state after the action.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub next: Option<String>,
}

/// A property that held on the states the bounded check reached.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct BoundOut {
    /// The property: `<Namespace>.<name>.always` for an invariant, `<Namespace>.<name>` for a
    /// liveness property.
    pub id: String,
    /// How many actions deep the check explored.
    pub depth: u32,
    /// How many distinct states it reached.
    pub states: u32,
    /// How many random runs from `init` went on past the walk of an invariant, none when the
    /// walk reached every state.
    pub runs: u32,
    /// How many actions each of those runs took.
    pub steps: u32,
}

/// A property of the Lean spec, and the values for which it does not hold.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct RefutationOut {
    /// The property.
    pub id: String,
    /// The value of each variable, as Plausible prints it.
    pub counterexample: Vec<String>,
    /// What does not hold for those values.
    pub issue: String,
}

/// A function of the Lean spec, and the inputs its code must answer.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct CompareOut {
    /// The function, as `<namespace>.<name>`.
    pub function: String,
    /// What the `code:` line of its doc comment names.
    pub code: String,
    /// The inputs, as JSON, in the order the answers must follow.
    pub inputs: Vec<serde_json::Value>,
    /// Whether the code matched before, with the same spec, and reads the same since. Present
    /// only when true.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub kept: bool,
}

/// The code's answers to the inputs of each function, by function.
#[derive(Clone, Debug, Default, Deserialize, ToSchema)]
pub struct CompareRequest {
    /// The answers, as JSON, in the order of the inputs.
    #[serde(default)]
    pub answers: IndexMap<String, Vec<serde_json::Value>>,
}

/// The first input on which the code and the spec disagree.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct DifferenceOut {
    /// The function.
    pub function: String,
    /// The input.
    pub input: serde_json::Value,
    /// What the spec answers.
    pub spec: serde_json::Value,
    /// What the code answers.
    pub code: serde_json::Value,
}

/// What came of comparing the code's answers with the spec's.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct CompareResponse {
    /// The functions whose code answers what the spec answers on every input.
    pub matched: Vec<String>,
    /// The functions whose code differs, with the first input where it does.
    pub differed: Vec<DifferenceOut>,
    /// The functions with no input to compare, which do not match. Present only when there is one.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub uncompared: Vec<String>,
}

impl From<Comparison> for CompareResponse {
    fn from(comparison: Comparison) -> Self {
        Self {
            matched: comparison.matched,
            uncompared: comparison.uncompared,
            differed: comparison
                .differed
                .into_iter()
                .map(|difference| DifferenceOut {
                    function: difference.function,
                    input: difference.input,
                    spec: difference.spec,
                    code: difference.code,
                })
                .collect(),
        }
    }
}

/// One step of a trace recorded from the real system.
#[derive(Clone, Debug, Deserialize, ToSchema)]
#[serde(from = "Step")]
pub struct StepIn {
    /// The action, in the JSON formal prints for the spec's actions. A step may leave out its
    /// action when the log does not say which one the system took.
    pub action: Option<serde_json::Value>,
    /// What the system recorded of the state after the action. It may leave out fields, and a
    /// step may leave out its state.
    pub state: Option<serde_json::Value>,
}

impl From<Step> for StepIn {
    fn from(step: Step) -> Self {
        Self {
            action: step.action,
            state: step.state,
        }
    }
}

impl From<StepIn> for Step {
    fn from(step: StepIn) -> Self {
        Self {
            action: step.action,
            state: step.state,
        }
    }
}

/// Traces recorded from the real system, each a list of steps from the spec's `init`.
#[derive(Clone, Debug, Default, Deserialize, ToSchema)]
pub struct TraceRequest {
    /// The traces, in order.
    #[serde(default)]
    pub traces: Vec<Vec<StepIn>>,
}

/// The first step of a trace where the spec reaches another state than the one recorded.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct DepartureOut {
    /// The trace, counted from 0.
    pub trace: usize,
    /// The step, counted from 0.
    pub step: usize,
    /// The action of that step. When `searched`, one of those formal tried.
    pub action: serde_json::Value,
    /// Whether formal chose the action of this step or of one before it, and no choice fits.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub searched: bool,
    /// The state the spec reaches.
    pub spec: serde_json::Value,
    /// The state the trace records.
    pub recorded: serde_json::Value,
}

/// What formal could not compare on a trace the spec allows.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct PartialOut {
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
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub chosen: BTreeMap<usize, serde_json::Value>,
}

/// What came of checking the traces against the spec.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct TraceResponse {
    /// The traces whose every recorded value is the one the spec reaches.
    pub allowed: Vec<usize>,
    /// What the allowed traces left out, for each one that left out something.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub partial: Vec<PartialOut>,
    /// The traces where a recorded value is another one, each with its first departure.
    pub departed: Vec<DepartureOut>,
    /// The traces that record no value of any state, so that formal compared nothing.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub unrecorded: Vec<usize>,
    /// The traces with too many ways to explain the steps that name no action, each with the
    /// step where formal stopped.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub unsettled: Vec<(usize, usize)>,
}

impl From<TraceCheck> for TraceResponse {
    fn from(check: TraceCheck) -> Self {
        Self {
            allowed: check.allowed,
            unrecorded: check.unrecorded,
            unsettled: check.unsettled,
            partial: check
                .partial
                .into_iter()
                .map(|partial| PartialOut {
                    trace: partial.trace,
                    steps: partial.steps,
                    stateless: partial.stateless,
                    left_out: partial.left_out,
                    functions: partial.functions,
                    chosen: partial.chosen,
                })
                .collect(),
            departed: check
                .departed
                .into_iter()
                .map(|departure| DepartureOut {
                    trace: departure.trace,
                    step: departure.step,
                    action: departure.action,
                    searched: departure.searched,
                    spec: departure.spec,
                    recorded: departure.recorded,
                })
                .collect(),
        }
    }
}

/// Proofs to check: inline, or as paths the server reads.
///
/// The maps keep the order they arrived in, so the first unreadable path is the
/// one reported rather than whichever sorted first.
#[derive(Clone, Debug, Default, Deserialize, ToSchema)]
pub struct CheckRequest {
    /// Lean, by property id.
    #[serde(default)]
    pub proofs: IndexMap<String, String>,
    /// Absolute paths to `.lean` files, read by the server.
    ///
    /// Every caller so far wrote a script to load these and escape them into
    /// `proofs`; this removes the need.
    #[serde(default)]
    pub proof_files: IndexMap<String, String>,
}

/// One rejected proof, and what to do about it.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct FailureOut {
    /// The property it was for.
    pub id: String,
    /// The first thing Lean objected to.
    pub error: String,
    /// Where, in the file that was submitted.
    pub line: Option<u32>,
    /// Which column.
    pub col: Option<u32>,
    /// The advice for that specific error.
    pub hint: String,
}

/// A theorem the second check confirmed, in a proof sent without a spec.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct ProvedOut {
    /// The property its proof was for.
    pub id: String,
    /// The theorem's full name.
    pub name: String,
    /// Its statement as the kernel holds it, printed by Lean.
    pub statement: String,
    /// The constants of the proof that the statement names. The statement pins what it says
    /// only when this is empty: otherwise it also rests on those definitions.
    pub uses: Vec<String>,
}

/// What came of a check.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct CheckResponse {
    /// The ids Lean accepted a proof of.
    pub verified: Vec<String>,
    /// Verified ids whose accepted proof is not the one that was sent.
    ///
    /// The recovery chain found another. Fetch it from
    /// `/session/{id}/proof/{property_id}`.
    pub recovered: Vec<String>,
    /// The ids that did not pass, with the reason each did not.
    pub failed: Vec<FailureOut>,
    /// What each verified proof sent without a spec proves, as the second check confirmed it.
    /// Without a spec, nothing else pins a statement, so compare each with the one you meant, and
    /// read the definitions it uses.
    pub proved: Vec<ProvedOut>,
    /// What is still outstanding in the session as a whole.
    pub remaining: Vec<String>,
    /// Whether there is nothing left to do.
    pub complete: bool,
}

impl CheckResponse {
    /// The answer to one check, read off the outcomes and the session behind them.
    #[must_use]
    pub fn of(outcomes: &[Outcome], session: &Session) -> Self {
        Self {
            verified: outcomes
                .iter()
                .filter(|outcome| outcome.verified())
                .map(|outcome| outcome.id.clone())
                .collect(),
            recovered: outcomes
                .iter()
                .filter(|outcome| outcome.verified() && outcome.recovered)
                .map(|outcome| outcome.id.clone())
                .collect(),
            failed: outcomes
                .iter()
                .filter(|outcome| !outcome.verified())
                .map(|outcome| FailureOut {
                    id: outcome.id.clone(),
                    error: outcome.error.clone(),
                    line: outcome.line,
                    col: outcome.col,
                    hint: outcome.hint.clone(),
                })
                .collect(),
            proved: outcomes
                .iter()
                .flat_map(|outcome| {
                    outcome.proved.iter().map(|proved| ProvedOut {
                        id: outcome.id.clone(),
                        name: proved.name.clone(),
                        statement: proved.statement.clone(),
                        uses: proved.uses.clone(),
                    })
                })
                .collect(),
            remaining: session
                .work_ids()
                .into_iter()
                .map(ToString::to_string)
                .collect(),
            complete: session.complete(),
        }
    }
}

/// The proof Lean actually accepted, which is also the one that was cached.
#[derive(Clone, Debug, Serialize, ToSchema)]
pub struct ProofOut {
    /// The property it proves.
    pub id: String,
    /// `submitted`, `recovered` or `cache`.
    pub origin: String,
    /// The Lean itself.
    pub lean_code: String,
}
