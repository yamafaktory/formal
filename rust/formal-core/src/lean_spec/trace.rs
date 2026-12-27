//! The traces of a real system, replayed on the machine.

use std::collections::BTreeSet;

use super::{
    LeanSpec,
    blanked,
    compare::{
        ENCODING,
        EVALUATION_IMPORT,
        from_lean,
        same_json,
    },
    imports::import_lines,
};
use crate::{
    lean_text::imports,
    proof_cache::lean_spec_answers_key,
};

pub(super) const TRACE_IMPORT: &str = "FormalTrace";

/// How many steps the trace check takes on one trace to explain the steps that name no action.
pub const TRACE_BUDGET: u32 = 100_000;

/// What starts each line the trace check prints, before the states of one trace.
pub const TRACE_MARK: &str = "formal-trace";

/// The module that prints the states of a trace: each structure with its fields named as such,
/// and each function at the recorded arguments.
pub const TRACE_SOURCE: &str = include_str!("../../lean/FormalTrace.lean");

const FUNCTION_MARK: &str = "formal-function";

const STRUCTURE_MARK: &str = "formal-structure";

type Fields = serde_json::Map<String, serde_json::Value>;

fn function_pairs(spec: &serde_json::Value) -> Option<&Vec<serde_json::Value>> {
    spec.get(FUNCTION_MARK)?.as_array()
}

fn structure_fields(spec: &serde_json::Value) -> Option<(&Fields, Vec<&str>)> {
    let optional = spec.get("optional")?.as_array()?;
    let optional = optional.iter().filter_map(serde_json::Value::as_str);
    Some((spec.get(STRUCTURE_MARK)?.as_object()?, optional.collect()))
}

/// What a comparison of one recorded state with the spec's state covered.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Coverage {
    /// Whether every recorded value is the spec's.
    pub same: bool,
    /// How many values were compared.
    pub compared: usize,
    /// The fields the recorded state leaves out.
    pub left_out: BTreeSet<String>,
    /// The functions, which are compared at the recorded arguments only.
    pub functions: BTreeSet<String>,
}

/// Compare a recorded state with the state the spec reaches, as the trace check prints it. The
/// recorded one may leave out the fields of a structure, and records a function as a list of
/// `[argument, value]` pairs. A field that Lean's JSON leaves out for `none` is `none` when the
/// recorded state leaves it out.
#[must_use]
pub fn cover(spec: &serde_json::Value, recorded: &serde_json::Value) -> Coverage {
    let mut coverage = Coverage {
        same: true,
        ..Coverage::default()
    };
    cover_at(spec, recorded, "", &mut coverage);
    coverage
}

fn cover_at(
    spec: &serde_json::Value,
    recorded: &serde_json::Value,
    path: &str,
    coverage: &mut Coverage,
) {
    if let Some(pairs) = function_pairs(spec) {
        let kind = if pairs.is_empty() {
            &mut coverage.left_out
        } else {
            &mut coverage.functions
        };
        kind.insert(path.to_string());
        for (pair, recorded) in pairs.iter().zip(recorded.as_array().into_iter().flatten()) {
            cover_at(&pair[1], &recorded[1], path, coverage);
        }
    } else if let Some((fields, optional)) = structure_fields(spec) {
        let Some(recorded) = recorded.as_object() else {
            coverage.same = false;
            return;
        };
        coverage.same &= recorded.keys().all(|name| fields.contains_key(name));
        for (name, value) in fields {
            let path = if path.is_empty() {
                name.clone()
            } else {
                format!("{path}.{name}")
            };
            if let Some(recorded) = recorded.get(name) {
                cover_at(value, recorded, &path, coverage);
            } else if optional.contains(&name.as_str()) {
                coverage.same &= value.is_null();
            } else {
                coverage.left_out.insert(path);
            }
        }
        let complete =
            |name: &String| recorded.contains_key(name) || optional.contains(&name.as_str());
        coverage.compared += usize::from(fields.keys().all(complete));
    } else if let (Some([first, second]), Some([one, two])) = (as_pair(spec), as_pair(recorded)) {
        cover_at(first, one, path, coverage);
        cover_at(second, two, path, coverage);
    } else {
        coverage.compared += 1;
        coverage.same &= same_json(spec, recorded);
    }
}

fn as_pair(value: &serde_json::Value) -> Option<&[serde_json::Value; 2]> {
    value.as_array()?.as_slice().try_into().ok()
}

/// The spec's state as a trace records it: without the marks of the trace check, and without
/// the functions the trace leaves out.
#[must_use]
pub fn unmarked(spec: &serde_json::Value) -> serde_json::Value {
    if let Some(pairs) = function_pairs(spec) {
        return pairs.iter().map(unmarked).collect();
    }
    if let Some((fields, optional)) = structure_fields(spec) {
        return fields
            .iter()
            .filter(|(name, value)| {
                !(value.is_null() && optional.contains(&name.as_str()))
                    && function_pairs(value).is_none_or(|pairs| !pairs.is_empty())
            })
            .map(|(name, value)| (name.clone(), unmarked(value)))
            .collect();
    }
    match spec.as_array() {
        Some(values) => values.iter().map(unmarked).collect(),
        None => spec.clone(),
    }
}

/// A trace from the real system, as the trace check reads it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Recorded {
    /// One JSON list per step, with the action in it when the step names one.
    pub actions: String,
    /// One JSON list per step, with the recorded state in it when there is one.
    pub states: String,
    /// Whether a step names no action.
    pub hides: bool,
}

impl Recorded {
    /// A trace of `steps`, each an action and a state that can be missing.
    #[must_use]
    pub fn new<'a>(
        steps: impl Iterator<Item = (Option<&'a serde_json::Value>, Option<&'a serde_json::Value>)>,
    ) -> Self {
        let listed = |value: Option<&serde_json::Value>| -> serde_json::Value {
            value.cloned().into_iter().collect()
        };
        let (actions, states): (Vec<_>, Vec<_>) = steps
            .map(|(action, state)| (listed(action), listed(state)))
            .unzip();
        let hides = actions.contains(&serde_json::json!([]));
        Self {
            actions: serde_json::Value::Array(actions).to_string(),
            states: serde_json::Value::Array(states).to_string(),
            hides,
        }
    }
}

/// What the trace check printed for one trace.
#[derive(Clone, Debug, PartialEq, serde::Deserialize, serde::Serialize)]
pub enum Traced {
    /// The state after each action.
    States {
        /// The states. When no candidate explains a recorded state, they end there.
        states: Vec<serde_json::Value>,
        /// The actions, with the ones formal chose for the steps that name none.
        taken: Vec<serde_json::Value>,
    },
    /// The step where formal stopped, because it tried too many actions.
    TooMany(usize),
    /// Why Lean could not read the actions.
    Unread(String),
    /// Why Lean could not read what a state records of a function.
    Misread(String),
}

/// What the trace check printed, one answer per trace.
///
/// # Errors
///
/// What is wrong, when the check printed another number of answers than `count`, or an
/// answer that is not JSON.
pub fn read_traces(count: usize, printed: &[&str]) -> Result<Vec<Traced>, String> {
    let mark = format!("{TRACE_MARK} ");
    let read: Vec<Traced> = printed
        .iter()
        .filter_map(|line| line.strip_prefix(&mark))
        .map(|line| {
            let answer: serde_json::Value = from_lean(line)
                .map_err(|e| format!("the trace check printed something else than JSON: {e}"))?;
            if let Some(serde_json::Value::Array(states)) = answer.get("states") {
                Ok(Traced::States {
                    states: states.clone(),
                    taken: answer
                        .get("taken")
                        .and_then(serde_json::Value::as_array)
                        .cloned()
                        .unwrap_or_default(),
                })
            } else if let Some(step) = answer.get("too_many").and_then(serde_json::Value::as_u64) {
                Ok(Traced::TooMany(usize::try_from(step).unwrap_or(usize::MAX)))
            } else if let Some(serde_json::Value::String(reason)) = answer.get("unread") {
                Ok(Traced::Unread(reason.clone()))
            } else if let Some(serde_json::Value::String(reason)) = answer.get("misread") {
                Ok(Traced::Misread(reason.clone()))
            } else {
                Err(format!("the trace check printed {answer}"))
            }
        })
        .collect::<Result<_, String>>()?;
    if read.len() == count {
        Ok(read)
    } else {
        Err(format!(
            "the trace check printed {} answers for {count} traces",
            read.len()
        ))
    }
}

impl LeanSpec {
    /// Whether a trace can be checked against the spec: it defines `init`, a computable `step`
    /// and a named action type.
    #[must_use]
    pub fn traceable(&self) -> bool {
        self.machine
            .as_ref()
            .is_some_and(|machine| machine.init && machine.computable && machine.action.is_some())
    }

    fn trace_lines(&self) -> Vec<String> {
        self.deriving(
            self.machine.as_ref(),
            &["Lean.ToJson", "Lean.FromJson", "DecidableEq", "Hashable"],
            "open FormalCompare FormalTrace in\n#formal_try ",
        )
    }

    /// The actions formal tries for a step of a trace that names none, as a Lean list: every
    /// constructor of the action type when none takes an argument, or the spec's samples.
    #[must_use]
    pub fn known_actions(&self) -> Option<&str> {
        Some(self.machine.as_ref()?.actions.as_ref()?.list())
    }

    fn trace_of(&self, trace: &Recorded) -> String {
        let namespace = &self.namespace;
        format!(
            "open FormalCompare FormalTrace in\n#eval FormalTrace.report (α := {}) (formal_view% {namespace}.init) (formal_keep% {namespace}.init) (formal_equal% {namespace}.init) {} {TRACE_BUDGET} {namespace}.init {namespace}.step {} {}",
            self.action().unwrap_or_default(),
            self.known_actions().filter(|_| trace.hides).unwrap_or("[]"),
            serde_json::Value::String(trace.actions.clone()),
            serde_json::Value::String(trace.states.clone())
        )
    }

    /// The cache key of the states the spec reaches along the actions of `trace`.
    #[must_use]
    pub fn trace_key(&self, trace: &Recorded) -> String {
        let helpers = [ENCODING, TRACE_SOURCE]
            .into_iter()
            .map(String::from)
            .chain(self.trace_lines())
            .collect::<Vec<_>>()
            .join("\n");
        lean_spec_answers_key(&self.key_source(), &helpers, &self.trace_of(trace))
    }

    /// The file that runs `step` from `init` along the actions of each trace, and prints the
    /// states it reaches.
    #[must_use]
    pub fn trace_check(&self, traces: &[&Recorded]) -> String {
        let spec = self.source.trim_start_matches('\u{feff}');
        let spec_imports = imports(spec);
        let mut lines = import_lines(
            [EVALUATION_IMPORT, TRACE_IMPORT]
                .into_iter()
                .chain(spec_imports.iter().map(|import| import.module.as_str())),
        );
        lines.push(blanked(spec, &spec_imports));
        lines.push(ENCODING.to_string());
        lines.extend(self.trace_lines());
        lines.extend(traces.iter().map(|trace| self.trace_of(trace)));
        format!("{}\n", lines.join("\n"))
    }
}

#[cfg(test)]
mod tests {
    use super::super::testing::{
        COUNTER,
        parse,
    };

    #[test]
    fn a_trace_and_a_search_hash_the_types_of_the_spec() {
        let spec = parse(&COUNTER.replace(
            "def init",
            "structure Table where\n  at_ : Nat → Nat\n\ndef init",
        ))
        .expect("it parses");
        for file in [
            spec.trace_check(&[]),
            spec.search(&["Counter.count_below_three.always"]).lean_code,
        ] {
            assert!(
                file.contains("deriving instance Hashable for Counter.Table"),
                "{file}"
            );
        }
    }
}
