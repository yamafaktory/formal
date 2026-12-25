//! The state machine that a spec describes.

use std::{
    collections::HashMap,
    path::Path,
    sync::OnceLock,
};

use regex::Regex;

use super::{
    ALWAYS,
    LeanSpec,
    helped::{
        Served,
        served,
    },
    liveness::{
        Liveness,
        liveness,
    },
    syntax::{
        COMMAND_START,
        DEFINITION,
        IDENTIFIER,
        arguments,
        bounds_a_quantifier,
        captured_in_block,
        declaration,
        definition_pattern,
        definitions_of,
        found_in_block,
        identifier_pattern,
        in_block,
        naming,
        own,
        parenthesized,
        pattern,
    },
};
use crate::specs::SpecError;

/// How many states a walk in the interpreter visits.
pub const STATE_BUDGET: u32 = 100_000;

/// How many states a native walk visits when the spec defines no `states`.
pub const NATIVE_BUDGET: u32 = 2_000_000;

const DEFAULT_DEPTH: &str = "10";

/// A state machine: an `init : <State>`, a `step`, and at least one invariant, liveness
/// property or reachability property.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Machine {
    /// Each `def <name> : <State> → Prop` or `def <name> (<s> : <State>) : Prop`, in the
    /// spec's order.
    pub invariants: Vec<String>,
    /// Each invariant whose text names `step`: a condition on the next step, such as the one of a
    /// refinement. formal proves it from the other invariants, before and after that step.
    pub conditions: Vec<String>,
    /// The conditions that formal proves from the other invariants, and not by induction alone.
    pub following: Vec<String>,
    /// The other definitions of the spec that reach `step`.
    pub through: Vec<String>,
    /// Each property whose text holds a quantifier and a comparison, so that it may range over the
    /// numbers between two bounds.
    pub ranged: Vec<String>,
    /// Each `inductive` and `structure` the spec defines, in the spec's order.
    pub types: Vec<String>,
    /// Each `structure` of `types` whose header holds no parameter and no type, so that its name
    /// alone is a type with fields.
    pub structures: Vec<String>,
    /// Each class the spec derives for one of `types`, as the type and the class's last name.
    pub derived: Vec<(String, String)>,
    /// The actions the bounded check tries at each step. Nothing when there is neither
    /// a list of constructors nor samples.
    pub actions: Option<Actions>,
    /// How deep the bounded check explores: the spec's `depth`, or the default.
    pub depth: String,
    /// How many states a native walk visits: the spec's `states`, or [`NATIVE_BUDGET`].
    pub states: u32,
    /// Each property written as `Temporal.leadsTo` or `Temporal.eventually` over the
    /// spec's `init` and `step`, under fairness alone, in the spec's order.
    pub liveness: Vec<Liveness>,
    /// Each property that says of each thread, for any number of them, that it is served.
    pub served: Vec<Served>,
    /// Each property written as `Temporal.reachable` over the spec's `init` and `step`, with
    /// its goal, in the spec's order.
    pub reachable: Vec<(String, Predicate)>,
    /// Each property written as `Temporal.stable` over the spec's `step`, in the spec's order.
    pub stable: Vec<Stable>,
    /// The type of the states, as the spec writes it after `init` or in `step`.
    pub state: String,
    /// Whether the spec defines `init`, where the walks of invariants, liveness and
    /// reachability start.
    pub init: bool,
    /// Whether `step` is computable, so that Lean can run the machine.
    pub computable: bool,
    /// The type of the actions, when the spec names it.
    pub action: Option<String>,
    /// Each enumeration the walks need, with the list of its values: a type of `types` whose
    /// constructors take no argument, when the spec takes a function of it, quantifies over it or
    /// states a stable property, and `Bool` when the spec takes a function of it.
    pub listed: Vec<(String, String)>,
}

/// A property that `goal` comes to hold for good, from each state where `initial` holds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Stable {
    /// The property's name in the spec.
    pub name: String,
    /// Which states a run starts from.
    pub initial: Predicate,
    /// What holds for good on each run, after some point.
    pub goal: Predicate,
}

/// A state predicate a liveness property names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Predicate {
    /// A definition of the spec, by its name in the namespace.
    Named(String),
    /// A term in parentheses, as the spec writes it.
    Term(String),
}

impl Predicate {
    pub(super) fn meant(&self, namespace: &str) -> String {
        match self {
            Self::Term(term) => term.clone(),
            Self::Named(name) => format!("{namespace}.{name}"),
        }
    }
}

/// Where the bounded check takes its actions from.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Actions {
    /// Every constructor of the action type, none taking an argument, as a Lean list.
    /// Lean proves the list complete before the check uses it.
    Constructors(String),
    /// The spec's `<Action>.samples`.
    Samples(String),
}

impl Actions {
    pub(super) fn expression(&self) -> String {
        match self {
            Self::Constructors(_) => self.complete(),
            Self::Samples(samples) => samples.clone(),
        }
    }

    pub(super) fn complete(&self) -> String {
        format!("(FormalBounded.complete {} {})", self.list(), self.proof())
    }

    /// Whether the list holds each action, as a term that Lean decides when it reads the file.
    pub(super) fn every(&self) -> String {
        match self {
            Self::Constructors(_) => " true".to_string(),
            Self::Samples(samples) => format!(
                " (by first | (refine (fun (_ : ∀ a, a ∈ {samples}) => true) ?_; intro a; \
                 cases a <;> simp [{samples}] <;> first | decide +revert | \
                 (rename_i x; cases x <;> simp); done) | exact false)"
            ),
        }
    }

    pub(super) fn list(&self) -> &str {
        match self {
            Self::Constructors(list) | Self::Samples(list) => list,
        }
    }

    pub(super) fn proof(&self) -> String {
        match self {
            Self::Constructors(_) => "(by intro a; cases a <;> simp)".to_string(),
            Self::Samples(samples) => {
                format!(
                    "(by intro a; cases a <;> simp [{samples}] <;> \
                     first | decide +revert | (rename_i x; cases x <;> simp))"
                )
            }
        }
    }
}

impl Machine {
    pub(super) fn runs(&self) -> bool {
        !self.invariants.is_empty()
    }

    /// The state after a list of actions.
    pub(super) fn run(&self, namespace: &str) -> String {
        let noncomputable = if self.computable {
            ""
        } else {
            "noncomputable "
        };
        format!(
            "{noncomputable}def _root_.{namespace}.run := List.foldl _root_.{namespace}.step _root_.{namespace}.init"
        )
    }

    /// What formal adds after the spec: `run`, and one property per invariant.
    pub(super) fn definitions(&self, namespace: &str) -> String {
        let mut lines = vec![self.run(namespace)];
        lines.extend(self.invariants.iter().map(|invariant| {
            format!(
                "def _root_.{namespace}.{invariant}.{ALWAYS} : Prop := \
                 ∀ actions, _root_.{namespace}.{invariant} (_root_.{namespace}.run actions)"
            )
        }));
        lines.join("\n")
    }
}

pub(super) fn init_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"{COMMAND_START}{DEFINITION}init\s*:\s*({IDENTIFIER})\s*(?::=|where)")
    })
}

fn declared_type_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"(?m)^[ \t]*(?:inductive|structure)\s+({IDENTIFIER})")
    })
}

pub(super) fn plain_structure_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"(?m)^[ \t]*structure\s+({IDENTIFIER})\s[^(\[{{⦃:]*?\bwhere\b")
    })
}

pub(super) fn derived(code: &str, types: &[String], namespace: &str) -> Vec<(String, String)> {
    static NEXT: OnceLock<Regex> = OnceLock::new();
    static CLAUSE: OnceLock<Regex> = OnceLock::new();
    static STANDALONE: OnceLock<Regex> = OnceLock::new();
    let next = pattern(&NEXT, || {
        r"(?m)^[ \t]*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(?:inductive|structure|class|def|abbrev|theorem|instance|namespace|end|section|open|deriving[ \t]+instance|@\[|#)\b"
            .to_string()
    });
    let clause = pattern(&CLAUSE, || r"(?m)\bderiving[ \t]+([^\n]+)$".to_string());
    let standalone = pattern(&STANDALONE, || {
        r"(?m)^[ \t]*deriving[ \t]+instance[ \t]+([^\n]+?)[ \t]+for[ \t]+([^\n]+)$".to_string()
    });
    let last = |name: &str| {
        name.trim()
            .rsplit('.')
            .next()
            .unwrap_or_default()
            .to_string()
    };
    let split = |list: &str| -> Vec<String> { list.split(',').map(last).collect() };
    let mut found = Vec::new();
    for declared in types {
        let header = Regex::new(&format!(
            r"(?m)^[ \t]*(?:inductive|structure)\s+{}\b",
            regex::escape(declared)
        ))
        .expect("the pattern is built from an identifier");
        let Some(start) = header.find(code) else {
            continue;
        };
        let rest = &code[start.end()..];
        let body = &rest[..next.find(rest).map_or(rest.len(), |end| end.start())];
        for classes in clause.captures_iter(body) {
            found.extend(
                split(&classes[1])
                    .into_iter()
                    .map(|class| (declared.clone(), class)),
            );
        }
    }
    for line in standalone.captures_iter(code) {
        for named in line[2].split(',').map(str::trim) {
            let own = named
                .strip_prefix(&format!("{namespace}."))
                .unwrap_or(named);
            if let Some(declared) = types.iter().find(|declared| *declared == own) {
                found.extend(
                    split(&line[1])
                        .into_iter()
                        .map(|class| (declared.clone(), class)),
                );
            }
        }
    }
    found
}

fn constructors(code: &str, action: &str) -> Option<Vec<String>> {
    let header = Regex::new(&format!(
        r"(?m)^[ \t]*inductive\s+{}(?:\s*:\s*Type)?(?:\s+where)?[ \t]*(.*)$",
        regex::escape(action)
    ))
    .expect("the pattern is built from literals");
    let found = header.captures(code)?;
    let mut cases = found[1].to_string();
    for line in code[found.get(0)?.end()..].lines().skip(1) {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with(['(', '{', '[', '⦃', ':']) {
            return None;
        }
        if !line.starts_with('|') {
            break;
        }
        cases.push(' ');
        cases.push_str(line);
    }
    let cases = cases.split(" deriving ").next().unwrap_or_default();
    let names: Vec<String> = cases
        .split('|')
        .map(str::trim)
        .filter(|case| !case.is_empty())
        .map(ToString::to_string)
        .collect();
    let all_plain = names.iter().all(|name| identifier_pattern().is_match(name));
    (all_plain && !names.is_empty()).then_some(names)
}

fn action_type(
    code: &str,
    blocks: &[(String, usize, usize)],
    state: &str,
    namespace: &str,
) -> Option<String> {
    let qualified = format!(r"((?:{IDENTIFIER}\.)*{IDENTIFIER})");
    let arrow = Regex::new(&format!(
        r"{COMMAND_START}{DEFINITION}step\s*(?:\(\s*{IDENTIFIER}\s*:\s*{state}\s*\)\s*)?:\s*(?:{state}\s*→\s*)?{qualified}\s*→\s*{state}"
    ))
    .expect("the pattern is built from literals");
    let binders = Regex::new(&format!(
        r"{COMMAND_START}{DEFINITION}step\s*\(\s*{IDENTIFIER}\s*:\s*{state}\s*\)\s*\(\s*{IDENTIFIER}\s*:\s*{qualified}\s*\)\s*:\s*{state}"
    ))
    .expect("the pattern is built from literals");
    let action = captured_in_block(&arrow, code, blocks)
        .into_iter()
        .chain(captured_in_block(&binders, code, blocks))
        .next()?;
    let prefix = format!("{namespace}.");
    Some(
        action
            .strip_prefix(&prefix)
            .map_or(action.clone(), ToString::to_string),
    )
}

pub(super) fn computable(code: &str, blocks: &[(String, usize, usize)]) -> bool {
    let marked = definition_pattern().captures_iter(code).any(|found| {
        let whole = found.get(0).map_or(0..0, |whole| whole.range());
        ["init", "step"].contains(&&found[1])
            && in_block(blocks, whole.start)
            && found[0].contains("noncomputable")
    });
    !marked && !noncomputable_section_pattern().is_match(code)
}

fn noncomputable_section_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"{COMMAND_START}noncomputable\s+section\b")
    })
}

fn states_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"{COMMAND_START}{DEFINITION}states\s*:\s*Nat\s*:=\s*([^\n]*)")
    })
}

pub(super) fn declared_states(
    path: &Path,
    masked: &str,
    blocks: &[(String, usize, usize)],
) -> Result<u32, SpecError> {
    let Some(value) = captured_in_block(states_pattern(), masked, blocks)
        .into_iter()
        .next()
    else {
        return Ok(NATIVE_BUDGET);
    };
    let value = value.trim().to_string();
    let digits = !value.is_empty() && value.chars().all(|c| c.is_ascii_digit() || c == '_');
    digits
        .then(|| value.replace('_', "").parse().ok())
        .flatten()
        .ok_or_else(|| SpecError::States {
            path: path.to_path_buf(),
            value,
        })
}

fn depth_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"{COMMAND_START}{DEFINITION}depth\s*:\s*Nat\s*:=")
    })
}

fn plain_values(masked: &str, declared: &str, namespace: &str) -> Option<String> {
    let names: Vec<String> = constructors(masked, declared)?
        .iter()
        .map(|name| format!("{namespace}.{declared}.{name}"))
        .collect();
    Some(format!("[{}]", names.join(", ")))
}

fn takes_a_function(masked: &str, declared: &str, namespace: &str) -> bool {
    let name = format!(
        r"(?:{}\.)?{}",
        regex::escape(namespace),
        regex::escape(declared)
    );
    Regex::new(&format!(
        r"(?:^|[^\w.]){name}\s*(?:→|->)|[∀∃][^,∀∃]*:\s*{name}\s*[,)]"
    ))
    .expect("the pattern is built from literals")
    .is_match(masked)
}

pub(super) fn listed(
    masked: &str,
    types: &[String],
    every: bool,
    namespace: &str,
) -> Vec<(String, String)> {
    static STEP: OnceLock<Regex> = OnceLock::new();
    static BOOL: OnceLock<Regex> = OnceLock::new();
    let step = pattern(&STEP, || {
        format!(r"{COMMAND_START}{DEFINITION}step\b[^|=]*")
    });
    let bool = pattern(&BOOL, || r"(?:^|[^\w.])Bool\s*(?:→|->)".to_string());
    let read = step.replace_all(masked, "");
    let flags = bool
        .is_match(&read)
        .then(|| ("Bool".to_string(), "[false, true]".to_string()));
    types
        .iter()
        .filter(|declared| every || takes_a_function(&read, declared, namespace))
        .filter_map(|declared| {
            Some((
                format!("{namespace}.{declared}"),
                plain_values(masked, declared, namespace)?,
            ))
        })
        .chain(flags)
        .collect()
}

pub(super) fn machine(
    masked: &str,
    code: &str,
    blocks: &[(String, usize, usize)],
    defined: &HashMap<&str, bool>,
    namespace: &str,
    stated: &[(&str, usize)],
) -> Option<Machine> {
    if defined.get("step") != Some(&true) {
        return None;
    }
    let init = captured_in_block(init_pattern(), masked, blocks)
        .into_iter()
        .next();
    let written = match &init {
        Some(state) => state.clone(),
        None => step_state(masked, blocks)?,
    };
    let state = regex::escape(&written);
    let action = action_type(masked, blocks, &state, namespace);
    let actions = action.as_ref().and_then(|action| {
        plain_values(masked, action, namespace)
            .map(Actions::Constructors)
            .or_else(|| {
                (defined.get(format!("{action}.samples").as_str()) == Some(&true))
                    .then(|| Actions::Samples(format!("{namespace}.{action}.samples")))
            })
    });
    let depth = if found_in_block(depth_pattern(), masked, blocks) {
        format!("{namespace}.depth")
    } else {
        DEFAULT_DEPTH.to_string()
    };
    let invariant = Regex::new(&format!(
        r"{COMMAND_START}{DEFINITION}({IDENTIFIER})\s*(?::\s*{state}\s*→|\(\s*{IDENTIFIER}\s*:\s*{state}\s*\)\s*:)\s*Prop\s*:="
    ))
    .expect("the pattern is built from literals");
    let invariants = if init.is_some() {
        captured_in_block(&invariant, masked, blocks)
    } else {
        Vec::new()
    };
    let liveness: Vec<Liveness> = stated
        .iter()
        .filter_map(|(name, end)| liveness(name, declaration(code, *end), namespace))
        .collect();
    let served: Vec<Served> = stated
        .iter()
        .filter_map(|(name, end)| served(name, declaration(code, *end), namespace))
        .collect();
    let reachable: Vec<(String, Predicate)> = stated
        .iter()
        .filter_map(|(name, end)| {
            let goal = reachable(declaration(code, *end), namespace)?;
            Some(((*name).to_string(), goal))
        })
        .collect();
    let stable: Vec<Stable> = stated
        .iter()
        .filter_map(|(name, end)| stable(name, declaration(code, *end), namespace))
        .collect();
    let temporal = liveness.len() + served.len() + reachable.len() + stable.len();
    if invariants.is_empty() && temporal == 0 {
        return None;
    }
    let types = captured_in_block(declared_type_pattern(), masked, blocks);
    let declared = definitions_of(masked, namespace);
    let property = |name: &String| {
        invariants.contains(name) || stated.iter().any(|(stated, _)| stated == name)
    };
    let own: Vec<String> = declared
        .iter()
        .filter(|(name, text)| property(name) && bounds_a_quantifier(text))
        .map(|(name, _)| name.clone())
        .collect();
    let mut ranged = own.clone();
    ranged.extend(
        naming(&declared, namespace, own)
            .into_iter()
            .filter(property),
    );
    let (conditions, through): (Vec<String>, _) =
        naming(&declared, namespace, vec!["step".to_string()])
            .into_iter()
            .partition(|name| invariants.contains(name));
    Some(Machine {
        following: conditions.clone(),
        conditions,
        through,
        ranged,
        invariants,
        listed: listed(masked, &types, !stable.is_empty(), namespace),
        derived: derived(masked, &types, namespace),
        types,
        structures: captured_in_block(plain_structure_pattern(), masked, blocks),
        actions,
        depth,
        states: NATIVE_BUDGET,
        served,
        liveness,
        reachable,
        stable,
        state: written,
        init: init.is_some(),
        computable: computable(masked, blocks),
        action,
    })
}

pub(super) fn predicate(argument: &str, namespace: &str) -> Option<Predicate> {
    if parenthesized(argument).is_some() {
        return Some(Predicate::Term(argument.to_string()));
    }
    let named = argument
        .strip_prefix(&format!("{namespace}."))
        .unwrap_or(argument);
    identifier_pattern()
        .is_match(named)
        .then(|| Predicate::Named(named.to_string()))
}

pub(super) fn reachable(body: &str, namespace: &str) -> Option<Predicate> {
    let words = arguments(body)?;
    let ["Temporal.reachable", init, step, goal] = words.as_slice() else {
        return None;
    };
    (own(init, "init", namespace) && own(step, "step", namespace))
        .then(|| predicate(goal, namespace))?
}

pub(super) fn stable(name: &str, body: &str, namespace: &str) -> Option<Stable> {
    let words = arguments(body)?;
    let ["Temporal.stable", initial, step, goal] = words.as_slice() else {
        return None;
    };
    own(step, "step", namespace).then_some(())?;
    Some(Stable {
        name: name.to_string(),
        initial: predicate(initial, namespace)?,
        goal: predicate(goal, namespace)?,
    })
}

fn step_state(code: &str, blocks: &[(String, usize, usize)]) -> Option<String> {
    captured_in_block(step_state_pattern(), code, blocks)
        .into_iter()
        .next()
}

fn step_state_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(
            r"{COMMAND_START}{DEFINITION}step\s*(?:\(\s*{IDENTIFIER}\s*:|:)\s*({IDENTIFIER})\s*[)→]"
        )
    })
}

pub(super) fn sampled_types(defined: &HashMap<&str, bool>) -> Vec<String> {
    let mut types: Vec<String> = defined
        .iter()
        .filter(|(_, inside)| **inside)
        .filter_map(|(name, _)| name.strip_suffix(".samples"))
        .filter(|name| identifier_pattern().is_match(name))
        .map(ToString::to_string)
        .collect();
    types.sort();
    types
}

impl LeanSpec {
    pub(super) fn kept_by_steps<'a>(&self, invariants: &[&'a str]) -> Vec<&'a str> {
        invariants
            .iter()
            .copied()
            .filter(|name| !self.is_condition(name))
            .collect()
    }

    /// The conditions on the next step that follow from the other invariants. At first these are all
    /// the invariants whose text reaches `step`.
    #[must_use]
    pub fn conditions(&self) -> Vec<&str> {
        self.machine
            .iter()
            .flat_map(|machine| &machine.following)
            .map(String::as_str)
            .collect()
    }

    /// This spec, where a step keeps each invariant but the conditions in `left`.
    #[must_use]
    pub fn with_conditions(&self, left: &[&str]) -> Self {
        let mut spec = self.clone();
        if let Some(machine) = &mut spec.machine {
            machine
                .following
                .retain(|name| left.contains(&name.as_str()));
        }
        spec
    }

    pub(super) fn is_condition(&self, name: &str) -> bool {
        self.machine
            .iter()
            .flat_map(|machine| &machine.following)
            .any(|condition| condition == name)
    }

    pub(super) fn conjunction(&self, invariants: &[&str], state: &str) -> String {
        if invariants.is_empty() {
            return "True".to_string();
        }
        invariants
            .iter()
            .map(|name| format!("_root_.{}.{name} {state}", self.namespace))
            .collect::<Vec<_>>()
            .join(" ∧ ")
    }
}

#[cfg(test)]
mod tests {
    use super::{
        super::testing::{
            COUNTER,
            FLIP,
            LIVE,
            demo,
            parse,
        },
        *,
    };

    #[test]
    fn a_stable_property_makes_a_machine_of_a_step_without_an_init() {
        let spec = parse(FLIP).expect("it parses");
        let machine = spec.machine.as_ref().expect("a machine");
        assert_eq!(
            machine.stable,
            [Stable {
                name: "settles".to_string(),
                initial: Predicate::Term("(fun _ => True)".to_string()),
                goal: Predicate::Named("done".to_string()),
            }]
        );
        assert_eq!(machine.invariants, Vec::<String>::new());
        assert_eq!(spec.explorable(), ["Flip.settles"]);
        let line = spec.exploration(&["Flip.settles"]).lean_code;
        assert!(
            line.contains(
                "(FormalLasso.stable (FormalAll.starts State (fun formal_s => decide ((fun _ => True) formal_s)) 100000) Flip.step (FormalBounded.complete Flip.Action.samples (by intro a; cases a <;> simp [Flip.Action.samples] <;> first | decide +revert | (rename_i x; cases x <;> simp))) (fun s => decide (Flip.done s)) 10 100000)"
            ),
            "{line}"
        );
    }

    #[test]
    fn a_condition_reaches_step_itself_or_through_a_definition() {
        let conditions = |added: &str| {
            let source =
                COUNTER.replace("def init_is_zero", &format!("{added}\n\ndef init_is_zero"));
            let spec = parse(&source).expect("it parses");
            let found: Vec<String> = spec.conditions().into_iter().map(String::from).collect();
            found
        };
        let stated = |body: &str| conditions(&format!("def kept (s : State) : Prop := {body}"));
        assert_eq!(stated("∀ a, step s a = s"), ["kept"]);
        assert_eq!(stated("∀ a, Counter.step s a = s"), ["kept"]);
        assert_eq!(stated("∀ a, _root_.Counter.step s a = s"), ["kept"]);
        assert_eq!(stated("s.step = 0"), Vec::<String>::new());
        assert_eq!(stated("Other.step s = 0"), Vec::<String>::new());
        assert_eq!(stated("step' s = 0"), Vec::<String>::new());
        let counted = COUNTER
            .replace("count : Nat", "count : Nat\n  step : Nat")
            .replace("⟨0⟩", "{ count := 0, step := 0 }");
        assert_eq!(
            parse(&counted).expect("it parses").conditions(),
            Vec::<&str>::new()
        );
        assert_eq!(
            conditions(
                "def even' (s : State) : Prop := step s .inc = s\n\ndef even (s : State) : Prop := s.count = 0"
            ),
            ["even'"]
        );
        assert_eq!(
            conditions(
                "def moves (s : State) (a : Action) : Prop := step s a = s\n\ndef kept (s : State) : Prop := ∀ a, moves s a"
            ),
            ["kept"]
        );
    }

    #[test]
    fn an_init_and_a_step_make_a_machine_and_each_invariant_a_property() {
        let spec = parse(COUNTER).expect("it parses");
        assert_eq!(
            spec.machine,
            Some(Machine {
                invariants: vec!["count_below_three".to_string()],
                conditions: Vec::new(),
                following: Vec::new(),
                through: Vec::new(),
                ranged: Vec::new(),
                types: vec!["Action".to_string(), "State".to_string()],
                structures: vec!["State".to_string()],
                derived: Vec::new(),
                actions: Some(Actions::Constructors(
                    "[Counter.Action.inc, Counter.Action.reset]".to_string()
                )),
                depth: "10".to_string(),
                states: 2_000_000,
                served: Vec::new(),
                liveness: Vec::new(),
                reachable: Vec::new(),
                stable: Vec::new(),
                state: "State".to_string(),
                init: true,
                computable: true,
                action: Some("Action".to_string()),
                listed: Vec::new(),
            })
        );
        assert_eq!(
            spec.properties,
            ["Counter.init_is_zero", "Counter.count_below_three.always"]
        );
        assert!(
            spec.source.ends_with(
                "def _root_.Counter.run := List.foldl _root_.Counter.step _root_.Counter.init\ndef _root_.Counter.count_below_three.always : Prop := ∀ actions, _root_.Counter.count_below_three (_root_.Counter.run actions)\n"
            ),
            "{}",
            spec.source
        );
        assert_eq!(demo().machine, None);
        assert!(!demo().source.contains("def run"));
    }

    #[test]
    fn a_machine_whose_invariants_are_its_only_properties_is_a_spec() {
        let spec = parse(&COUNTER.replace("def init_is_zero : Prop := init.count = 0\n", ""))
            .expect("it parses");
        assert_eq!(spec.properties, ["Counter.count_below_three.always"]);
    }

    #[test]
    fn a_machine_in_an_unclosed_namespace_still_names_its_properties_from_the_root() {
        let spec = parse(&COUNTER.replace("\nend Counter\n", "\n")).expect("it parses");
        assert!(
            spec.source.contains(
                "def _root_.Counter.count_below_three.always : Prop := ∀ actions, _root_.Counter.count_below_three (_root_.Counter.run actions)"
            ),
            "{}",
            spec.source
        );
    }

    #[test]
    fn an_init_and_a_step_without_an_invariant_are_no_machine() {
        let text = "namespace Old\n\ndef init : Nat := 0\n\ndef step (n : Nat) : Nat := n + 1\n\ndef run : Nat := 1\n\ndef step_grows : Prop := ∀ n, n < step n\n\nend Old\n";
        let spec = parse(text).expect("it parses");
        assert_eq!(spec.machine, None);
        assert_eq!(spec.properties, ["Old.step_grows"]);
        assert_eq!(spec.source, text);
    }

    #[test]
    fn an_invariant_may_take_its_state_as_a_binder_and_carry_attributes() {
        let spec = parse(
            &COUNTER
                .replace(
                    "def count_below_three : State → Prop := fun s => s.count < 3",
                    "@[simp] def count_below_three (s : State) : Prop := s.count < 3",
                )
                .replace("def init : State := ⟨0⟩", "abbrev init : State := ⟨0⟩"),
        )
        .expect("it parses");
        assert_eq!(
            spec.properties,
            ["Counter.init_is_zero", "Counter.count_below_three.always"]
        );
    }

    #[test]
    fn actions_with_arguments_come_from_samples_and_a_spec_may_set_the_depth() {
        let with_samples = parse(
            &COUNTER
                .replace("  | inc\n", "  | add (n : Nat)\n")
                .replace("  | .inc => ⟨s.count + 1⟩", "  | .add n => ⟨s.count + n⟩")
                .replace(
                    "end Counter",
                    "def Action.samples : List Action := [.add 1, .reset]\n\ndef depth : Nat := 4\n\nend Counter",
                ),
        )
        .expect("it parses");
        let machine = with_samples.machine.expect("a machine");
        assert_eq!(
            machine.actions,
            Some(Actions::Samples("Counter.Action.samples".to_string()))
        );
        assert_eq!(machine.depth, "Counter.depth");
        let without = parse(
            &COUNTER
                .replace("  | inc\n", "  | add (n : Nat)\n")
                .replace("  | .inc => ⟨s.count + 1⟩", "  | .add n => ⟨s.count + n⟩"),
        )
        .expect("it parses");
        assert_eq!(without.machine.as_ref().expect("a machine").actions, None);
        assert_eq!(without.explorable(), Vec::<String>::new());
    }

    #[test]
    fn every_constructor_counts_across_blank_lines_comments_and_one_line_headers() {
        let with_jump = |actions: &str| {
            parse(
                &COUNTER
                    .replace("inductive Action where\n  | inc\n  | reset\n", actions)
                    .replace("  | .reset => ⟨0⟩", "  | .reset => ⟨0⟩\n  | .jump => ⟨5⟩"),
            )
            .expect("it parses")
            .machine
            .expect("a machine")
            .actions
        };
        let all = Some(Actions::Constructors(
            "[Counter.Action.inc, Counter.Action.reset, Counter.Action.jump]".to_string(),
        ));
        for actions in [
            "inductive Action where\n  | inc\n  | reset\n\n  | jump\n",
            "inductive Action where\n  | inc\n  | reset\n  -- the jump\n  | jump\n",
            "inductive Action where\n  | inc\n  | reset\n  /-- the jump -/\n  | jump\n",
            "inductive Action where | inc | reset | jump\n",
            "inductive Action\n  | inc\n  | reset\n  | jump\n  deriving Repr\n",
        ] {
            assert_eq!(with_jump(actions), all, "{actions}");
        }
    }

    #[test]
    fn a_step_with_two_binders_or_a_qualified_action_names_its_actions() {
        for step in [
            "def step (s : State) (a : Action) : State :=\n  match a with",
            "def step (s : State) : Counter.Action → State",
            "def step : State → Action → State",
        ] {
            let spec = parse(&COUNTER.replace("def step (s : State) : Action → State", step))
                .expect("it parses");
            assert_eq!(
                spec.machine.expect("a machine").actions,
                Some(Actions::Constructors(
                    "[Counter.Action.inc, Counter.Action.reset]".to_string()
                )),
                "{step}"
            );
        }
    }

    #[test]
    fn only_a_depth_of_type_nat_is_the_depth() {
        let helper = parse(&COUNTER.replace(
            "end Counter",
            "def depth (s : State) : Nat := s.count\n\nend Counter",
        ))
        .expect("it parses");
        assert_eq!(helper.machine.expect("a machine").depth, "10");
        let set = parse(&COUNTER.replace("end Counter", "def depth : Nat := 4\n\nend Counter"))
            .expect("it parses");
        assert_eq!(set.machine.expect("a machine").depth, "Counter.depth");
    }

    #[test]
    fn a_walk_lists_the_values_of_each_type_that_a_function_takes() {
        let listed = |field: &str, bound: &str| {
            let source = format!(
                "namespace Named\n\ninductive Node where\n  | left\n  | right\n\ninductive Box where\n  | full (n : Nat)\n\nstructure State where\n  at_ : {field}\n\ninductive Action where\n  | go\n\ndef step (s : State) : Action → State\n  | .go => s\n\ndef init : State := start\n\ndef good (s : State) : Prop := {bound}\n\nend Named\n"
            );
            parse(&source)
                .expect("it parses")
                .machine
                .expect("a machine")
                .listed
        };
        let node = vec![(
            "Named.Node".to_string(),
            "[Named.Node.left, Named.Node.right]".to_string(),
        )];
        let action = vec![("Named.Action".to_string(), "[Named.Action.go]".to_string())];
        let flags = vec![("Bool".to_string(), "[false, true]".to_string())];
        assert_eq!(listed("Node → Bool", "True"), node);
        assert_eq!(listed("Nat → Named.Node → Bool", "True"), node);
        assert_eq!(listed("Bool", "∀ a b : Node, a = b"), node);
        assert_eq!(listed("Node", "True"), []);
        assert_eq!(listed("Box → Bool", "True"), []);
        assert_eq!(listed("Action → Bool", "True"), action);
        assert_eq!(listed("Bool → Nat", "True"), flags);
        assert_eq!(listed("Bool", "True"), []);
    }

    #[test]
    fn a_noncomputable_step_makes_run_noncomputable() {
        let spec =
            parse(&COUNTER.replace("def step", "noncomputable def step")).expect("it parses");
        assert!(
            spec.source.contains("noncomputable def _root_.Counter.run"),
            "{}",
            spec.source
        );
    }

    #[test]
    fn a_goal_keeps_its_strings_and_a_string_adds_no_definition() {
        let spec = parse(&LIVE.replace(
            "end Live",
            "def label : String := r#\"a \" def raw \" b\"#\n\ndef shown : Prop := Temporal.reachable init step (fun s => toString s.count = \"2 def fake\")\n\nend Live",
        ))
        .expect("it parses");
        let machine = spec.machine.as_ref().expect("a machine");
        assert!(
            machine.reachable.contains(&(
                "shown".to_string(),
                Predicate::Term("(fun s => toString s.count = \"2 def fake\")".to_string())
            )),
            "{:?}",
            machine.reachable
        );
        assert!(
            spec.definitions
                .iter()
                .all(|name| !name.ends_with("fake") && !name.ends_with("raw")),
            "{:?}",
            spec.definitions
        );
        let refused = parse("namespace Bad\n\nabbrev p : Prop := \"yes\" = \"yes\"\n\nend Bad\n");
        let said = refused.err().map_or_default(|e| e.to_string());
        assert!(said.contains("\"yes\" = \"yes\""), "{said}");
    }

    #[test]
    fn an_invariant_after_another_command_on_its_line_is_found() {
        let spec = parse(&COUNTER.replace(
            "def count_below_three : State → Prop := fun s => s.count < 3",
            "section Inv def count_below_three : State → Prop := fun s => s.count < 3 end Inv",
        ))
        .expect("it parses");
        assert!(
            spec.properties
                .contains(&"Counter.count_below_three.always".to_string()),
            "{:?}",
            spec.properties
        );
    }

    #[test]
    fn a_step_in_a_noncomputable_section_on_its_line_makes_run_noncomputable() {
        let spec = parse(&COUNTER.replace(
            "def step (s : State) : Action → State\n  | .inc => ⟨s.count + 1⟩\n  | .reset => ⟨0⟩",
            "noncomputable section def step (s : State) (a : Action) : State := match a with | .inc => ⟨s.count + 1⟩ | .reset => ⟨0⟩ end",
        ))
        .expect("it parses");
        assert!(
            spec.source.contains("noncomputable def _root_.Counter.run"),
            "{}",
            spec.source
        );
    }

    #[test]
    fn a_reachability_property_alone_makes_a_machine() {
        let spec = parse(
            "import Formal.Temporal\nnamespace R\ninductive Action where\n  | up\ndef init : Nat := 0\ndef step (n : Nat) : Action → Nat\n  | .up => n + 1\ndef three : Prop := Temporal.reachable init step (fun n => n = 3)\nend R\n",
        )
        .expect("it parses");
        assert_eq!(spec.explorable(), ["R.three"]);
    }

    #[test]
    fn a_machine_may_write_its_states_on_the_next_line() {
        for written in [
            "def states : Nat :=\n  5000000",
            "def states : Nat := -- five million\n  5000000",
        ] {
            let spec = parse(&COUNTER.replace("end Counter", &format!("{written}\n\nend Counter")))
                .expect("it parses");
            assert_eq!(spec.native_budget(), 5_000_000, "{written}");
        }
    }

    #[test]
    fn a_machine_whose_states_does_not_fit_is_refused_with_the_largest_it_takes() {
        let refused = parse(&COUNTER.replace(
            "end Counter",
            "def states : Nat := 5000000000\n\nend Counter",
        ));
        let Err(error @ SpecError::States { .. }) = refused else {
            panic!("refused for its states, got {refused:?}");
        };
        assert!(error.to_string().contains("4294967295"), "{error}");
    }

    #[test]
    fn a_machine_whose_states_is_not_a_numeral_is_refused() {
        let refused = parse(&COUNTER.replace(
            "end Counter",
            "def states : Nat := 2 * 1000000\n\nend Counter",
        ));
        assert!(
            matches!(&refused, Err(SpecError::States { value, .. }) if value == "2 * 1000000"),
            "{refused:?}"
        );
    }

    #[test]
    fn a_spec_without_a_machine_may_define_states_as_it_likes() {
        let spec = parse(
            "namespace Plain\n\ndef states : Nat := 2 * 3\n\ndef six : Prop := states = 6\n\nend Plain\n",
        )
        .expect("it parses");
        assert_eq!(spec.native_budget(), 2_000_000);
    }

    #[test]
    fn a_machine_that_defines_run_is_refused() {
        let refused = parse(&COUNTER.replace(
            "end Counter",
            "def run (actions : List Action) : State := actions.foldl step init\n\nend Counter",
        ));
        assert!(
            matches!(refused, Err(SpecError::MachineRun(_))),
            "{refused:?}"
        );
    }

    #[test]
    fn a_constructor_that_goes_on_past_its_line_is_not_plain() {
        let listed =
            |cases: &str| constructors(&format!("inductive Action where\n{cases}\n"), "Action");
        assert_eq!(listed("  | inc\n  | add\n      (n : Nat)\n  | last"), None);
        assert_eq!(
            listed("  | inc\n  | last\n  deriving Repr"),
            Some(vec!["inc".to_string(), "last".to_string()])
        );
    }
}
