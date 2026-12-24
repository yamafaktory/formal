//! The walk through the states of a machine.

use super::{
    ALWAYS,
    LeanSpec,
    blanked,
    imports::import_lines,
    liveness::{
        Liveness,
        Need,
    },
    machine::{
        Actions,
        Machine,
        NATIVE_BUDGET,
        Predicate,
        STATE_BUDGET,
        Stable,
    },
    search::BOUNDS,
};
use crate::{
    lean_text::{
        imports,
        names_code,
    },
    proof_cache::lean_spec_search_key,
};

pub(super) const EXPLORATION_IMPORT: &str = "FormalWalk";

/// The module that walks a machine: the bounded walk, the random runs past it, the search for a
/// loop and the search for a state. formal compiles it once, and each file that walks a machine
/// imports it.
pub const WALK_SOURCE: &str = include_str!("../../lean/FormalWalk.lean");

const EXPLORATION_MARK: &str = "formal-bounded";

/// How many actions the random runs of a native walk take together, past its depth, when it
/// did not reach every state.
const RANDOM_STEPS: u32 = 1_000_000;

/// How many times the walk's depth each random run goes.
const RUN_LENGTH: u32 = 100;

const LISTED_HELPERS: &str = r"namespace FormalListed

class Listed (κ : Type) where
  values : List κ
  complete : ∀ k, k ∈ values

instance {κ β : Type} [Listed κ] [DecidableEq β] : DecidableEq (κ → β) := fun f g =>
  decidable_of_iff (∀ k ∈ Listed.values, f k = g k)
    ⟨fun h => funext fun k => h k (Listed.complete k), fun h _ _ => h ▸ rfl⟩

instance {κ : Type} [Listed κ] {p : κ → Prop} [DecidablePred p] : Decidable (∀ k, p k) :=
  decidable_of_iff (∀ k ∈ Listed.values, p k) ⟨fun h k => h k (Listed.complete k), fun h k _ => h k⟩

instance {κ : Type} [Listed κ] {p : κ → Prop} [DecidablePred p] : Decidable (∃ k, p k) :=
  decidable_of_iff (∃ k ∈ Listed.values, p k)
    ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k, Listed.complete k, h⟩⟩

end FormalListed";

const LISTED_WALK: &str = r#"namespace FormalListed

instance {κ β : Type} [Listed κ] [Hashable β] : Hashable (κ → β) :=
  ⟨fun f => hash (Listed.values.map f)⟩

instance {κ β : Type} [Listed κ] [Repr κ] [Repr β] : Repr (κ → β) :=
  ⟨fun f _ => "(fun " ++ " ".intercalate
    (Listed.values.map fun k => s!"| {reprStr k} => {(repr (f k)).pretty 1000000000}") ++ ")"⟩

instance {κ : Type} [Listed κ] : FormalAll.All κ :=
  ⟨(Listed.values : List κ).length, fun _ => Listed.values⟩

instance {κ β : Type} [Listed κ] [DecidableEq κ] [FormalAll.All β] : FormalAll.All (κ → β) :=
  ⟨FormalAll.All.size β ^ (Listed.values : List κ).length, fun _ =>
    (FormalAll.tables (FormalAll.All.all ()) (Listed.values : List κ).length).map fun v k =>
      v[Listed.values.idxOf k]'(List.idxOf_lt_length_of_mem (Listed.complete k))⟩

end FormalListed"#;

const IDLE: &str = "step";

/// What the bounded check found for one invariant.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub enum Explored {
    /// A list of actions after which the invariant does not hold: a shortest one from the walk,
    /// or one without a loop from a random run past it.
    Falsified(String),
    /// A run the liveness property fails on: these actions, then the loop forever.
    Lasso {
        /// The actions to the loop, as Lean prints them.
        prefix: String,
        /// The actions the loop repeats, as Lean prints them.
        cycle: String,
    },
    /// A run from `start` on which a stable property fails again and again: these actions,
    /// then the loop forever.
    Unstable {
        /// The state the run starts from, as Lean prints it.
        start: String,
        /// The actions to the loop, as Lean prints them.
        prefix: String,
        /// The actions the loop repeats, as Lean prints them.
        cycle: String,
    },
    /// A liveness property the check did not refute on a walk that missed part of the
    /// machine: cut at its depth or its state budget, or without a fair action.
    Unsettled,
    /// A shortest list of actions to a state the reachability property asks for.
    Reached(String),
    /// No state the walk reached satisfies the reachability property.
    Unreached {
        /// Whether the walk reached every state, with every action.
        settled: bool,
        /// How deep the check explored.
        depth: u32,
        /// How many distinct states it reached.
        states: u32,
    },
    /// The actions that change no state the walk reached.
    Idle {
        /// The actions, as Lean prints them.
        actions: Vec<String>,
        /// How deep the check explored.
        depth: u32,
        /// How many distinct states it reached.
        states: u32,
    },
    /// The invariant holds in every state reached within `depth` actions, or the
    /// liveness property holds on every reachable state.
    Bounded {
        /// How deep the check explored.
        depth: u32,
        /// How many distinct states it reached.
        states: u32,
        /// How many random runs from `init` went on past the walk without breaking the invariant.
        runs: u32,
        /// How many actions each of those runs took.
        steps: u32,
    },
}

impl Explored {
    /// Whether the interpreter's state budget may have stopped the walk that gave this answer,
    /// so that a native walk could answer more.
    #[must_use]
    pub fn cut(&self) -> bool {
        match self {
            Self::Unsettled => true,
            Self::Bounded { states, .. }
            | Self::Unreached { states, .. }
            | Self::Idle { states, .. } => *states > STATE_BUDGET,
            _ => false,
        }
    }
}

/// An invariant the bounded check found to hold in every state up to its depth.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Bound {
    /// The property, as `<namespace>.<name>.always`.
    pub id: String,
    /// How deep the check explored.
    pub depth: u32,
    /// How many distinct states it reached.
    pub states: u32,
    /// How many random runs from `init` went on past the walk, none when the walk reached
    /// every state.
    pub runs: u32,
    /// How many actions each of those runs took.
    pub steps: u32,
}

/// The file that explores a machine to a bound, and the id each of its lines answers.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Exploration {
    /// The file, ready for Lean.
    pub lean_code: String,
    /// The property each exploration answers, in order.
    pub ids: Vec<String>,
}

/// What the bounded check printed for each property of `exploration`, in order.
///
/// A property is left out when Lean printed nothing for it: its invariant was
/// not decidable, or Lean never ran.
#[must_use]
pub fn read_exploration(exploration: &Exploration, printed: &[&str]) -> Vec<(String, Explored)> {
    exploration
        .ids
        .iter()
        .filter_map(|id| {
            let mark = format!("{EXPLORATION_MARK} {id} ");
            let line = printed
                .iter()
                .find_map(|line| line.strip_prefix(mark.as_str()))?;
            let line = line.trim_end();
            let explored = if let Some(trace) = line.strip_prefix("falsified ") {
                Explored::Falsified(trace.to_string())
            } else if let Some(lasso) = line.strip_prefix("lasso\u{1f}") {
                let (prefix, cycle) = lasso.split_once('\u{1f}')?;
                Explored::Lasso {
                    prefix: prefix.to_string(),
                    cycle: cycle.to_string(),
                }
            } else if let Some(unstable) = line.strip_prefix("unstable\u{1f}") {
                let mut parts = unstable.splitn(3, '\u{1f}');
                Explored::Unstable {
                    start: parts.next()?.to_string(),
                    prefix: parts.next()?.to_string(),
                    cycle: parts.next()?.to_string(),
                }
            } else if line == "unsettled" {
                Explored::Unsettled
            } else if let Some(trace) = line.strip_prefix("reached ") {
                Explored::Reached(trace.to_string())
            } else if let Some(missed) = line.strip_prefix("unreached ") {
                let mut words = missed.split(' ');
                Explored::Unreached {
                    settled: words.next()?.parse().ok()?,
                    depth: words.next()?.parse().ok()?,
                    states: words.next()?.parse().ok()?,
                }
            } else if let Some(idle) = line.strip_prefix("idle ") {
                let mut parts = idle.split('\u{1f}');
                let mut words = parts.next()?.split(' ');
                Explored::Idle {
                    depth: words.next()?.parse().ok()?,
                    states: words.next()?.parse().ok()?,
                    actions: parts.map(ToString::to_string).collect(),
                }
            } else {
                let mut words = line.strip_prefix("bounded ")?.split(' ');
                let mut number = || words.next().map(str::parse);
                Explored::Bounded {
                    depth: number()?.ok()?,
                    states: number()?.ok()?,
                    runs: number().unwrap_or(Ok(0)).ok()?,
                    steps: number().unwrap_or(Ok(0)).ok()?,
                }
            };
            Some((id.clone(), explored))
        })
        .collect()
}

impl LeanSpec {
    fn exploration_of(
        &self,
        machine: &Machine,
        actions: &Actions,
        invariant: &str,
        budget: &str,
        native: bool,
    ) -> String {
        let namespace = &self.namespace;
        let depth = &machine.depth;
        let (instance, decided) = self.decision(invariant);
        let id = format!("{namespace}.{invariant}.{ALWAYS}");
        let (progress, runs, steps) = if native {
            (
                format!("(some \"{EXPLORATION_MARK} {id}\")"),
                format!("({RANDOM_STEPS} / ({RUN_LENGTH} * {depth}))"),
                format!("({RUN_LENGTH} * {depth})"),
            )
        } else {
            ("none".to_string(), "0".to_string(), "0".to_string())
        };
        format!(
            "{instance}\n\
             #eval IO.println (FormalBounded.report \"{EXPLORATION_MARK}\" \"{id}\" \
             (FormalBounded.explore {namespace}.init {namespace}.step {} {decided} {depth} {budget} {progress} \
             {runs} {steps}))",
            actions.expression()
        )
    }

    pub(super) fn decided(&self, predicate: &Predicate) -> (Option<String>, String) {
        match predicate {
            Predicate::Term(term) => (None, format!("(fun formal_s => decide ({term} formal_s))")),
            Predicate::Named(name) => {
                let (instance, decided) = self.decision(name);
                (Some(instance), decided)
            }
        }
    }

    fn reach_of(
        &self,
        machine: &Machine,
        actions: &Actions,
        id: &str,
        goal: &Predicate,
        budget: &str,
    ) -> String {
        let namespace = &self.namespace;
        let (instance, decided) = self.decided(goal);
        let meant = goal.meant(namespace);
        let every = matches!(actions, Actions::Constructors(_));
        format!(
            "{}\nnamespace {namespace}\n#eval IO.println (FormalReach.report \"{EXPLORATION_MARK}\" \"{id}\" \
             (FormalReach.search (rfl : _root_.{id} = Temporal.reachable _root_.{namespace}.init _root_.{namespace}.step {meant}) \
             {namespace}.init {namespace}.step {} {every} {decided} {} {budget}))\nend {namespace}",
            instance.unwrap_or_default(),
            actions.expression(),
            machine.depth
        )
    }

    fn idle_of(&self, machine: &Machine, actions: &Actions, budget: &str) -> String {
        let namespace = &self.namespace;
        format!(
            "#eval IO.println (FormalReach.reportIdle \"{EXPLORATION_MARK}\" \"{namespace}.{IDLE}\" \
             (FormalReach.idle {namespace}.init {namespace}.step {} {} {budget}))",
            actions.expression(),
            machine.depth
        )
    }

    /// The proof of the reachability property `id` from `trace`.
    #[must_use]
    pub fn witness(&self, id: &str, trace: &str) -> Option<String> {
        self.reachable_of(id)?;
        if names_code(trace) {
            return None;
        }
        Some(format!(
            "theorem _root_.{id}.holds : _root_.{id} := by\n  unfold _root_.{id} Temporal.reachable\n  refine ⟨{trace}, ?_⟩\n  \
             first | rfl | decide | (({}first | rfl | decide | simp); done) | (simp [{}]; done)\n",
            self.opening(),
            self.definitions.join(", ")
        ))
    }

    pub(super) fn decision(&self, name: &str) -> (String, String) {
        (
            self.decidable(name),
            format!("(fun s => decide ({}.{name} s))", self.namespace),
        )
    }

    pub(super) fn decidable(&self, invariant: &str) -> String {
        let namespace = &self.namespace;
        format!(
            "instance : DecidablePred {namespace}.{invariant} := fun s => by unfold {namespace}.{invariant}; first | (split <;> infer_instance) | infer_instance"
        )
    }

    pub(super) fn explored(&self) -> Option<(&Machine, &Actions)> {
        let machine = self.machine.as_ref()?;
        Some((machine, machine.actions.as_ref()?))
    }

    fn exploration_instances(&self) -> Vec<String> {
        let mut lines = self.listed_values();
        if !lines.is_empty() {
            lines.push(LISTED_WALK.to_string());
        }
        lines.extend(self.bounds());
        lines.extend(self.deriving(
            self.machine.as_ref(),
            &["Repr", "BEq", "Hashable", "DecidableEq"],
            "",
        ));
        lines
    }

    pub(super) fn bounds(&self) -> Option<String> {
        let machine = self.machine.as_ref()?;
        (!machine.ranged.is_empty()).then(|| BOUNDS.to_string())
    }

    fn is_ranged(&self, id: &str) -> bool {
        self.machine.as_ref().is_some_and(|machine| {
            self.invariant_of(id)
                .or_else(|| self.named(id))
                .is_some_and(|name| machine.ranged.iter().any(|ranged| ranged == name))
        })
    }

    pub(super) fn listed_values(&self) -> Vec<String> {
        let listed = self.machine.iter().flat_map(|machine| &machine.listed);
        let instances: Vec<String> = listed
            .map(|(declared, values)| {
                format!(
                    "instance : FormalListed.Listed {declared} := ⟨{values}, by intro k; cases k <;> first | decide | simp⟩"
                )
            })
            .collect();
        if instances.is_empty() {
            return instances;
        }
        [LISTED_HELPERS.to_string()]
            .into_iter()
            .chain(instances)
            .collect()
    }

    fn lasso_of(
        &self,
        machine: &Machine,
        actions: &Actions,
        liveness: &Liveness,
        budget: &str,
    ) -> String {
        let namespace = &self.namespace;
        let mut lines = Vec::new();
        let mut decision = |predicate: &Predicate| {
            let (instance, decided) = self.decided(predicate);
            lines.extend(instance);
            decided
        };
        let start = liveness.start.as_ref().map_or_else(
            || "none".to_string(),
            |start| format!("(some {})", decision(start)),
        );
        let goal = decision(&liveness.goal);
        let only_again: Option<Vec<&str>> = liveness
            .needs
            .iter()
            .map(|need| match need {
                Need::Again(action) => Some(action.as_str()),
                Need::Weak(_) | Need::Strong(_) => None,
            })
            .collect();
        let (search, every, fair) = if let Some(fair) = only_again {
            ("search", String::new(), fair.join(", "))
        } else {
            let needs: Vec<String> = liveness
                .needs
                .iter()
                .map(|need| need.term(&mut decision))
                .collect();
            ("searchFair", actions.every(), needs.join(", "))
        };
        lines.push(format!(
            "namespace {namespace}\n#eval IO.println (FormalLasso.report \"{EXPLORATION_MARK}\" \"{namespace}.{}\" \
             (FormalLasso.{search} {namespace}.init {namespace}.step {}{every} [{fair}] {start} {goal} {} {budget}))\nend {namespace}",
            liveness.name,
            actions.expression(),
            machine.depth
        ));
        lines.join("\n")
    }

    fn stable_line(
        &self,
        machine: &Machine,
        actions: &Actions,
        stable: &Stable,
        budget: &str,
    ) -> String {
        let namespace = &self.namespace;
        let (initial_instance, initial) = self.decided(&stable.initial);
        let (goal_instance, goal) = self.decided(&stable.goal);
        let mut lines: Vec<String> = initial_instance.into_iter().chain(goal_instance).collect();
        lines.push(format!(
            "namespace {namespace}\n#eval IO.println (FormalLasso.reportStable \"{EXPLORATION_MARK}\" \"{namespace}.{}\" \
             (FormalLasso.stable (FormalAll.starts {} {initial} {budget}) {namespace}.step {} {goal} {} {budget}))\nend {namespace}",
            stable.name,
            machine.state,
            actions.complete(),
            machine.depth
        ));
        lines.join("\n")
    }

    fn exploration_line(&self, id: &str, budget: &str, native: bool) -> Option<String> {
        let (machine, actions) = self.explored()?;
        if let Some(invariant) = self.invariant_of(id) {
            return Some(self.exploration_of(machine, actions, invariant, budget, native));
        }
        if let Some(goal) = self.reachable_of(id) {
            return Some(self.reach_of(machine, actions, id, goal, budget));
        }
        if self.named(id) == Some(IDLE) {
            return Some(self.idle_of(machine, actions, budget));
        }
        if let Some(stable) = self.stable_of(id) {
            return Some(self.stable_line(machine, actions, stable, budget));
        }
        Some(self.lasso_of(machine, actions, self.liveness_of(id)?, budget))
    }

    /// How many states a native walk of this spec's machine visits before it stops.
    #[must_use]
    pub fn native_budget(&self) -> u32 {
        self.machine
            .as_ref()
            .map_or(NATIVE_BUDGET, |machine| machine.states)
    }

    /// The cache key of the bounded check of the property `id`, in a native walk or in the
    /// interpreter.
    #[must_use]
    pub fn exploration_key(&self, id: &str, native: bool) -> String {
        let budget = if native {
            self.native_budget()
        } else {
            STATE_BUDGET
        };
        let line = self
            .exploration_line(id, &budget.to_string(), native)
            .unwrap_or_default();
        let instances = self.exploration_instances().join("\n");
        lean_spec_search_key(
            &self.key_source(),
            &format!("{WALK_SOURCE}\n{instances}"),
            &format!("bounded:{line}"),
        )
    }

    pub(super) fn invariant_of<'a>(&self, id: &'a str) -> Option<&'a str> {
        id.strip_prefix(&format!("{}.", self.namespace))
            .and_then(|name| name.strip_suffix(&format!(".{ALWAYS}")))
            .filter(|name| {
                self.machine.as_ref().is_some_and(|machine| {
                    machine.invariants.iter().any(|invariant| invariant == name)
                })
            })
    }

    /// The properties the bounded check can explore, those of a machine whose actions
    /// are known: each invariant, each liveness property, then each
    /// reachability property.
    #[must_use]
    pub fn explorable(&self) -> Vec<String> {
        self.explored().map_or_default(|(machine, _)| {
            let namespace = &self.namespace;
            machine
                .invariants
                .iter()
                .map(|invariant| format!("{namespace}.{invariant}.{ALWAYS}"))
                .chain(
                    machine
                        .liveness
                        .iter()
                        .map(|liveness| format!("{namespace}.{}", liveness.name)),
                )
                .chain(
                    machine
                        .reachable
                        .iter()
                        .map(|(name, _)| format!("{namespace}.{name}")),
                )
                .chain(
                    machine
                        .stable
                        .iter()
                        .map(|stable| format!("{namespace}.{}", stable.name)),
                )
                .collect()
        })
    }

    /// What the idle actions answer for: `<namespace>.step`, on a machine with an `init`
    /// whose actions are known.
    #[must_use]
    pub fn stepped(&self) -> Option<String> {
        self.explored()
            .filter(|(machine, _)| machine.init)
            .map(|_| format!("{}.{IDLE}", self.namespace))
    }

    pub(super) fn exploration_parts(
        &self,
        ids: &[&str],
        budget: &str,
        native: bool,
        printing: Option<&str>,
    ) -> (Vec<String>, Vec<(String, String)>) {
        let spec = self.source.trim_start_matches('\u{feff}');
        let spec_imports = imports(spec);
        let mut prelude = import_lines(
            std::iter::once(EXPLORATION_IMPORT)
                .chain(spec_imports.iter().map(|import| import.module.as_str())),
        );
        prelude.push(blanked(spec, &spec_imports));
        prelude.extend(printing.map(ToString::to_string));
        prelude.extend(self.exploration_instances());
        let (ranged, plain): (Vec<&str>, Vec<&str>) = ids.iter().partition(|id| self.is_ranged(id));
        let lines = plain
            .iter()
            .chain(&ranged)
            .filter_map(|id| {
                Some((
                    (*id).to_string(),
                    self.exploration_line(id, budget, native)?,
                ))
            })
            .collect();
        (prelude, lines)
    }

    /// The file that explores the machine to its depth, once for each property in `ids`.
    #[must_use]
    pub fn exploration(&self, ids: &[&str]) -> Exploration {
        let (mut lines, explored) =
            self.exploration_parts(ids, &STATE_BUDGET.to_string(), false, None);
        let (ids, walks): (Vec<String>, Vec<String>) = explored.into_iter().unzip();
        lines.extend(walks);
        Exploration {
            lean_code: format!("{}\n", lines.join("\n")),
            ids,
        }
    }

    /// Whether formal can walk this machine as a native program: the spec exports no symbol,
    /// and it imports nothing beyond Lean's own libraries.
    #[must_use]
    pub fn compiles(&self) -> bool {
        let own = |module: &str| {
            let root = module.split('.').next().unwrap_or(module);
            ["Init", "Std", "Lean"].contains(&root)
        };
        !self.source.contains("export")
            && imports(self.source.trim_start_matches('\u{feff}'))
                .iter()
                .all(|import| own(&import.module))
    }

    /// The program that explores the machine natively, once for each property in `ids`, or
    /// nothing when the spec exports a symbol.
    #[must_use]
    pub fn exploration_program(&self, ids: &[&str]) -> Option<Exploration> {
        if !self.compiles() {
            return None;
        }
        let (mut lines, explored) = self.exploration_parts(ids, "budget", true, None);
        let mut printed = Vec::new();
        let mut found = Vec::new();
        for (at, (id, line)) in explored.into_iter().enumerate() {
            lines.push(line.replacen(
                "#eval IO.println ",
                &format!("def _root_.formalExplore{at} (budget : Nat) : String := "),
                1,
            ));
            printed.push(format!(
                "  out.putStr (formalExplore{at} budget ++ \"\\x1e\")\n  out.flush"
            ));
            found.push(id);
        }
        lines.push(format!(
            "def main : IO Unit := do\n  \
             let told ← match ← IO.getEnv \"FORMAL_INPUT\" with\n    \
             | some path => IO.FS.readFile path\n    \
             | none => pure \"\"\n  \
             let budget := told.toNat?.getD {NATIVE_BUDGET}\n  \
             let out ← IO.getStdout\n{}",
            printed.join("\n")
        ));
        Some(Exploration {
            lean_code: format!("{}\n", lines.join("\n")),
            ids: found,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{
        super::testing::{
            COUNTER,
            FLIP,
            LIVE,
            parse,
        },
        *,
    };

    #[test]
    fn an_unstable_run_is_read_back_with_its_start() {
        let spec = parse(FLIP).expect("it parses");
        let exploration = spec.exploration(&["Flip.settles"]);
        let printed = [
            "formal-bounded Flip.settles unstable\u{1f}[false, true]\u{1f}[]\u{1f}[Flip.Action.fix 1]\n",
        ];
        assert_eq!(
            read_exploration(&exploration, &printed),
            [(
                "Flip.settles".to_string(),
                Explored::Unstable {
                    start: "[false, true]".to_string(),
                    prefix: "[]".to_string(),
                    cycle: "[Flip.Action.fix 1]".to_string(),
                }
            )]
        );
    }

    #[test]
    fn a_native_walk_defines_each_answer_and_prints_them_from_main() {
        let spec = parse(COUNTER).expect("it parses");
        let ids = ["Counter.count_below_three.always"];
        let program = spec.exploration_program(&ids).expect("a program");
        assert_eq!(program.ids, ids);
        assert!(
            !program.lean_code.contains("#eval"),
            "{}",
            program.lean_code
        );
        assert!(
            program.lean_code.contains(
                "def _root_.formalExplore0 (budget : Nat) : String := (FormalBounded.report \"formal-bounded\" \"Counter.count_below_three.always\""
            ),
            "{}",
            program.lean_code
        );
        assert!(
            program.lean_code.contains(
                " 10 budget (some \"formal-bounded Counter.count_below_three.always\") (1000000 / (100 * 10)) (100 * 10)))"
            ) && program
                .lean_code
                .contains("let budget := told.toNat?.getD 2000000\n"),
            "{}",
            program.lean_code
        );
        assert!(
            program
                .lean_code
                .ends_with("  out.putStr (formalExplore0 budget ++ \"\\x1e\")\n  out.flush\n"),
            "{}",
            program.lean_code
        );
        assert_ne!(
            spec.exploration_key(ids[0], true),
            spec.exploration_key(ids[0], false)
        );
    }

    #[test]
    fn only_a_machine_with_a_range_gets_the_bounds_and_walks_the_range_last() {
        let ids = ["Counter.inside.always", "Counter.count_below_three.always"];
        let with = |property: &str| {
            let text = COUNTER.replace(
                "def init_is_zero",
                &format!("{property}\n\ndef init_is_zero"),
            );
            let spec = parse(&text).expect("the spec parses");
            spec.exploration(&ids)
        };
        let plain = with("def inside (s : State) : Prop := [0, 1].map (fun n => n) = [0, 1]");
        assert!(!plain.lean_code.contains(BOUNDS), "{}", plain.lean_code);
        assert_eq!(plain.ids, ids);
        for range in [
            "def inside (s : State) : Prop := ∃ i, 1 ≤ i ∧ i ≤ s.count + 1",
            "def inside (s : State) : Prop := forall i, 1 <= i -> i < s.count -> i != 3",
        ] {
            let ranged = with(range);
            assert!(ranged.lean_code.contains(BOUNDS), "{range}");
            assert_eq!(ranged.ids, [ids[1], ids[0]], "{range}");
        }
    }

    #[test]
    fn a_goal_that_names_a_range_is_walked_after_the_goals_that_do_not() {
        let text = COUNTER.replace("namespace Counter", "import Formal.Temporal\n\nnamespace Counter").replace(
            "def init_is_zero",
            "def some_below (s : State) : Prop := ∃ l, 1 ≤ l ∧ l ≤ 9 ∧ l = s.count\n\n\
             def named : Prop := Temporal.eventually init step (Temporal.fair .inc) some_below\n\n\
             def plain : Prop := Temporal.eventually init step (Temporal.fair .inc) (fun s => s.count = 9)\n\n\
             def init_is_zero",
        );
        let spec = parse(&text).expect("the spec parses");
        let explored = spec.exploration(&["Counter.named", "Counter.plain"]);
        assert_eq!(explored.ids, ["Counter.plain", "Counter.named"]);
    }

    #[test]
    fn the_exploration_walks_the_machine_once_per_invariant_and_reads_back() {
        let spec = parse(COUNTER).expect("it parses");
        assert_eq!(spec.explorable(), ["Counter.count_below_three.always"]);
        let exploration =
            spec.exploration(&["Counter.count_below_three.always", "Counter.init_is_zero"]);
        assert_eq!(exploration.ids, ["Counter.count_below_three.always"]);
        assert!(exploration.lean_code.starts_with("import FormalWalk\n"));
        assert!(
            exploration
                .lean_code
                .contains("deriving instance Hashable for Counter.State")
        );
        assert!(exploration.lean_code.contains(
            "(FormalBounded.explore Counter.init Counter.step (FormalBounded.complete [Counter.Action.inc, Counter.Action.reset] (by intro a; cases a <;> simp)) (fun s => decide (Counter.count_below_three s)) 10 100000 none 0 0))"
        ));
        let read = read_exploration(
            &exploration,
            &[
                "formal-bounded Counter.count_below_three.always falsified [Counter.Action.inc, Counter.Action.inc, Counter.Action.inc]\n",
            ],
        );
        assert_eq!(
            read,
            [(
                "Counter.count_below_three.always".to_string(),
                Explored::Falsified(
                    "[Counter.Action.inc, Counter.Action.inc, Counter.Action.inc]".to_string()
                )
            )]
        );
        let bounded = read_exploration(
            &exploration,
            &["formal-bounded Counter.count_below_three.always bounded 10 3\n"],
        );
        assert_eq!(
            bounded[0].1,
            Explored::Bounded {
                depth: 10,
                states: 3,
                runs: 0,
                steps: 0
            }
        );
        let wandered = read_exploration(
            &exploration,
            &["formal-bounded Counter.count_below_three.always bounded 10 11 1000 1000\n"],
        );
        assert_eq!(
            wandered[0].1,
            Explored::Bounded {
                depth: 10,
                states: 11,
                runs: 1000,
                steps: 1000
            }
        );
        let torn = read_exploration(
            &exploration,
            &["formal-bounded Counter.count_below_three.always bounded 10 11 many\n"],
        );
        assert_eq!(torn, []);
        assert_eq!(read_exploration(&exploration, &[]), []);
    }

    #[test]
    fn the_walk_derives_no_class_the_spec_derives_already() {
        let spec = parse(include_str!(
            "../../../../tests/fixtures/machines/Queue.lean"
        ))
        .expect("it parses");
        let file = spec
            .exploration(&["Queue.first_two_differ.always"])
            .lean_code;
        for kind in ["Kind", "Action", "State"] {
            assert!(
                file.contains(&format!("deriving instance BEq for Queue.{kind}\n")),
                "{file}"
            );
            for class in ["DecidableEq", "Repr", "Hashable"] {
                assert!(
                    !file.contains(&format!("deriving instance {class} for Queue.{kind}\n")),
                    "{class} {kind}"
                );
            }
        }
        let apart = "namespace M\n\ninductive Mode where\n  | a\n  | b\n\n\
                     deriving instance DecidableEq, Repr for M.Mode\n\n\
                     inductive Action where\n  | go\n\n\
                     def init : Mode := .a\n\n\
                     def step (s : Mode) : Action → Mode\n  | .go => .b\n\n\
                     def fine (s : Mode) : Prop := s = s\n\nend M\n";
        let spec = parse(apart).expect("it parses");
        let file = spec.exploration(&["M.fine.always"]).lean_code;
        assert!(
            !file.contains("deriving instance DecidableEq for M.Mode\n"),
            "{file}"
        );
        assert!(
            file.contains("deriving instance DecidableEq for M.Action\n"),
            "{file}"
        );
        assert!(
            file.contains("deriving instance Hashable for M.Mode\n"),
            "{file}"
        );
        let private = "namespace P\n\nstructure State where\n  n : Nat\n\n\
                       private inductive Tag where\n  | t\n  deriving DecidableEq, Repr, Hashable\n\n\
                       inductive Action where\n  | go deriving DecidableEq\n\n\
                       def init : State := ⟨0⟩\n\n\
                       def step (s : State) : Action → State\n  | .go => s\n\n\
                       def fine (s : State) : Prop := s.n = 0\n\nend P\n";
        let spec = parse(private).expect("it parses");
        let file = spec.exploration(&["P.fine.always"]).lean_code;
        assert!(
            file.contains("deriving instance Hashable for P.State\n"),
            "{file}"
        );
        assert!(
            file.contains("deriving instance DecidableEq for P.State\n"),
            "{file}"
        );
        assert!(
            !file.contains("deriving instance DecidableEq for P.Action\n"),
            "{file}"
        );
        let other = apart.replace("for M.Mode", "for Other.Mode");
        let spec = parse(&other).expect("it parses");
        let file = spec.exploration(&["M.fine.always"]).lean_code;
        assert!(
            file.contains("deriving instance DecidableEq for M.Mode\n"),
            "{file}"
        );
    }

    #[test]
    fn a_decision_tries_split_first_so_that_lean_names_what_it_cannot_decide() {
        let spec = parse(LIVE).expect("it parses");
        assert!(
            spec.decidable("positive")
                .ends_with("first | (split <;> infer_instance) | infer_instance")
        );
    }

    #[test]
    fn a_property_with_a_group_searches_for_a_fair_loop_and_ranks_its_states() {
        let spec = parse(include_str!(
            "../../../../tests/fixtures/fairness/Door.lean"
        ))
        .expect("it parses");
        let file = spec.exploration(&["Door.strong_is_enough"]).lean_code;
        assert!(
            file.contains(
                "(FormalLasso.searchFair Door.init Door.step (FormalBounded.complete \
                 [Door.Action.turn, Door.Action.enter] (by intro a; cases a <;> simp)) true \
                 [.weak (fun formal_s => decide ((· = .turn) formal_s)), \
                 .strong (fun s => decide (Door.entering s))] none"
            ),
            "{file}"
        );
        let file = spec.ranking("Door.strong_is_enough").expect("a file");
        assert!(
            file.contains(
                "[.weak (fun formal_s => decide ((· = .turn) formal_s)), \
                 .strong (fun s => decide (Door.entering s))] none"
            ),
            "{file}"
        );
        let wide = parse(include_str!(
            "../../../../tests/fixtures/fairness/Wide.lean"
        ))
        .expect("it parses");
        let file = wide.exploration(&["Wide.climbs"]).lean_code;
        assert!(file.contains("| exact false) [.weak "), "{file}");
    }

    #[test]
    fn a_liveness_property_is_explored_on_the_machine_s_graph_and_its_lasso_read_back() {
        let spec = parse(LIVE).expect("it parses");
        assert_eq!(
            spec.explorable(),
            [
                "Live.positive.always",
                "Live.a_fair_reset_empties_it",
                "Live.two_comes",
                "Live.unfair"
            ]
        );
        let ids = [
            "Live.a_fair_reset_empties_it",
            "Live.two_comes",
            "Live.unfair",
        ];
        let exploration = spec.exploration(&ids);
        assert_eq!(exploration.ids, ids);
        assert!(exploration.lean_code.contains(
            "instance : DecidablePred Live.positive := fun s => by unfold Live.positive; first | (split <;> infer_instance) | infer_instance\nnamespace Live\n#eval IO.println (FormalLasso.report \"formal-bounded\" \"Live.a_fair_reset_empties_it\" (FormalLasso.search Live.init Live.step (FormalBounded.complete [Live.Action.inc, Live.Action.reset] (by intro a; cases a <;> simp)) [Action.reset] (some (fun s => decide (Live.positive s))) (fun formal_s => decide ((fun s => s.count = 0) formal_s)) 10 100000))\nend Live"
        ), "{}", exploration.lean_code);
        assert!(exploration.lean_code.contains(
            "[Action.inc, Action.reset] none (fun formal_s => decide ((fun s => s.count = 2) formal_s))"
        ));
        assert_ne!(
            spec.exploration_key(ids[0], false),
            spec.exploration_key(ids[1], false)
        );
        let read = read_exploration(
            &exploration,
            &[
                "formal-bounded Live.a_fair_reset_empties_it bounded 10 3\n",
                "formal-bounded Live.two_comes lasso\u{1f}[]\u{1f}[Live.Action.inc, Live.Action.reset]\n",
                "formal-bounded Live.unfair lasso\u{1f}[Live.Action.inc, Live.Action.inc]\u{1f}[Live.Action.inc]\n",
            ],
        );
        assert_eq!(
            read,
            [
                (
                    ids[0].to_string(),
                    Explored::Bounded {
                        depth: 10,
                        states: 3,
                        runs: 0,
                        steps: 0
                    }
                ),
                (
                    ids[1].to_string(),
                    Explored::Lasso {
                        prefix: "[]".to_string(),
                        cycle: "[Live.Action.inc, Live.Action.reset]".to_string(),
                    }
                ),
                (
                    ids[2].to_string(),
                    Explored::Lasso {
                        prefix: "[Live.Action.inc, Live.Action.inc]".to_string(),
                        cycle: "[Live.Action.inc]".to_string(),
                    }
                ),
            ]
        );
    }

    fn with_reachable() -> LeanSpec {
        parse(&LIVE.replace(
            "end Live",
            "def two : Prop := Temporal.reachable init step (fun s => s.count = 2)\n\ndef named : Prop := Temporal.reachable Live.init Live.step positive\n\ndef elsewhere : Prop := Temporal.reachable (0 : Nat) (fun n (_ : Action) => n) (fun n => n = 1)\n\nend Live",
        ))
        .expect("it parses")
    }

    #[test]
    fn a_reachability_property_over_the_machine_is_explored_and_any_other_is_left_to_its_proof() {
        let spec = with_reachable();
        let machine = spec.machine.as_ref().expect("a machine");
        assert_eq!(
            machine.reachable,
            [
                (
                    "two".to_string(),
                    Predicate::Term("(fun s => s.count = 2)".to_string())
                ),
                (
                    "named".to_string(),
                    Predicate::Named("positive".to_string())
                ),
            ]
        );
        let ids = ["Live.two", "Live.named", "Live.step"];
        assert_eq!(spec.explorable()[4..], ids[..2]);
        assert_eq!(spec.stepped().as_deref(), Some("Live.step"));
        let exploration = spec.exploration(&ids);
        assert_eq!(exploration.ids, ids);
        assert!(exploration.lean_code.contains(
            "(FormalReach.search (rfl : _root_.Live.two = Temporal.reachable _root_.Live.init _root_.Live.step (fun s => s.count = 2)) Live.init Live.step (FormalBounded.complete [Live.Action.inc, Live.Action.reset] (by intro a; cases a <;> simp)) true (fun formal_s => decide ((fun s => s.count = 2) formal_s)) 10 100000))"
        ), "{}", exploration.lean_code);
        let keys: Vec<String> = ids
            .iter()
            .map(|id| spec.exploration_key(id, false))
            .collect();
        assert!(keys[0] != keys[1] && keys[1] != keys[2]);
        let read = read_exploration(
            &exploration,
            &[
                "formal-bounded Live.two reached [Live.Action.inc,\n Live.Action.inc]\n",
                "formal-bounded Live.named unreached false 2 5\n",
                "formal-bounded Live.step idle 10 3\u{1f}Live.Action.reset\n",
            ],
        );
        let found: Vec<Explored> = read.into_iter().map(|(_, explored)| explored).collect();
        assert_eq!(
            found,
            [
                Explored::Reached("[Live.Action.inc,\n Live.Action.inc]".to_string()),
                Explored::Unreached {
                    settled: false,
                    depth: 2,
                    states: 5
                },
                Explored::Idle {
                    actions: vec!["Live.Action.reset".to_string()],
                    depth: 10,
                    states: 3
                },
            ]
        );
    }

    #[test]
    fn a_trace_becomes_the_proof_of_a_reachability_property_alone() {
        let spec = with_reachable();
        let proof = spec.witness("Live.two", "[]").expect("a reachability");
        assert!(proof.starts_with("theorem _root_.Live.two.holds : _root_.Live.two := by\n  unfold _root_.Live.two Temporal.reachable\n  refine ⟨[], ?_⟩\n"), "{proof}");
        assert_eq!(spec.witness("Live.two_comes", "[]"), None);
    }

    #[test]
    fn a_machine_walks_two_million_states_natively_unless_its_spec_says_otherwise() {
        let plain = parse(COUNTER).expect("it parses");
        let raised = parse(&COUNTER.replace(
            "end Counter",
            "def states : Nat := 5_000_000\n\nend Counter",
        ))
        .expect("it parses");
        assert_eq!(
            (plain.native_budget(), raised.native_budget()),
            (2_000_000, 5_000_000)
        );
    }
}
