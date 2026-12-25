//! The proofs of the invariants by induction.

use super::{
    LeanSpec,
    blanked,
    explore::{
        EXPLORATION_IMPORT,
        WALK_SOURCE,
    },
    imports::import_lines,
    machine::Actions,
    search::{
        BOUNDS,
        SEARCH_HELPERS,
        SEED,
        Search,
    },
};
use crate::{
    lean_text::imports,
    proof_cache::lean_spec_search_key,
};

const INDUCTION_MARK: &str = "formal-inductive";

const INDUCTION_TRIES: u32 = 1_000;

const INDUCTION_HELPERS: &str = "namespace FormalInductive

def search {σ α : Type} (draw : Plausible.Gen σ) (step : σ → α → σ) (actions : List α)
    (holds : σ → Bool) (tries seed : Nat) : IO (Option (σ × α × σ) × Nat) := do
  IO.setRandSeed seed
  let mut held := 0
  for i in [0:tries] do
    let s ← Plausible.Gen.run draw (i % 100)
    if holds s then
      held := held + 1
      for a in actions do
        let t := step s a
        if !holds t then return (some (s, a, t), held)
  return (none, held)

def report {σ α : Type} [Repr σ] [Repr α] (mark key : String) : Option (σ × α × σ) × Nat → String
  | (some (s, a, t), _) => s!\"{mark} {key} broken\\x1f{reprStr s}\\x1f{reprStr a}\\x1f{reprStr t}\"
  | (none, held) => s!\"{mark} {key} kept {held}\"

end FormalInductive";

pub(super) const STEP: &str = "formal_step";

const START: &str = "formal_start";

const FOLLOWS: &str = "formal_follows";

pub(super) const GROUND: &str = "FormalGround";

const INDUCTION_HEARTBEATS: u32 = 2_000_000;

const MEMORY: &str = "set_option formal.memory \"\"";

pub(super) const START_FIRST: &str = "(simp; done) | (decide; done) | ";

const CHEAP: &str = "assumption | (grind; done) | (omega; done)";

const HEAVY: &str = "(intros; formal_ground; grind; done) | (intros; formal_negate; formal_ground; grind; done) | (formal_majority; intros; grind [FormalGround.majorities_meet, FormalGround.majorities_meet_in]; done) | (formal_exists; (repeat' formal_guard) <;> intros <;> formal_witness <;> (grind; done)) | (intros; formal_negate; formal_after; grind (branches := 40); done)";

/// What the induction test found for one invariant, or for several together.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub enum Inductive {
    /// A state where the invariants hold, an action, and the state after it, where they do not.
    Broken {
        /// The state, as Lean prints it.
        state: String,
        /// The action, as Lean prints it.
        action: String,
        /// The state after the action, as Lean prints it.
        next: String,
    },
    /// The invariants held in some drawn states, and no action from them broke them.
    Kept,
}

/// The file that tests induction, and the invariants each of its tests covers.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Induction {
    /// The file, ready for Lean.
    pub lean_code: String,
    /// The properties each test covers, in order: each one alone, then all of them
    /// when there is more than one.
    pub groups: Vec<Vec<String>>,
}

/// A proof by induction, and the lines where its theorems start.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InductiveProof {
    /// The proof, without the spec.
    pub lean_code: String,
    /// The line where the theorems of each invariant start.
    pub starts: Vec<u32>,
    /// The line where the proofs of the properties start.
    pub results: u32,
}

impl InductiveProof {
    /// The proof with `definitions` before its first theorem.
    #[must_use]
    pub fn defining(self, definitions: &str) -> Self {
        let shift = u32::try_from(definitions.lines().count() + 1).unwrap_or(u32::MAX);
        Self {
            lean_code: self
                .lean_code
                .replacen("\n\n", &format!("\n\n{definitions}\n\n"), 1),
            starts: self
                .starts
                .iter()
                .map(|at| at.saturating_add(shift))
                .collect(),
            results: self.results.saturating_add(shift),
        }
    }
}

/// What the induction test printed for each group of `induction`, in order.
///
/// A group is left out when Lean printed nothing for it, or when no drawn state
/// satisfied it, so nothing was tested.
#[must_use]
pub fn read_induction(induction: &Induction, printed: &[&str]) -> Vec<(Vec<String>, Inductive)> {
    induction
        .groups
        .iter()
        .filter_map(|group| {
            let mark = format!("{INDUCTION_MARK} {} ", group.join(","));
            let line = printed
                .iter()
                .find_map(|line| line.strip_prefix(&mark))?
                .trim_end();
            let found = if let Some(held) = line.strip_prefix("kept ") {
                if held.parse::<u32>().ok()? == 0 {
                    return None;
                }
                Inductive::Kept
            } else {
                let mut parts = line.strip_prefix("broken\u{1f}")?.split('\u{1f}');
                Inductive::Broken {
                    state: parts.next()?.to_string(),
                    action: parts.next()?.to_string(),
                    next: parts.next()?.to_string(),
                }
            };
            Some((group.clone(), found))
        })
        .collect()
}

pub(super) fn obtained(count: usize) -> String {
    if count < 2 {
        return String::new();
    }
    let names: Vec<String> = (0..count).map(|at| format!("h{at}")).collect();
    format!("obtain ⟨{}⟩ := h\n  ", names.join(", "))
}

pub(super) fn part(at: usize, parts: usize) -> String {
    let last = if at + 1 < parts { ".1" } else { "" };
    format!("{}{last}", ".2".repeat(at))
}

pub(super) fn tuple(proofs: &[String]) -> String {
    match proofs {
        [] => "trivial".to_string(),
        [one] => format!("({one})"),
        _ => format!("⟨{}⟩", proofs.join(", ")),
    }
}

/// `lean_code` with `memory` as the branch `formal_first` tries first on each goal it saw
/// before, as `key:branch,…`.
#[must_use]
pub fn remembering(lean_code: &str, memory: &str) -> String {
    lean_code.replacen(
        &format!("\n{MEMORY}\n"),
        &format!("\nset_option formal.memory \"{memory}\"\n"),
        1,
    )
}

impl LeanSpec {
    fn induction_of(&self, actions: &Actions, invariants: &[&str], key: &str) -> String {
        let namespace = &self.namespace;
        let holds: Vec<String> = invariants
            .iter()
            .map(|invariant| format!("decide ({namespace}.{invariant} s)"))
            .collect();
        format!(
            "#eval do IO.println (FormalInductive.report \"{INDUCTION_MARK}\" \"{key}\" \
             (← FormalInductive.search Plausible.Arbitrary.arbitrary {namespace}.step {} \
             (fun s => {}) {INDUCTION_TRIES} {SEED}))",
            actions.expression(),
            holds.join(" && ")
        )
    }

    /// The cache key of the induction test of `ids`, alone or together.
    #[must_use]
    pub fn induction_key(&self, ids: &[&str]) -> String {
        let invariants: Vec<&str> = ids.iter().filter_map(|id| self.invariant_of(id)).collect();
        let line = self
            .explored()
            .map_or_default(|(_, actions)| self.induction_of(actions, &invariants, &ids.join(",")));
        lean_spec_search_key(
            &self.key_source(),
            &format!(
                "{BOUNDS}\n{SEARCH_HELPERS}\n{WALK_SOURCE}\n{INDUCTION_HELPERS}\n{}",
                self.derived("").join("\n")
            ),
            &format!("inductive:{line}"),
        )
    }

    /// The file that tests whether each invariant in `ids` is kept by every step, then
    /// whether all of them are kept together.
    #[must_use]
    pub fn induction(&self, ids: &[&str]) -> Induction {
        let mut lines = self.plausible_prelude(&[EXPLORATION_IMPORT], None, "");
        lines.push(INDUCTION_HELPERS.to_string());
        let mut groups = Vec::new();
        if let Some((_, actions)) = self.explored() {
            let tested: Vec<(&str, &str)> = ids
                .iter()
                .filter_map(|id| Some((*id, self.invariant_of(id)?)))
                .collect();
            lines.extend(
                tested
                    .iter()
                    .map(|(_, invariant)| self.decidable(invariant)),
            );
            for (id, invariant) in &tested {
                lines.push(self.induction_of(actions, &[invariant], id));
                groups.push(vec![(*id).to_string()]);
            }
            if tested.len() > 1 {
                let all: Vec<String> = tested.iter().map(|(id, _)| (*id).to_string()).collect();
                let invariants: Vec<&str> =
                    tested.iter().map(|(_, invariant)| *invariant).collect();
                lines.push(self.induction_of(actions, &invariants, &all.join(",")));
                groups.push(all);
            }
        }
        Induction {
            lean_code: format!("{}\n", lines.join("\n")),
            groups,
        }
    }

    fn opened(names: impl IntoIterator<Item = String>) -> String {
        let names: Vec<String> = names
            .into_iter()
            .map(|name| format!("_root_.{name}"))
            .collect();
        format!(
            "set_option linter.unusedSimpArgs false in simp only [{}] at *",
            names.join(", ")
        )
    }

    pub(super) fn closed(&self, own: &[&str], first: &str) -> String {
        let own = ["init", "step", "run"]
            .iter()
            .chain(own)
            .map(|name| format!("{}.{name}", self.namespace));
        let own = Self::opened(own);
        let every = Self::opened(self.definitions.iter().cloned());
        format!(
            "(try {own}) <;> (repeat' split) <;> (try dsimp only at *) <;> formal_first [{first}{CHEAP} | ({every} <;> (repeat' split) <;> formal_first [{first}{CHEAP} | {HEAVY}]) | {HEAVY}]"
        )
    }

    pub(super) fn by_cases(&self, cases: &str, first: &str) -> String {
        let rest = self.closed(&self.invariants(), first);
        if cases.is_empty() {
            format!("({rest})")
        } else {
            format!("first | ({cases} <;> {rest}) | ({rest})")
        }
    }

    pub(super) fn after_spec(&self, modules: &[&str]) -> Vec<String> {
        let spec = self.source.trim_start_matches('\u{feff}');
        let spec_imports = imports(spec);
        let mut lines = import_lines(
            modules
                .iter()
                .copied()
                .chain(spec_imports.iter().map(|import| import.module.as_str())),
        );
        lines.extend(blanked(spec, &spec_imports).split('\n').map(str::to_string));
        if modules.contains(&GROUND) {
            lines.push(MEMORY.to_string());
        }
        lines
    }

    fn following_theorem(&self, kept: &[&str], name: &str) -> String {
        let namespace = &self.namespace;
        let unfolded = std::iter::once(name)
            .chain(
                self.machine
                    .iter()
                    .flat_map(|machine| machine.through.iter().map(String::as_str)),
            )
            .map(|name| format!("_root_.{namespace}.{name}"))
            .collect::<Vec<_>>()
            .join(", ");
        let (action, typed) = self.action().map_or_else(Default::default, |action| {
            (format!(" _root_.{action}"), format!(" : _root_.{action}"))
        });
        let every = self
            .definitions
            .iter()
            .map(|name| format!("_root_.{name}"))
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "theorem _root_.{namespace}.{name}.{FOLLOWS} (s : _) (h : {}) (next : ∀ a{typed}, {}) : _root_.{namespace}.{name} s := by\n  \
             simp only [{unfolded}]\n  \
             formal_condition next{action}\n  \
             all_goals (try simp only [_root_.{namespace}.step] at *) <;> (try split) <;> \
             (set_option linter.unusedSimpArgs false in try simp only [funext_iff, {every}] at *) <;> \
             formal_first [{CHEAP} | {HEAVY}]",
            self.conjunction(kept, "s"),
            self.conjunction(kept, &format!("(_root_.{namespace}.step s a)")),
        )
    }

    fn start_theorem(&self, name: &str) -> String {
        let namespace = &self.namespace;
        format!(
            "theorem _root_.{namespace}.{name}.{START} : _root_.{namespace}.{name} _root_.{namespace}.init := by\n  \
             {}",
            self.by_cases("", START_FIRST)
        )
    }

    fn step_theorem(&self, invariants: &[&str], name: &str) -> String {
        let namespace = &self.namespace;
        let assumed = self.conjunction(invariants, "s");
        let split = obtained(invariants.len());
        format!(
            "theorem _root_.{namespace}.{name}.{STEP} (s : _) (a : _) (h : {assumed}) : _root_.{namespace}.{name} (_root_.{namespace}.step s a) := by\n  \
             {split}{}",
            self.by_cases("cases a", "")
        )
    }

    /// The file that states, for each invariant, that `init` satisfies it and a step keeps it
    /// when all of `invariants` hold, and the line of each.
    #[must_use]
    pub fn steps(&self, invariants: &[&str]) -> Search {
        let kept = self.kept_by_steps(invariants);
        self.theorems(invariants, |name| {
            if self.is_condition(name) {
                self.following_theorem(&kept, name)
            } else {
                self.step_theorem(&kept, name)
            }
        })
    }

    /// The file that states, for each invariant, that `init` satisfies it, and the line of each.
    #[must_use]
    pub fn starts(&self, invariants: &[&str]) -> Search {
        self.theorems(invariants, |name| {
            if self.is_condition(name) {
                format!(
                    "theorem _root_.{}.{name}.{START} : True := trivial",
                    self.namespace
                )
            } else {
                self.start_theorem(name)
            }
        })
    }

    fn theorems(&self, invariants: &[&str], theorems: impl Fn(&str) -> String) -> Search {
        let mut lines = self.after_spec(&[GROUND]);
        lines.push(format!("set_option maxHeartbeats {INDUCTION_HEARTBEATS}"));
        let mut starts = Vec::new();
        for name in invariants {
            starts.push((
                (*name).to_string(),
                u32::try_from(lines.len() + 1).unwrap_or(u32::MAX),
            ));
            lines.extend(theorems(name).split('\n').map(str::to_string));
        }
        Search {
            lean_code: format!("{}\n", lines.join("\n")),
            lines: starts,
        }
    }

    /// The proof of the `.always` of each of `invariants`, by induction on the actions.
    #[must_use]
    pub fn inductive_proof(&self, invariants: &[&str], proved: usize) -> InductiveProof {
        let namespace = &self.namespace;
        let kept = self.kept_by_steps(invariants);
        let theorems: Vec<String> = invariants
            .iter()
            .map(|name| {
                if self.is_condition(name) {
                    self.following_theorem(&kept, name)
                } else {
                    format!(
                        "{}\n{}",
                        self.start_theorem(name),
                        self.step_theorem(&kept, name)
                    )
                }
            })
            .collect();
        let each = |suffix: &str| {
            let applied: Vec<String> = kept
                .iter()
                .map(|name| format!("_root_.{namespace}.{name}.{suffix}"))
                .collect();
            tuple(&applied)
        };
        let holds = |state: &str| self.conjunction(&kept, state);
        let results: Vec<String> = invariants
            .iter()
            .take(proved)
            .map(|name| {
                let id = self.always(name);
                if kept.is_empty() {
                    return format!(
                        "theorem _root_.{id}.holds : _root_.{id} := fun _ =>\n  \
                         _root_.{namespace}.{name}.{FOLLOWS} _ trivial (fun _ => trivial)"
                    );
                }
                let last = if let Some(at) = kept.iter().position(|other| other == name) {
                    format!("exact (key actions _ start){}", part(at, kept.len()))
                } else {
                    format!(
                        "have h := key actions _ start\n  \
                         exact _root_.{namespace}.{name}.{FOLLOWS} _ h (fun a => {})",
                        each(&format!("{STEP} _ a h"))
                    )
                };
                format!(
                    "theorem _root_.{id}.holds : _root_.{id} := by\n  \
                     have key : ∀ (l : List _) (s : _), ({}) → ({}) := by\n    \
                     intro l\n    induction l with\n    | nil => intro s h; exact h\n    | cons a l ih => intro s h; exact ih _ {}\n  \
                     have start : {} := {}\n  \
                     intro actions\n  {last}",
                    holds("s"),
                    holds(&format!("(List.foldl _root_.{namespace}.step s l)")),
                    each(&format!("{STEP} s a h")),
                    holds(&format!("_root_.{namespace}.init")),
                    each(START),
                )
            })
            .collect();
        let head =
            format!("import {GROUND}\n\nset_option maxHeartbeats {INDUCTION_HEARTBEATS}\n{MEMORY}");
        let mut line = head.lines().count() + 1;
        let starts = theorems
            .iter()
            .map(|theorem| {
                let start = line;
                line += theorem.lines().count();
                u32::try_from(start).unwrap_or(u32::MAX)
            })
            .collect();
        InductiveProof {
            lean_code: format!("{head}\n{}\n{}\n", theorems.join("\n"), results.join("\n")),
            starts,
            results: u32::try_from(line).unwrap_or(u32::MAX),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        super::testing::{
            COUNTER,
            CYCLE,
            parse,
        },
        *,
    };

    #[test]
    fn a_condition_on_the_next_step_follows_from_the_other_invariants() {
        let source = COUNTER.replace(
            "def init_is_zero",
            "def small_step (s : State) : Prop :=\n  ∀ a, (step s a).count ≤ s.count + 1\n\n\
             def about_steps (s : State) : Prop := s.steps = 0\n\ndef init_is_zero",
        );
        let spec = parse(&source).expect("it parses");
        assert_eq!(
            spec.machine.as_ref().expect("a machine").conditions,
            ["small_step"]
        );
        let names = ["small_step", "count_below_three"];
        let steps = spec.steps(&names).lean_code;
        assert!(
            steps.contains("theorem _root_.Counter.small_step.formal_follows (s : _) (h : _root_.Counter.count_below_three s) (next : ∀ a : _root_.Counter.Action, _root_.Counter.count_below_three (_root_.Counter.step s a))"),
            "{steps}"
        );
        assert!(
            steps.contains("theorem _root_.Counter.count_below_three.formal_step (s : _) (a : _) (h : _root_.Counter.count_below_three s)"),
            "{steps}"
        );
        let proof = spec.inductive_proof(&names, 2).lean_code;
        assert!(
            proof.contains("exact _root_.Counter.small_step.formal_follows _ h (fun a => (_root_.Counter.count_below_three.formal_step _ a h))"),
            "{proof}"
        );
        let alone = spec.steps(&["small_step"]).lean_code;
        assert!(
            alone.contains("(h : True) (next : ∀ a : _root_.Counter.Action, True)"),
            "{alone}"
        );
    }

    #[test]
    fn the_induction_tests_each_invariant_then_all_together_and_reads_back() {
        let spec = parse(CYCLE).expect("it parses");
        let ids = [
            "Cycle.count_at_most_two.always",
            "Cycle.count_is_not_five.always",
        ];
        let induction = spec.induction(&ids);
        let group = |ids: &[&str]| ids.iter().map(ToString::to_string).collect::<Vec<_>>();
        assert_eq!(
            induction.groups,
            [group(&ids[..1]), group(&ids[1..]), group(&ids)]
        );
        assert!(
            induction
                .lean_code
                .starts_with("import Plausible\nimport FormalWalk\n")
        );
        assert!(induction.lean_code.contains(
            "(fun s => decide (Cycle.count_at_most_two s) && decide (Cycle.count_is_not_five s)) 1000 0))"
        ));
        let read = read_induction(
            &induction,
            &[
                "formal-inductive Cycle.count_at_most_two.always kept 120\n",
                "formal-inductive Cycle.count_is_not_five.always broken\u{1f}{ count := 4 }\u{1f}Cycle.Action.inc\u{1f}{ count := 5 }\n",
                "formal-inductive Cycle.count_at_most_two.always,Cycle.count_is_not_five.always kept 129\n",
            ],
        );
        assert_eq!(
            read,
            [
                (group(&ids[..1]), Inductive::Kept),
                (
                    group(&ids[1..]),
                    Inductive::Broken {
                        state: "{ count := 4 }".to_string(),
                        action: "Cycle.Action.inc".to_string(),
                        next: "{ count := 5 }".to_string(),
                    }
                ),
                (group(&ids), Inductive::Kept),
            ]
        );
        assert_eq!(
            read_induction(
                &induction,
                &["formal-inductive Cycle.count_at_most_two.always kept 0\n"]
            ),
            []
        );
        assert_ne!(spec.induction_key(&ids[..1]), spec.induction_key(&ids));
    }

    #[test]
    fn a_step_unfolds_the_helpers_only_after_the_split() {
        let spec = parse(&COUNTER.replace(
            "def step",
            "def full (s : State) (k : Nat) : Prop := s.count = k\n\ndef step",
        ))
        .expect("it parses");
        let proof = spec.steps(&["count_below_three"]).lean_code;
        let step = proof
            .split_once("cases a <;> ")
            .expect("the step splits the action")
            .1;
        let (before, after) = step
            .split_once("(repeat' split)")
            .expect("the step splits the guards");
        assert!(before.contains("_root_.Counter.step"), "{before}");
        assert!(!before.contains("_root_.Counter.full"), "{before}");
        assert!(after.contains("_root_.Counter.full"), "{after}");
    }

    #[test]
    fn each_invariant_starts_on_its_own_line_in_the_starts_and_in_the_steps() {
        let spec = parse(COUNTER).expect("it parses");
        assert_eq!(spec.invariants(), ["count_below_three"]);
        for (search, theorem) in [
            (spec.starts(&["count_below_three"]), "formal_start"),
            (spec.steps(&["count_below_three"]), "formal_step"),
        ] {
            let (name, line) = &search.lines[0];
            assert_eq!(name, "count_below_three");
            let at = usize::try_from(*line).expect("a line") - 1;
            let shown = format!("theorem _root_.Counter.count_below_three.{theorem}");
            assert!(
                search
                    .lean_code
                    .lines()
                    .nth(at)
                    .is_some_and(|line| line.starts_with(&shown)),
                "{}",
                search.lean_code
            );
        }
        assert!(
            !spec
                .steps(&["count_below_three"])
                .lean_code
                .contains("formal_start")
        );
    }

    #[test]
    fn every_file_the_chain_closes_takes_the_memory_without_moving_a_line() {
        let spec = parse(COUNTER).expect("it parses");
        let invariant = ["count_below_three"];
        for file in [
            spec.starts(&invariant).lean_code,
            spec.steps(&invariant).lean_code,
            spec.inductive_proof(&invariant, 1).lean_code,
            spec.symbolic("count_below_three", 2),
        ] {
            assert!(file.contains("formal_first ["), "{file}");
            assert_eq!(file.matches("\nset_option formal.memory \"\"\n").count(), 1);
            let remembered = remembering(&file, "5:1,7:3");
            assert_eq!(remembered.lines().count(), file.lines().count());
            assert_eq!(
                remembered.replace("\"5:1,7:3\"", "\"\""),
                file,
                "only the memory line changes"
            );
        }
    }

    #[test]
    fn an_inductive_proof_proves_every_invariant_it_assumes() {
        let spec = parse(COUNTER).expect("it parses");
        let inductive = spec.inductive_proof(&["count_below_three"], 1);
        let line = |at: u32| {
            let at = usize::try_from(at).expect("a line") - 1;
            inductive
                .lean_code
                .lines()
                .nth(at)
                .unwrap_or_default()
                .to_string()
        };
        assert!(
            line(inductive.starts[0])
                .starts_with("theorem _root_.Counter.count_below_three.formal_start "),
            "{inductive:?}"
        );
        assert!(
            line(inductive.results)
                .starts_with("theorem _root_.Counter.count_below_three.always.holds "),
            "{inductive:?}"
        );
        let proof = inductive.lean_code;
        assert!(proof.starts_with("import FormalGround\n"), "{proof}");
        assert!(
            proof.contains("theorem _root_.Counter.count_below_three.always.holds"),
            "{proof}"
        );
        let composed = spec.compose_all(&["A.x", "A.y"], &proof).lean_code;
        assert!(
            composed.ends_with("#formal_holds \"A.x\"\n#formal_holds \"A.y\"\n"),
            "{composed}"
        );
    }
}
