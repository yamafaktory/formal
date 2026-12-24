//! The statements that refute an invariant, and the bound on the number of actions.

use super::{
    HOLDS_COMMAND,
    LeanSpec,
    induction::{
        GROUND,
        START_FIRST,
    },
    learn::{
        FINITE_MARK,
        LEARN_MARK,
    },
};
use crate::lean_text::names_code;

/// A trace after which an invariant may not hold.
#[derive(Clone, Debug, Default, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Broken {
    /// The actions, as Lean prints them.
    pub trace: String,
    /// The values for which the invariant fails, separated by spaces.
    pub witness: String,
}

/// What the search printed for the invariant `name`: nothing, no trace, or a trace.
#[must_use]
pub fn read_finite(name: &str, printed: &[&str]) -> Option<Option<Broken>> {
    let mark = format!("{FINITE_MARK} {name} ");
    let line = printed.iter().find_map(|line| line.strip_prefix(&mark))?;
    let line = line.trim_end();
    if line == "kept" {
        return Some(None);
    }
    let (witness, trace) = line.strip_prefix("broken ")?.split_once('\u{1f}')?;
    if names_code(line) {
        return None;
    }
    Some(Some(Broken {
        trace: trace.split_whitespace().collect::<Vec<_>>().join(" "),
        witness: witness.to_string(),
    }))
}

/// How an invariant can break: on a run from `init`, or on one step from a state where all the
/// invariants hold.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub enum Breaking {
    /// A run breaks it.
    Run(Broken),
    /// One step breaks it.
    Step(BrokenStep),
}

/// A step after which an invariant may not hold.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct BrokenStep {
    /// The state before, as Lean prints it.
    pub state: String,
    /// The action.
    pub action: String,
    /// The state after.
    pub next: String,
    /// The values for which the invariant fails, separated by spaces.
    pub witness: String,
}

/// What the program of [`LeanSpec::program`] printed for each invariant it could break.
#[must_use]
pub fn read_breaking(printed: &str) -> Vec<(String, Breaking)> {
    printed
        .lines()
        .filter(|line| !names_code(line))
        .filter_map(|line| {
            let parts: Vec<&str> = line
                .strip_prefix(LEARN_MARK)?
                .trim()
                .split('\u{1f}')
                .collect();
            match parts[..] {
                [name, witness, trace] => Some((
                    name.to_string(),
                    Breaking::Run(Broken {
                        trace: trace.to_string(),
                        witness: witness.to_string(),
                    }),
                )),
                [name, witness, state, action, next] => Some((
                    name.to_string(),
                    Breaking::Step(BrokenStep {
                        state: state.to_string(),
                        action: action.to_string(),
                        next: next.to_string(),
                        witness: witness.to_string(),
                    }),
                )),
                _ => None,
            }
        })
        .collect()
}

impl LeanSpec {
    /// The file that states that the invariant `name` breaks after the trace in `found`.
    #[must_use]
    pub fn refuted_by(&self, name: &str, found: &Broken) -> String {
        let id = format!("{}.formal_refuted", self.always(name));
        let every = self.every();
        let mut lines = self.after_spec(&[GROUND]);
        lines.push(format!(
            "def _root_.{id} : Prop := ¬ _root_.{}\n\
             theorem _root_.{id}.holds : _root_.{id} := by\n  \
             unfold _root_.{id}\n  intro h\n  have h := h {}\n  simp only [_root_.{}.{name}] at h\n  have h := h {}\n  \
             first | (simp [{every}] at h; done) | (grind [{every}]) | (simp [funext_iff, {every}] at h; formal_points <;> grind)\n\
             {HOLDS_COMMAND} \"{id}\"",
            self.always(name),
            found.trace,
            self.namespace,
            found.witness
        ));
        format!("{}\n", lines.join("\n"))
    }

    /// The file that states that one of `invariants` does not hold in `state`.
    #[must_use]
    pub fn ruled_out(&self, invariants: &[&str], state: &str) -> Option<String> {
        if invariants.is_empty() || names_code(state) {
            return None;
        }
        let namespace = &self.namespace;
        let every = self.every();
        let held = self.held(invariants, state)?;
        let mut lines = self.after_spec(&[GROUND]);
        lines.push(format!(
            "open {namespace} in\nexample : ¬ ({held}) := by\n  \
             first | (simp [{every}]; done) | grind [{every}]"
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    fn held(&self, invariants: &[&str], state: &str) -> Option<String> {
        let namespace = &self.namespace;
        let declared = self.state()?;
        let held: Vec<String> = invariants
            .iter()
            .map(|name| {
                format!("_root_.{namespace}.{name} ({state} : _root_.{namespace}.{declared})")
            })
            .collect();
        Some(held.join(" ∧ "))
    }

    fn every(&self) -> String {
        let every: Vec<String> = self
            .definitions
            .iter()
            .map(|name| format!("_root_.{name}"))
            .collect();
        every.join(", ")
    }

    /// The file that states that `step` leads from a state where all of `invariants` hold to one
    /// where `name` does not.
    #[must_use]
    pub fn broken_by(&self, invariants: &[&str], name: &str, step: &BrokenStep) -> Option<String> {
        let namespace = &self.namespace;
        let state = format!("_root_.{namespace}.{}", self.state()?);
        let every = self.every();
        let held = self.held(invariants, &step.state)?;
        let mut lines = self.after_spec(&[GROUND]);
        lines.push(format!(
            "open {namespace} in\n\
             example : ({}) ∧ _root_.{namespace}.step ({} : {state}) ({}) = ({} : {state}) ∧ ¬ _root_.{namespace}.{name} ({} : {state}) := by\n  \
             refine ⟨?_, ?_, ?_⟩\n  \
             · first | (simp [{every}]; done) | grind [{every}] | (simp [{every}]; grind)\n  \
             · first | rfl | (simp [{every}]; done) | (simp [{every}]; (repeat' apply And.intro) <;> (repeat' (funext _)) <;> (repeat' split) <;> first | rfl | (simp_all; done) | grind)\n  \
             · intro h\n    simp only [_root_.{namespace}.{name}] at h\n    have h := h {}\n    \
             first | (simp [{every}] at h; done) | grind [{every}]",
            held,
            step.state,
            step.action,
            step.next,
            step.next,
            step.witness
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    /// The file that states that the invariant `name` holds after `steps` actions, whatever
    /// their arguments.
    #[must_use]
    pub fn symbolic(&self, name: &str, steps: u32) -> String {
        let namespace = &self.namespace;
        let id = format!("{namespace}.{name}.formal_symbolic");
        let mut lines = self.after_spec(&[GROUND]);
        let actions: Vec<String> = (0..steps).map(|at| format!("a{at}")).collect();
        let state = actions
            .iter()
            .fold(format!("_root_.{namespace}.init"), |state, action| {
                format!("(_root_.{namespace}.step {state} {action})")
            });
        let cases: Vec<String> = actions
            .iter()
            .map(|action| format!("cases {action}"))
            .collect();
        let bound = actions.join(" ");
        let (every, introduced) = if steps == 0 {
            (String::new(), String::new())
        } else {
            (format!("∀ {bound}, "), format!("intro {bound}\n  "))
        };
        let closed = self.by_cases(&cases.join(" <;> "), START_FIRST);
        lines.push(format!(
            "def _root_.{id} : Prop := {every}_root_.{namespace}.{name} {state}\n\
             theorem _root_.{id}.holds : _root_.{id} := by\n  \
             unfold _root_.{id}\n  {introduced}{closed}\n\
             {HOLDS_COMMAND} \"{id}\""
        ));
        format!("{}\n", lines.join("\n"))
    }
}

#[cfg(test)]
mod tests {
    use super::{
        super::{
            learn::read_learned,
            testing::{
                COUNTER,
                parse,
            },
        },
        *,
    };

    #[test]
    fn the_finite_search_runs_a_softened_copy_and_the_refutation_runs_the_spec() {
        let spec = parse(&COUNTER.replace("def step", "open Classical in\nnoncomputable def step"))
            .expect("it parses");
        let search = spec
            .finite("count_below_three", 4)
            .expect("a named action type");
        assert!(
            search.contains("def FormalFinite.size : Nat := 4"),
            "{search}"
        );
        assert!(!search.contains("noncomputable"), "{search}");
        assert!(!search.contains("open Classical"), "{search}");
        let broken = Broken {
            trace: "[Counter.Action.inc]".to_string(),
            witness: "0 1".to_string(),
        };
        let proof = spec.refuted_by("count_below_three", &broken);
        assert!(proof.contains("noncomputable def step"), "{proof}");
        assert!(!proof.contains("FormalFinite"), "{proof}");
        assert!(
            proof.contains("formal_refuted : Prop := ¬ _root_.Counter.count_below_three.always\n"),
            "{proof}"
        );
        assert!(
            proof.contains("have h := h [Counter.Action.inc]\n"),
            "{proof}"
        );
        assert!(
            proof.ends_with("#formal_holds \"Counter.count_below_three.always.formal_refuted\"\n"),
            "{proof}"
        );
    }

    #[test]
    fn a_broken_step_is_stated_over_the_spec_itself() {
        let spec = parse(COUNTER).expect("it parses");
        let step = BrokenStep {
            state: "{ count := 2 }".to_string(),
            action: "Counter.Action.inc".to_string(),
            next: "{ count := 3 }".to_string(),
            witness: String::new(),
        };
        let invariant = "_root_.Counter.count_below_three";
        let proof = spec
            .broken_by(&["count_below_three"], "count_below_three", &step)
            .expect("a machine");
        assert!(!proof.contains("FormalFinite"), "{proof}");
        assert!(
            proof.contains(&format!("example : ({invariant} ({{ count := 2 }} : _root_.Counter.State)) ∧ _root_.Counter.step ({{ count := 2 }} : _root_.Counter.State) (Counter.Action.inc) = ({{ count := 3 }} : _root_.Counter.State) ∧ ¬ {invariant} ({{ count := 3 }} : _root_.Counter.State) := by")),
            "{proof}"
        );
        let excluded = spec
            .ruled_out(&["count_below_three"], "{ count := 4 }")
            .expect("a machine");
        assert!(
            excluded.contains(&format!(
                "example : ¬ ({invariant} ({{ count := 4 }} : _root_.Counter.State)) := by"
            )),
            "{excluded}"
        );
        assert_eq!(spec.ruled_out(&[], "{ count := 4 }"), None);
    }

    #[test]
    fn every_learned_clause_in_a_message_is_read() {
        let printed = [
            "formal-learned ∀ v0 : Nat,\n  s.a v0\nformal-learned s.b\n",
            "other",
        ];
        assert_eq!(read_learned(&printed), ["∀ v0 : Nat, s.a v0", "s.b"]);
        assert_eq!(read_learned(&["formal-learned \n"]), Vec::<String>::new());
        let said = "formal-learned p\u{1f}(0)\u{1f}[A.go]\nformal-learned q\u{1f}\u{1f}{ n := 1 }\u{1f}A.go\u{1f}{ n := 2 }\nformal-learned r\u{1f}\u{1f}[by run_tac x]\nformal-learned s\n";
        assert_eq!(
            read_breaking(said),
            [
                (
                    "p".to_string(),
                    Breaking::Run(Broken {
                        trace: "[A.go]".to_string(),
                        witness: "(0)".to_string(),
                    })
                ),
                (
                    "q".to_string(),
                    Breaking::Step(BrokenStep {
                        state: "{ n := 1 }".to_string(),
                        action: "A.go".to_string(),
                        next: "{ n := 2 }".to_string(),
                        witness: String::new(),
                    })
                )
            ]
        );
    }

    #[test]
    fn what_the_finite_search_printed_is_read_back() {
        let printed = [
            "formal-finite p broken 0 1\u{1f}[A.x 0,\n A.y]\n",
            "formal-finite q kept\n",
        ];
        assert_eq!(
            read_finite("p", &printed),
            Some(Some(Broken {
                trace: "[A.x 0, A.y]".to_string(),
                witness: "0 1".to_string()
            }))
        );
        assert_eq!(read_finite("q", &printed), Some(None));
        assert_eq!(read_finite("r", &printed), None);
    }

    #[test]
    fn the_symbolic_check_is_held_to_its_statement_and_starts_at_init() {
        let spec = parse(COUNTER).expect("it parses");
        let none = spec.symbolic("count_below_three", 0);
        assert!(
            none.contains(
                "formal_symbolic : Prop := _root_.Counter.count_below_three _root_.Counter.init\n"
            ),
            "{none}"
        );
        let two = spec.symbolic("count_below_three", 2);
        assert!(two.contains("formal_symbolic : Prop := ∀ a0 a1, _root_.Counter.count_below_three (_root_.Counter.step (_root_.Counter.step _root_.Counter.init a0) a1)\n"), "{two}");
        assert!(
            two.ends_with("#formal_holds \"Counter.count_below_three.formal_symbolic\"\n"),
            "{two}"
        );
    }
}
