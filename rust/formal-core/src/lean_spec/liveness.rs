//! The liveness properties of a machine, and the fairness each one assumes.

use super::{
    LeanSpec,
    machine::{
        Predicate,
        Stable,
        predicate,
    },
    syntax::{
        arguments,
        own,
        parenthesized,
    },
};
use crate::pystr;

/// A liveness property the lasso check can refute.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Liveness {
    /// The property's name in the spec.
    pub name: String,
    /// What the property assumes of a run, in the order of its conjunction.
    pub needs: Vec<Need>,
    /// Where the property starts: `p` of `leadsTo`, nothing for `eventually`.
    pub start: Option<Predicate>,
    /// What must follow: `q` of `leadsTo`, or of `eventually`.
    pub goal: Predicate,
}

/// A fairness condition a property assumes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Need {
    /// The action, as the spec writes it, comes again and again.
    Again(String),
    /// The group of actions acts when it can act from some point on.
    Weak(Predicate),
    /// The group of actions acts when it can act again and again.
    Strong(Predicate),
}

impl Need {
    /// The condition as a constructor of `FormalLasso.Fairness` and of `Temporal.Need`.
    pub(super) fn term(&self, decided: &mut dyn FnMut(&Predicate) -> String) -> String {
        match self {
            Self::Again(action) => {
                format!(".again (fun formal_a => decide (formal_a = {action}))")
            }
            Self::Weak(group) => format!(".weak {}", decided(group)),
            Self::Strong(group) => format!(".strong {}", decided(group)),
        }
    }

    /// The rule that turns the condition into a `Temporal.Need` that decides its group.
    fn rule(&self) -> &'static str {
        match self {
            Self::Again(_) => "Temporal.holds_again",
            Self::Weak(_) => "Temporal.holds_weak",
            Self::Strong(_) => "Temporal.holds_strong",
        }
    }
}

/// How a proof takes each condition from the property's assumption `h`, and the assumption from
/// the conditions that `h` says a run meets.
pub(super) fn assumption_terms(needs: &[Need]) -> (String, String) {
    let each = needs.iter().enumerate().rev().fold(
        "(fun _ h => nomatch h)".to_string(),
        |rest, (at, need)| {
            let last = if at + 1 == needs.len() { "" } else { ".1" };
            let place = ".2".repeat(at);
            format!(
                "(List.forall_mem_cons.mpr ⟨({}.mpr h{place}{last}), {rest}⟩)",
                need.rule()
            )
        },
    );
    let whole: Vec<String> = needs
        .iter()
        .enumerate()
        .map(|(at, need)| {
            let member = (0..at).fold("(.head _)".to_string(), |member, _| {
                format!("(.tail _ {member})")
            });
            format!("({}.mp (h _ {member}))", need.rule())
        })
        .collect();
    let whole = match whole.as_slice() {
        [] => "trivial".to_string(),
        [one] => one.clone(),
        _ => format!("⟨{}⟩", whole.join(", ")),
    };
    (each, whole)
}

fn fairness(assumed: &str, namespace: &str) -> Option<Vec<Need>> {
    let inner = parenthesized(assumed)?;
    let words = arguments(inner)?;
    let mut needs = Vec::new();
    let mut assume = |condition: &[&str]| {
        needs.push(match condition {
            ["Temporal.fair", action] => Need::Again((*action).to_string()),
            [
                kind @ ("Temporal.weak" | "Temporal.strong"),
                init,
                step,
                actions,
            ] if own(init, "init", namespace) && own(step, "step", namespace) => {
                let group = predicate(actions, namespace)?;
                if *kind == "Temporal.strong" {
                    Need::Strong(group)
                } else {
                    Need::Weak(group)
                }
            }
            _ => return None,
        });
        Some(())
    };
    if words.first() != Some(&"fun") {
        assume(&words)?;
        return Some(needs);
    }
    let (binder, body) = inner.strip_prefix("fun ")?.split_once("=>")?;
    let binder = pystr::strip(binder);
    let words = arguments(body)?;
    if words != ["True"] {
        for part in words.split(|word| *word == "∧") {
            let (run, condition) = part.split_last()?;
            (*run == binder).then_some(())?;
            assume(condition)?;
        }
    }
    Some(needs)
}

pub(super) fn liveness(name: &str, body: &str, namespace: &str) -> Option<Liveness> {
    let words = arguments(body)?;
    let (init, step, assumed, start, goal) = match words.as_slice() {
        ["Temporal.leadsTo", init, step, assumed, start, goal] => {
            (init, step, assumed, Some(start), goal)
        }
        ["Temporal.eventually", init, step, assumed, goal] => (init, step, assumed, None, goal),
        _ => return None,
    };
    if !own(init, "init", namespace) || !own(step, "step", namespace) {
        return None;
    }
    Some(Liveness {
        name: name.to_string(),
        needs: fairness(assumed, namespace)?,
        start: start.map_or(Some(None), |start| predicate(start, namespace).map(Some))?,
        goal: predicate(goal, namespace)?,
    })
}

impl LeanSpec {
    pub(super) fn reachable_of(&self, id: &str) -> Option<&Predicate> {
        let name = self.named(id)?;
        self.machine
            .as_ref()?
            .reachable
            .iter()
            .find(|(reachable, _)| reachable == name)
            .map(|(_, goal)| goal)
    }

    pub(super) fn stable_of(&self, id: &str) -> Option<&Stable> {
        let name = self.named(id)?;
        self.machine
            .as_ref()?
            .stable
            .iter()
            .find(|stable| stable.name == name)
    }

    pub(super) fn liveness_of(&self, id: &str) -> Option<&Liveness> {
        let name = self.named(id)?;
        self.machine
            .as_ref()?
            .liveness
            .iter()
            .find(|liveness| liveness.name == name)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        super::testing::{
            LIVE,
            liveness_alone,
            parse,
        },
        *,
    };

    #[test]
    fn a_proof_takes_each_condition_from_its_place_in_the_conjunction() {
        let again = Need::Again("A.up".to_string());
        assert_eq!(
            assumption_terms(std::slice::from_ref(&again)),
            (
                "(List.forall_mem_cons.mpr ⟨(Temporal.holds_again.mpr h), (fun _ h => nomatch h)⟩)"
                    .to_string(),
                "(Temporal.holds_again.mp (h _ (.head _)))".to_string()
            )
        );
        let group = || Predicate::Named("up".to_string());
        let (each, whole) = assumption_terms(&[Need::Strong(group()), again, Need::Weak(group())]);
        let taken: Vec<&str> = each
            .split('⟨')
            .skip(1)
            .filter_map(|part| part.split(',').next())
            .collect();
        assert_eq!(
            taken,
            [
                "(Temporal.holds_strong.mpr h.1)",
                "(Temporal.holds_again.mpr h.2.1)",
                "(Temporal.holds_weak.mpr h.2.2)"
            ]
        );
        assert_eq!(
            whole,
            "⟨(Temporal.holds_strong.mp (h _ (.head _))), \
             (Temporal.holds_again.mp (h _ (.tail _ (.head _)))), \
             (Temporal.holds_weak.mp (h _ (.tail _ (.tail _ (.head _)))))⟩"
        );
        assert_eq!(
            assumption_terms(&[]),
            ("(fun _ h => nomatch h)".to_string(), "trivial".to_string())
        );
    }

    #[test]
    fn a_property_names_weak_and_strong_groups_and_any_other_shape_is_left_to_its_proof() {
        let read = |assumed: &str| fairness(assumed, "Door");
        let entering = || Predicate::Named("entering".to_string());
        assert_eq!(
            read("(Temporal.weak init step entering)"),
            Some(vec![Need::Weak(entering())])
        );
        assert_eq!(
            read(
                "(fun run => Temporal.strong Door.init Door.step Door.entering run ∧ \
                 Temporal.fair .turn run ∧ Temporal.weak init step (· = .turn) run)"
            ),
            Some(vec![
                Need::Strong(entering()),
                Need::Again(".turn".to_string()),
                Need::Weak(Predicate::Term("(· = .turn)".to_string()))
            ])
        );
        for other in [
            "assumed",
            "(assumed)",
            "(Temporal.weak start step entering)",
            "(fun run => (Temporal.weak init step entering run))",
            "(fun run => Temporal.weak init step entering run ∨ Temporal.fair .turn run)",
            "(fun run => Temporal.weak init step entering other)",
            "(fun (run : Nat → Action) => Temporal.weak init step entering run)",
        ] {
            assert_eq!(read(other), None, "{other}");
        }
    }

    #[test]
    fn a_liveness_property_under_fairness_alone_is_checked_and_any_other_is_left_to_its_proof() {
        let spec = parse(LIVE).expect("it parses");
        let liveness = spec
            .machine
            .expect("a liveness property makes a machine")
            .liveness;
        let found: Vec<(&str, Vec<&str>, Option<&Predicate>, &Predicate)> = liveness
            .iter()
            .map(|live| {
                (
                    live.name.as_str(),
                    live.needs
                        .iter()
                        .map(|need| match need {
                            Need::Again(action) => action.as_str(),
                            Need::Weak(_) | Need::Strong(_) => "a group",
                        })
                        .collect(),
                    live.start.as_ref(),
                    &live.goal,
                )
            })
            .collect();
        assert_eq!(
            found,
            [
                (
                    "a_fair_reset_empties_it",
                    vec!["Action.reset"],
                    Some(&Predicate::Named("positive".to_string())),
                    &Predicate::Term("(fun s => s.count = 0)".to_string())
                ),
                (
                    "two_comes",
                    vec!["Action.inc", "Action.reset"],
                    None,
                    &Predicate::Term("(fun s => s.count = 2)".to_string())
                ),
                (
                    "unfair",
                    vec![],
                    Some(&Predicate::Term("(fun s => 0 < s.count)".to_string())),
                    &Predicate::Term("(fun s => s.count = 0)".to_string())
                ),
            ]
        );
    }

    #[test]
    fn a_machine_with_liveness_alone_leaves_run_to_the_spec() {
        let live = liveness_alone().replace(
            "end Live",
            "def run (actions : List Action) : State := actions.foldl step init\n\nend Live",
        );
        let spec = parse(&live).expect("a spec with no invariant may define run");
        let machine = spec
            .machine
            .as_ref()
            .expect("its liveness properties make a machine");
        assert_eq!(machine.invariants, Vec::<String>::new());
        assert_eq!(machine.liveness.len(), 3);
        assert!(!spec.source.contains("_root_.Live.run"), "{}", spec.source);
    }

    #[test]
    fn a_liveness_property_whose_body_holds_a_blank_or_comment_line_is_read_whole() {
        let spec = parse(&liveness_alone().replace(
            "def unfair : Prop :=",
            "def or_small : Prop :=\n  Temporal.eventually init step (fun _ => True) (fun s => s.count = 2)\n\n  -- or it stays small\n  ∨ Temporal.always init step (fun s => s.count ≤ 2)\n\ndef unfair : Prop :=",
        ))
        .expect("it parses");
        let names: Vec<String> = spec
            .machine
            .expect("its liveness properties make a machine")
            .liveness
            .into_iter()
            .map(|live| live.name)
            .collect();
        assert_eq!(names, ["a_fair_reset_empties_it", "two_comes", "unfair"]);
    }

    #[test]
    fn a_liveness_property_in_an_indented_namespace_ends_at_the_next_declaration() {
        let spec = parse(
            "namespace Live\n\n  inductive Action where\n    | inc\n\n  def init : Nat := 0\n\n  def step (n : Nat) : Action → Nat\n    | .inc => n + 1\n\n  def one_comes : Prop :=\n    Temporal.eventually init step (Temporal.fair Action.inc) (fun n => n = 1)\n  def two_comes : Prop :=\n    Temporal.eventually init step\n      (Temporal.fair Action.inc) (fun n => n = 2)\n  theorem unrelated : True := trivial\n\nend Live\n",
        )
        .expect("it parses");
        let names: Vec<String> = spec
            .machine
            .expect("its liveness properties make a machine")
            .liveness
            .into_iter()
            .map(|live| live.name)
            .collect();
        assert_eq!(names, ["one_comes", "two_comes"]);
    }
}
