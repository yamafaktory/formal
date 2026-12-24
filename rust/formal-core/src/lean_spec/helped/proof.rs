//! The text of the proof that each thread is served.

use super::{
    super::{
        LeanSpec,
        learn::LEARNED,
    },
    Guess,
    HELPER as U,
    Helped,
    SIZE as N,
    Served,
    THREAD as T,
};

const HELPED: &str = include_str!("../../../lean/Helped.lean");

const ORDERED: &str = "Temporal.lex_lt, Temporal.bit_lt, Temporal.bit_eq, Prod.mk.injEq] at *";

fn nested(terms: &[String]) -> String {
    match terms {
        [] => "()".to_string(),
        [one] => one.clone(),
        [first, rest @ ..] => format!("({first}, {})", nested(rest)),
    }
}

fn smaller(parts: usize) -> (String, String) {
    if parts < 2 {
        return ("(· < ·)".to_string(), "Nat.lt_wfRel.wf".to_string());
    }
    let (less, founded) = smaller(parts - 1);
    (
        format!("(Prod.Lex (· < ·) {less})"),
        format!("(Prod.lex ⟨(· < ·), Nat.lt_wfRel.wf⟩ ⟨{less}, {founded}⟩).wf"),
    )
}

fn numbered(name: &str, count: usize, between: &str) -> String {
    let names: Vec<String> = (0..count).map(|at| format!("{name}{at}")).collect();
    names.join(between)
}

fn each<P>(parts: &[P], line: impl Fn(usize, &P) -> String) -> Vec<String> {
    parts
        .iter()
        .enumerate()
        .map(|(at, part)| line(at, part))
        .collect()
}

/// What the proof knows about each reachable state.
struct Fact {
    text: String,
    proof: String,
    /// The first number that belongs to a thread, when the fact names a thread for each number
    /// from there.
    low: Option<String>,
}

struct Proof<'a> {
    served: &'a Served,
    helped: &'a Helped,
    guess: &'a Guess,
    facts: Vec<Fact>,
    state: &'a str,
    action: &'a str,
    /// The definitions of the spec, but `step`.
    defined: String,
    own: Vec<&'a str>,
    less: String,
    founded: String,
}

impl Proof<'_> {
    /// Closes one case of a step: it follows the step, splits its guards and leaves the rest to
    /// `grind`.
    fn obligation(&self) -> String {
        let step = format!("simp only [step, {}] at *", self.defined);
        format!(
            "first
    | ({step} <;> split at hq <;> rename_i formal_guard <;> (first | simp only [if_pos formal_guard] at * | simp only [if_neg formal_guard] at *) <;> grind (branches := 40) (instances := 4000))
    | ({step}; split at hq <;> grind (branches := 20))
    | ({step}; split <;> grind (branches := 20))
    | ({step}; grind (branches := 20))
    | grind (branches := 20)"
        )
    }

    fn definitions(&self) -> String {
        let state = self.state;
        let facts = each(&self.facts, |_, fact| format!("({})", fact.text));
        let parts = each(&self.guess.measure, |_, part| {
            if part.own {
                format!(
                    "(Temporal.atHelper (formal_helper t s) (fun u => {}))",
                    part.text
                )
            } else {
                format!("({})", part.text)
            }
        });
        format!(
            "def formal_facts ({N} : Nat) (s : {state}) : Prop :=\n  {}\n\
             def formal_helper (t : Nat) (s : {state}) (u : Nat) : Prop := {}\n\
             open Temporal Classical in\n\
             noncomputable def formal_rank (t : Nat) (s : {state}) : {} := {}\n",
            facts.join(" ∧\n  "),
            self.guess.helper.join(" ∧ "),
            vec!["Nat"; parts.len()].join(" × "),
            nested(&parts),
        )
    }

    fn reached(&self) -> String {
        let start = &self.served.start;
        let action = self.action;
        let defined = &self.defined;
        let fixed = each(&self.helped.fixed, |at, field| {
            format!(
                "theorem formal_fixed_{at} {{{N} : Nat}} (h0 : 0 < {N}) : ∀ s, Temporal.Reachable {start} step s → {field} = {N} :=\n  \
                 Temporal.always_of_inductive (by first | rfl | simp [{defined}])\n    \
                 (fun s a h => by cases a <;> simp only [step, {defined}] at * <;> (try split) <;> grind)"
            )
        });
        let starts = each(&self.helped.starters, |_, name| {
            format!(" | exact ⟨[{name} {N}], by simp [step, {defined}]⟩")
        });
        let proved = each(&self.facts, |_, fact| fact.proof.clone());
        format!(
            "{}
theorem formal_from {{{N} : Nat}} : Temporal.always {start} step (fun s => ∃ actions : List {action}, s = actions.foldl step init) :=
  Temporal.always_of_inductive (by first | exact ⟨[], rfl⟩{})
    (fun s a ⟨actions, h⟩ => ⟨actions ++ [a], by simp [h]⟩)
theorem formal_all {{{N} : Nat}} (hn : 0 < {N}) : Temporal.always {start} step (formal_facts {N}) := by
  intro s hs
  obtain ⟨actions, rfl⟩ := formal_from s hs
  exact ⟨{}⟩",
            fixed.join("\n"),
            starts.concat(),
            proved.join(", "),
        )
    }

    fn unfolded(&self) -> String {
        format!("(try simp only [{}] at *)", self.defined)
    }

    fn taken(&self) -> String {
        format!("obtain ⟨{}⟩ := h", numbered("h", self.facts.len(), ", "))
    }

    /// The facts without those that name a thread: each use of such a fact names a new one, to
    /// which `grind` applies it again.
    fn known(&self) -> String {
        let naming: String = self
            .facts
            .iter()
            .enumerate()
            .filter(|(_, fact)| fact.low.is_some())
            .map(|(at, _)| format!("\n  clear h{at}"))
            .collect::<Vec<_>>()
            .concat();
        format!("{}{naming}\n  {}", self.taken(), self.unfolded())
    }

    fn split(&self, thread: &str) -> String {
        each(&self.helped.labels, |at, field| {
            format!("cases c{at} : s.{field} {thread} <;> ")
        })
        .concat()
    }

    fn holds(&self) -> String {
        format!("(h : formal_facts {N} s) (hp : {} s)", self.served.waits)
    }

    fn given(&self) -> String {
        format!(
            "{{{N} {T} : Nat}} (h0 : {T} < {N}) (s : {}) (a : {})",
            self.state, self.action
        )
    }

    fn lower(&self) -> String {
        format!(
            "{} (formal_rank {T} (step s a)) (formal_rank {T} s)",
            self.less
        )
    }

    fn some_helper(&self) -> String {
        let split = self.split("w");
        let witnesses = each(&self.facts, |at, fact| {
            fact.low.as_ref().map_or_else(String::new, |low| {
                format!(
                    "\n    | (obtain ⟨w, hw⟩ := h{at} ({low}) (by grind) (by grind)\n       \
                     exact ⟨w, by {split}grind, by grind⟩)"
                )
            })
        });
        let named = self.guess.node.as_ref().map_or_else(String::new, |node| {
            format!("\n    | exact ⟨{node}, by grind, by grind⟩")
        });
        format!(
            "theorem formal_some {{{N} {T} : Nat}} (h0 : {T} < {N}) (s : {}) {} :
    ∃ {U}, {U} < {N} ∧ formal_helper {T} s {U} := by
  {}
  {}
  simp only [formal_helper] at *
  first{}{named}
    | exact ⟨{T}, by grind, by grind⟩
    | grind (branches := 20)",
            self.state,
            self.holds(),
            self.taken(),
            self.unfolded(),
            witnesses.concat(),
        )
    }

    /// The goal when the helper of the next state may be another one, so that nothing is known
    /// about the numbers at the helper.
    fn passed_on(&self) -> String {
        format!(
            "simp only [formal_rank]\n    \
             generalize Temporal.atHelper (formal_helper {T} (step s a)) = after\n    \
             generalize Temporal.atHelper (formal_helper {T} s) = before\n    \
             simp only [formal_helper, {ORDERED}\n    \
             cases a <;> {}",
            self.obligation()
        )
    }

    /// What `Temporal.atHelper` is at the helper `w`, before the step and after it.
    fn at_helper(&self) -> String {
        let equal = |name: &str, state: &str, one: &str| {
            each(&self.own, |at, own| {
                format!(
                    "have {name}{at} := Temporal.atHelper_eq (f := fun u => (fun s : {} => {own}) {state}) {one}\n    ",
                    self.state
                )
            })
            .concat()
        };
        let count = self.own.len();
        format!(
            "{}{}simp only [formal_rank, {}, {}]\n    \
             simp only [formal_helper, {ORDERED}\n    \
             clear one one' {} {}",
            equal("e", "s", "hw one"),
            equal("f", "(step s a)", "hw' one'"),
            numbered("e", count, ", "),
            numbered("f", count, ", "),
            numbered("e", count, " "),
            numbered("f", count, " "),
        )
    }

    /// Compares the measure before and after the step. `found` names the helper `w`.
    fn compared(&self, found: &str) -> String {
        let obligation = self.obligation();
        if self.own.is_empty() {
            return format!(
                "simp only [formal_rank, formal_helper, {ORDERED}\n  cases a <;> {obligation}"
            );
        }
        format!(
            "{found}\n  have one : ∀ v, formal_helper {T} s v → v = w := by\n    \
             intro v hv\n    simp only [formal_helper] at hv hw\n    grind (branches := 20)\n  \
             by_cases hw' : formal_helper {T} (step s a) w\n  \
             · have one' : ∀ v, formal_helper {T} (step s a) v → v = w := by\n      \
             intro v hv\n      simp only [formal_helper] at hv hw hw'\n      cases a <;> {obligation}\n    \
             {}\n    cases a <;> {obligation}\n  \
             · clear one\n    {}",
            self.at_helper(),
            self.passed_on(),
        )
    }

    fn kept(&self) -> String {
        let Served { waits, goal, .. } = self.served;
        let found = if self.own.is_empty() {
            ""
        } else {
            "obtain ⟨w, _, hw⟩ := formal_some h0 s h hp\n  "
        };
        format!(
            "theorem formal_kept {} {} (hq : ¬ {goal} (step s a)) :
    {waits} (step s a) ∧ ({} ∨ formal_rank {T} (step s a) = formal_rank {T} s) := by
  {found}{}
  {}",
            self.given(),
            self.holds(),
            self.lower(),
            self.known(),
            self.compared(""),
        )
    }

    fn same(&self) -> String {
        let body = if self.own.is_empty() {
            self.compared("")
        } else {
            format!(
                "by_cases still : formal_helper {T} (step s a) {U}\n  · exact .inr still\n  \
                 · left\n    {}",
                self.passed_on()
            )
        };
        format!(
            "theorem formal_same {} ({U} : Nat) {}
    (hu : formal_helper {T} s {U}) (hq : ¬ {} (step s a)) :
    {} ∨ formal_helper {T} (step s a) {U} := by
  {}
  {body}",
            self.given(),
            self.holds(),
            self.served.goal,
            self.lower(),
            self.known(),
        )
    }

    fn ready(&self) -> String {
        let group = &self.served.group;
        let kept = each(&self.helped.functions, |at, field| {
            format!(
                "  have g{at} : ∀ a, {group} a → (step s a).{field} {U} = s.{field} {U} := fun a h => by rw [all a h]"
            )
        });
        format!(
            "theorem formal_ready {{{N} {T} : Nat}} (h0 : {T} < {N}) (s : {}) ({U} : Nat) {} (hu : formal_helper {T} s {U}) :
    Temporal.enabled step {group} s := by
  apply Classical.byContradiction
  intro no
  have all : ∀ a, {group} a → step s a = s := fun a h => Classical.byContradiction fun e => no ⟨a, h, e⟩
{}
  clear all no
  {}
  simp only [forall_eq_or_imp, forall_eq, step, formal_helper, {}] at {} hu
  first
    | grind (branches := 20)
    | ({}grind (branches := 20))",
            self.state,
            self.holds(),
            kept.join("\n"),
            self.known(),
            self.defined,
            numbered("g", kept.len(), " "),
            self.split(U),
        )
    }

    fn helps(&self) -> String {
        let Served { group, goal, .. } = self.served;
        format!(
            "theorem formal_helps {} ({U} : Nat) {}
    (hu : formal_helper {T} s {U}) (ha : {group} a) (hne : step s a ≠ s) (hq : ¬ {goal} (step s a)) :
    {} := by
  {}
  {}",
            self.given(),
            self.holds(),
            self.lower(),
            self.known(),
            self.compared(&format!(
                "obtain ⟨w, hw⟩ : ∃ w, w = {U} := ⟨_, rfl⟩\n  subst hw\n  have hw := hu"
            )),
        )
    }

    fn whole(&self, id: &str) -> String {
        let Served { start, group, .. } = self.served;
        let some = each(&self.helped.starters, |_, name| {
            format!(" | exact ⟨{name} 0⟩")
        });
        format!(
            "theorem _root_.{id}.holds : _root_.{id} := by
  intro {N} {T} ht
  exact Temporal.leadsTo_of_helper (inv := formal_facts {N}) {} (fun {U} => {group}) (· < {N})
    (fun run hr => hr)
    (by obtain ⟨run, h⟩ := @Temporal.strong_possible {} {} (by first{}) {start} step (fun {U} => {group})
        exact ⟨run, fun {U} _ => Temporal.weak_of_strong (h {U})⟩)
    (formal_all (Nat.zero_lt_of_lt ht)) (formal_rank {T}) (formal_helper {T})
    (fun s h hp _ => formal_some ht s h hp)
    (fun s a h hp _ hq => formal_kept ht s a h hp hq)
    (fun s a {U} h hp _ hu hq => formal_same ht s a {U} h hp hu hq)
    (fun s {U} h hp _ hu => formal_ready ht s {U} h hp hu)
    (fun s a {U} h hp _ hu ha hne hq => formal_helps ht s a {U} h hp hu ha hne hq)",
            self.founded,
            self.state,
            self.action,
            some.concat(),
        )
    }
}

impl LeanSpec {
    fn known_facts(
        &self,
        helped: &Helped,
        guess: &Guess,
        invariants: &[&str],
        clauses: &[String],
    ) -> Vec<Fact> {
        let namespace = &self.namespace;
        let fixed = helped.fixed.iter().enumerate().map(|(at, field)| Fact {
            text: format!("{field} = {N}"),
            proof: format!("formal_fixed_{at} hn _ hs"),
            low: None,
        });
        let own = invariants.iter().map(|name| Fact {
            text: format!("{namespace}.{name} s"),
            proof: format!("{namespace}.{name}.always.holds actions"),
            low: None,
        });
        let learned = clauses.iter().enumerate().map(|(at, clause)| Fact {
            text: clause.clone(),
            proof: format!("{LEARNED}_{at}.always.holds actions"),
            low: guess
                .held
                .iter()
                .find(|held| held.fact == *clause)
                .and_then(|held| held.low.clone()),
        });
        let mut facts: Vec<Fact> = fixed.chain(own).chain(learned).collect();
        while facts.len() < 2 {
            facts.push(Fact {
                text: "True".to_string(),
                proof: "trivial".to_string(),
                low: None,
            });
        }
        facts
    }

    pub(super) fn served_proof(
        &self,
        id: &str,
        helped: &Helped,
        guess: &Guess,
        invariants: &[&str],
        clauses: &[String],
    ) -> Option<String> {
        helped.starters.first()?;
        let machine = self.machine.as_ref()?;
        let namespace = &self.namespace;
        let step = format!("{namespace}.step");
        let defined: Vec<&str> = self
            .definitions
            .iter()
            .filter(|name| **name != step && !self.properties.contains(name))
            .map(String::as_str)
            .collect();
        let (less, founded) = smaller(guess.measure.len());
        let proof = Proof {
            served: self.served_of(id)?,
            helped,
            guess,
            facts: self.known_facts(helped, guess, invariants, clauses),
            state: &machine.state,
            action: machine.action.as_ref()?,
            defined: defined.join(", "),
            own: guess
                .measure
                .iter()
                .filter(|part| part.own)
                .map(|part| part.text.as_str())
                .collect(),
            less,
            founded,
        };
        let parts = [
            proof.definitions(),
            proof.reached(),
            proof.some_helper(),
            proof.kept(),
            proof.same(),
            proof.ready(),
            proof.helps(),
            proof.whole(id),
        ];
        Some(format!(
            "{HELPED}\nnamespace {namespace}\nset_option linter.all false\n\n{}\nend {namespace}\n",
            parts.join("\n")
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_measure_compares_its_numbers_in_order() {
        let parts = ["a", "b", "c"].map(str::to_string);
        assert_eq!(nested(&parts), "(a, (b, c))");
        assert_eq!(nested(&parts[..1]), "a");
        assert_eq!(smaller(1).0, "(· < ·)");
        assert_eq!(
            smaller(3).0,
            "(Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))"
        );
        assert_eq!(numbered("h", 3, ", "), "h0, h1, h2");
    }
}
