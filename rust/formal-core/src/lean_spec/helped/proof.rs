//! The text of the proof that each thread is served.

use super::{
    super::{
        LeanSpec,
        learn::LEARNED,
        syntax::parenthesized,
    },
    Guess,
    Helped,
    Served,
};

const HELPED: &str = include_str!("../../../lean/Helped.lean");

/// Closes one case of a step: it follows the step, splits its guards and leaves the rest to `grind`.
const OBLIGATION: &str = "first
    | (simp only [step] at * <;> split at hq <;> rename_i formal_guard <;> (first | simp only [if_pos formal_guard] at * | simp only [if_neg formal_guard] at *) <;> grind (branches := 40) (instances := 4000))
    | (simp only [step] at *; split at hq <;> grind (branches := 20))
    | (simp only [step] at *; split <;> grind (branches := 20))
    | (simp only [step] at *; grind (branches := 20))
    | grind (branches := 20)";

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

fn head(term: &str) -> &str {
    let inner = parenthesized(term).unwrap_or(term);
    inner.split_whitespace().next().unwrap_or(inner)
}

fn numbered(name: &str, count: usize, between: &str) -> String {
    let names: Vec<String> = (0..count).map(|at| format!("{name}{at}")).collect();
    names.join(between)
}

fn each(texts: &[String], line: impl Fn(usize, &str) -> String) -> Vec<String> {
    texts
        .iter()
        .enumerate()
        .map(|(at, text)| line(at, text))
        .collect()
}

struct Proof<'a> {
    served: &'a Served,
    helped: &'a Helped,
    guess: &'a Guess,
    clauses: &'a [String],
    state: &'a str,
    action: &'a str,
    own: Vec<String>,
    less: String,
    founded: String,
}

impl Proof<'_> {
    fn definitions(&self) -> String {
        let size = &self.served.size;
        let state = self.state;
        let facts: Vec<String> = self
            .helped
            .fixed
            .iter()
            .map(|field| format!("{field} = {size}"))
            .chain(self.clauses.iter().map(|clause| format!("({clause})")))
            .collect();
        let parts = each(&self.guess.measure, |_, part| {
            part.strip_prefix("at ").map_or_else(
                || format!("({part})"),
                |own| format!("(Temporal.atHelper (formal_helper t s) (fun u => {own}))"),
            )
        });
        format!(
            "def formal_facts ({size} : Nat) (s : {state}) : Prop :=\n  {}\n\
             def formal_helper (t : Nat) (s : {state}) (u : Nat) : Prop := {}\n\
             open Temporal Classical in\n\
             noncomputable def formal_rank (t : Nat) (s : {state}) : {} := {}\n",
            facts.join(" ∧\n  "),
            self.guess.helper.join(" ∧ "),
            vec!["Nat"; parts.len()].join(" × "),
            nested(&parts),
        )
    }

    fn facts(&self) -> String {
        let Served { size, start, .. } = self.served;
        let action = self.action;
        let began = head(start);
        let fixed = each(&self.helped.fixed, |at, field| {
            format!(
                "theorem formal_fixed_{at} {{{size} : Nat}} (h0 : 0 < {size}) : ∀ s, Temporal.Reachable {start} step s → {field} = {size} :=\n  \
                 Temporal.always_of_inductive (by first | rfl | simp [{began}])\n    \
                 (fun s a h => by cases a <;> simp only [step] <;> (try split) <;> grind [{began}])"
            )
        });
        let starts = each(&self.helped.starters, |_, name| {
            format!(" | exact ⟨[{name} {size}], by simp [step, init, {began}]⟩")
        });
        let proved: Vec<String> = (0..self.helped.fixed.len())
            .map(|at| format!("formal_fixed_{at} hn _ hs"))
            .chain((0..self.clauses.len()).map(|at| format!("{LEARNED}_{at}.always.holds actions")))
            .collect();
        format!(
            "{}
theorem formal_from {{{size} : Nat}} : Temporal.always {start} step (fun s => ∃ actions : List {action}, s = actions.foldl step init) :=
  Temporal.always_of_inductive (by first | exact ⟨[], rfl⟩{})
    (fun s a ⟨actions, h⟩ => ⟨actions ++ [a], by simp [h]⟩)
theorem formal_all {{{size} : Nat}} (hn : 0 < {size}) : Temporal.always {start} step (formal_facts {size}) := by
  intro s hs
  obtain ⟨actions, rfl⟩ := formal_from s hs
  exact ⟨{}⟩",
            fixed.join("\n"),
            starts.concat(),
            proved.join(", "),
        )
    }

    fn taken(&self) -> String {
        let count = self.helped.fixed.len() + self.clauses.len();
        format!("obtain ⟨{}⟩ := h", numbered("h", count, ", "))
    }

    fn name_of(&self, fact: &str) -> Option<String> {
        let at = self.clauses.iter().position(|clause| clause == fact)?;
        Some(format!("h{}", at + self.helped.fixed.len()))
    }

    /// The facts without those of the guess: each use of such a fact names a new thread, to which
    /// `grind` applies it again.
    fn known(&self) -> String {
        let taken = self.taken();
        let ranges: Vec<String> = self
            .guess
            .held
            .iter()
            .filter(|fact| fact.starts_with('∀'))
            .filter_map(|fact| self.name_of(fact))
            .collect();
        if ranges.is_empty() {
            taken
        } else {
            format!("{taken}\n  clear {}", ranges.join(" "))
        }
    }

    fn split(&self, thread: &str) -> String {
        each(&self.helped.labels, |at, field| {
            format!("cases c{at} : s.{field} {thread} <;> ")
        })
        .concat()
    }

    fn holds(&self) -> String {
        let Served { size, waits, .. } = self.served;
        format!("(h : formal_facts {size} s) (hp : {waits} s)")
    }

    fn given(&self) -> String {
        let Served { size, thread, .. } = self.served;
        format!(
            "{{{size} {thread} : Nat}} (h0 : {thread} < {size}) (s : {}) (a : {})",
            self.state, self.action
        )
    }

    fn lower(&self) -> String {
        let thread = &self.served.thread;
        format!(
            "{} (formal_rank {thread} (step s a)) (formal_rank {thread} s)",
            self.less
        )
    }

    fn some_helper(&self) -> String {
        let Served {
            size,
            thread,
            helper: u,
            ..
        } = self.served;
        let witnesses: Vec<String> = self
            .guess
            .held
            .iter()
            .filter_map(|fact| {
                let low = fact.split_once(", ")?.1.split_once(" ≤ ")?.0;
                Some(format!(
                    "\n    | (obtain ⟨w, hw⟩ := {} ({low}) (by grind) (by grind)\n       \
                     exact ⟨w, by {}grind, by grind⟩)",
                    self.name_of(fact)?,
                    self.split("w")
                ))
            })
            .chain(self.guess.helper.iter().filter_map(|condition| {
                let node = condition.strip_prefix("u = ")?;
                Some(format!("\n    | exact ⟨{node}, by grind, by grind⟩"))
            }))
            .collect();
        format!(
            "theorem formal_some {{{size} {thread} : Nat}} (h0 : {thread} < {size}) (s : {}) {} :
    ∃ {u}, {u} < {size} ∧ formal_helper {thread} s {u} := by
  {}
  simp only [formal_helper] at *
  first{}
    | grind (branches := 20)",
            self.state,
            self.holds(),
            self.taken(),
            witnesses.concat(),
        )
    }

    /// The goal when the helper of the next state may be another one, so that nothing is known
    /// about the numbers at the helper.
    fn passed_on(&self, rest: &str) -> String {
        let thread = &self.served.thread;
        format!(
            "simp only [formal_rank]\n    \
             generalize Temporal.atHelper (formal_helper {thread} (step s a)) = after\n    \
             generalize Temporal.atHelper (formal_helper {thread} s) = before\n    \
             simp only [formal_helper, {ORDERED}\n    \
             cases a <;> {rest}{OBLIGATION}"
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

    fn compared(&self, found: &str, rest: &str) -> String {
        if self.own.is_empty() {
            return format!(
                "simp only [formal_rank, formal_helper, {ORDERED}\n  cases a <;> {rest}{OBLIGATION}"
            );
        }
        let thread = &self.served.thread;
        format!(
            "{found}have one : ∀ v, formal_helper {thread} s v → v = w := by\n    \
             intro v hv\n    simp only [formal_helper] at hv hw\n    grind (branches := 20)\n  \
             by_cases hw' : formal_helper {thread} (step s a) w\n  \
             · have one' : ∀ v, formal_helper {thread} (step s a) v → v = w := by\n      \
             intro v hv\n      simp only [formal_helper] at hv hw hw'\n      cases a <;> {rest}{OBLIGATION}\n    \
             {}\n    cases a <;> {rest}{OBLIGATION}\n  \
             · clear one\n    {}",
            self.at_helper(),
            self.passed_on(rest),
        )
    }

    fn kept(&self) -> String {
        let Served {
            thread,
            waits,
            goal,
            ..
        } = self.served;
        let found = if self.own.is_empty() {
            ""
        } else {
            "obtain ⟨w, _, hw⟩ := formal_some h0 s h hp\n  "
        };
        format!(
            "theorem formal_kept {} {} (hq : ¬ {goal} (step s a)) :
    {waits} (step s a) ∧ ({} ∨ formal_rank {thread} (step s a) = formal_rank {thread} s) := by
  {found}{}
  {}",
            self.given(),
            self.holds(),
            self.lower(),
            self.known(),
            self.compared("", ""),
        )
    }

    fn same(&self) -> String {
        let Served {
            thread,
            helper: u,
            goal,
            ..
        } = self.served;
        let body = if self.own.is_empty() {
            self.compared("", "")
        } else {
            format!(
                "by_cases still : formal_helper {thread} (step s a) {u}\n  · exact .inr still\n  \
                 · left\n    {}",
                self.passed_on("")
            )
        };
        format!(
            "theorem formal_same {} ({u} : Nat) {}
    (hu : formal_helper {thread} s {u}) (hq : ¬ {goal} (step s a)) :
    {} ∨ formal_helper {thread} (step s a) {u} := by
  {}
  {body}",
            self.given(),
            self.holds(),
            self.lower(),
            self.known(),
        )
    }

    fn ready(&self) -> String {
        let Served {
            size,
            thread,
            helper: u,
            group,
            ..
        } = self.served;
        let kept = each(&self.helped.functions, |at, field| {
            format!(
                "  have g{at} : ∀ a, {group} a → (step s a).{field} {u} = s.{field} {u} := fun a h => by rw [all a h]"
            )
        });
        format!(
            "theorem formal_ready {{{size} {thread} : Nat}} (h0 : {thread} < {size}) (s : {}) ({u} : Nat) {} (hu : formal_helper {thread} s {u}) :
    Temporal.enabled step {group} s := by
  apply Classical.byContradiction
  intro no
  have all : ∀ a, {group} a → step s a = s := fun a h => Classical.byContradiction fun e => no ⟨a, h, e⟩
{}
  clear all no
  {}
  simp only [{}, forall_eq_or_imp, forall_eq, step, formal_helper] at {} hu
  first
    | grind (branches := 20)
    | ({}grind (branches := 20))",
            self.state,
            self.holds(),
            kept.join("\n"),
            self.known(),
            head(group),
            numbered("g", kept.len(), " "),
            self.split(u),
        )
    }

    fn helps(&self) -> String {
        let Served {
            thread,
            helper: u,
            group,
            goal,
            ..
        } = self.served;
        format!(
            "theorem formal_helps {} ({u} : Nat) {}
    (hu : formal_helper {thread} s {u}) (ha : {group} a) (hne : step s a ≠ s) (hq : ¬ {goal} (step s a)) :
    {} := by
  {}
  {}",
            self.given(),
            self.holds(),
            self.lower(),
            self.known(),
            self.compared(
                &format!("obtain ⟨w, hw⟩ : ∃ w, w = {u} := ⟨_, rfl⟩\n  subst hw\n  have hw := hu\n  "),
                &format!("simp only [{}] at ha <;> ", head(group)),
            ),
        )
    }

    fn whole(&self, id: &str) -> String {
        let Served {
            size,
            thread,
            start,
            helper: u,
            group,
            ..
        } = self.served;
        let some = each(&self.helped.starters, |_, name| {
            format!(" | exact ⟨{name} 0⟩")
        });
        format!(
            "theorem _root_.{id}.holds : _root_.{id} := by
  intro {size} {thread} ht
  exact Temporal.leadsTo_of_helper (inv := formal_facts {size}) {} (fun {u} => {group}) (· < {size})
    (fun run hr => hr)
    (by obtain ⟨run, h⟩ := @Temporal.strong_possible {} {} (by first{}) {start} step (fun {u} => {group})
        exact ⟨run, fun {u} _ => Temporal.weak_of_strong (h {u})⟩)
    (formal_all (Nat.zero_lt_of_lt ht)) (formal_rank {thread}) (formal_helper {thread})
    (fun s h hp _ => formal_some ht s h hp)
    (fun s a h hp _ hq => formal_kept ht s a h hp hq)
    (fun s a {u} h hp _ hu hq => formal_same ht s a {u} h hp hu hq)
    (fun s {u} h hp _ hu => formal_ready ht s {u} h hp hu)
    (fun s a {u} h hp _ hu ha hne hq => formal_helps ht s a {u} h hp hu ha hne hq)",
            self.founded,
            self.state,
            self.action,
            some.concat(),
        )
    }
}

impl LeanSpec {
    pub(super) fn served_proof(
        &self,
        id: &str,
        helped: &Helped,
        guess: &Guess,
        clauses: &[String],
    ) -> Option<String> {
        helped.starters.first()?;
        let machine = self.machine.as_ref()?;
        let (less, founded) = smaller(guess.measure.len());
        let proof = Proof {
            served: self.served_of(id)?,
            helped,
            guess,
            clauses,
            state: &machine.state,
            action: machine.action.as_ref()?,
            own: guess
                .measure
                .iter()
                .filter_map(|part| part.strip_prefix("at ").map(str::to_string))
                .collect(),
            less,
            founded,
        };
        let parts = [
            proof.definitions(),
            proof.facts(),
            proof.some_helper(),
            proof.kept(),
            proof.same(),
            proof.ready(),
            proof.helps(),
            proof.whole(id),
        ];
        let namespace = &self.namespace;
        Some(format!(
            "{HELPED}\nnamespace {namespace}\nset_option linter.all false\n\n{}\nend {namespace}\n",
            parts.join("\n")
        ))
    }
}
