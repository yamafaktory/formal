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
    renamed,
};

pub(super) const HELPED: &str = include_str!("../../../lean/Helped.lean");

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

pub(super) fn numbered(name: &str, count: usize, between: &str) -> String {
    let names: Vec<String> = (0..count).map(|at| format!("{name}{at}")).collect();
    names.join(between)
}

pub(super) fn each<P>(parts: &[P], line: impl Fn(usize, &P) -> String) -> Vec<String> {
    parts
        .iter()
        .enumerate()
        .map(|(at, part)| line(at, part))
        .collect()
}

/// `text` as a block in parentheses, five columns to the right.
fn shifted(text: &str) -> String {
    text.replace('\n', "\n     ")
}

/// What the proof knows about each reachable state.
pub(super) struct Fact {
    pub(super) text: String,
    pub(super) proof: String,
    /// The first number that belongs to a thread, when the fact names a thread for each number
    /// from there.
    low: Option<String>,
}

pub(super) struct Proof<'a> {
    pub(super) served: &'a Served,
    /// Where the thread waits, with each phase that it passes through before its goal.
    pub(super) waits: String,
    pub(super) helped: &'a Helped,
    pub(super) guess: &'a Guess,
    pub(super) namespace: &'a str,
    /// The invariants that the facts hold.
    invariants: String,
    pub(super) facts: Vec<Fact>,
    pub(super) state: &'a str,
    pub(super) action: &'a str,
    /// The definitions of the spec, but `step`.
    pub(super) defined: String,
    /// The functions that a stated measure uses, when each step lowers it. They stay folded, because
    /// Lean would otherwise split the cases of each of them in every hypothesis.
    pub(super) folded: String,
    own: Vec<&'a str>,
    pub(super) less: String,
    founded: String,
    /// Whether the spec states the measure, which can then hold an `if`.
    stated: bool,
}

impl Proof<'_> {
    /// Closes one case of a step: it follows the step, splits its guards and leaves the rest to
    /// `grind`.
    fn obligation(&self) -> String {
        let step = format!("simp only [step, {}] at *", self.defined);
        let guarded = |between: &str| {
            format!(
                "({step} <;> split at hq <;> rename_i formal_guard <;> (first | simp only [if_pos formal_guard] at * | simp only [if_neg formal_guard] at *) <;> {between}grind (branches := 40) (instances := 4000))"
            )
        };
        let split = if self.stated {
            format!("\n    | {}", guarded("(repeat' split) <;> "))
        } else {
            String::new()
        };
        format!(
            "first{split}
    | {guarded}
    | ({step}; split at hq <;> grind (branches := 20))
    | ({step}; split <;> grind (branches := 20))
    | ({step}; grind (branches := 20))
    | grind (branches := 20)",
            guarded = guarded("")
        )
    }

    /// The conditions on the helper. A predicate of the spec can also hold past the last thread.
    fn bounded(&self) -> String {
        let named = self
            .guess
            .helper
            .iter()
            .any(|condition| condition.starts_with(self.namespace));
        let size = self.helped.fixed.iter().take(usize::from(named));
        let conditions: Vec<String> = size
            .map(|size| format!("u < {size}"))
            .chain(self.guess.helper.iter().cloned())
            .collect();
        conditions.join(" ∧ ")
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
             open Classical in\n\
             noncomputable def formal_rank (t : Nat) (s : {state}) : {} := {}\n",
            facts.join(" ∧\n  "),
            self.bounded(),
            vec!["Nat"; parts.len()].join(" × "),
            nested(&parts),
        )
    }

    pub(super) fn reached(&self) -> String {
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
        let starts = each(&self.helped.starts(N), |_, action| {
            format!(" | exact ⟨[{action}], by simp [step, {defined}]⟩")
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

    pub(super) fn unfolded(&self) -> String {
        format!("(try simp only [{}] at *)", self.defined)
    }

    /// The facts, as `name` and a number each, from the hypothesis `held`.
    pub(super) fn taken(&self, name: &str, held: &str) -> String {
        format!(
            "obtain ⟨{}⟩ := {held}",
            numbered(name, self.facts.len(), ", ")
        )
    }

    /// The facts without those that name a thread: each use of such a fact names a new one, to
    /// which `grind` applies it again.
    fn known(&self, name: &str, held: &str) -> String {
        let naming = each(&self.facts, |at, fact| {
            fact.low
                .as_ref()
                .map_or_else(String::new, |_| format!("\n  clear {name}{at}"))
        });
        format!("{}{}", self.taken(name, held), naming.concat())
    }

    /// What `Temporal.atHelper` is at the helper `helper` of `state`, where `one` says that it is
    /// the only one.
    fn measured(&self, name: &str, state: &str, helper: &str, one: &str) -> String {
        each(&self.own, |at, own| {
            format!(
                "\n  have {name}{at} := Temporal.atHelper_eq (f := fun u => (fun (t : Nat) (s : {}) => {own}) {T} {state}) {helper} ({one})",
                self.state
            )
        })
        .concat()
    }

    /// Closes the goal from the facts alone. It keeps each predicate of the spec as one term first,
    /// because `grind` otherwise splits the cases of each of them.
    fn by_facts(&self) -> String {
        format!(
            "(simp only [{}formal_helper] at *; grind (branches := 20))
    | ({}; simp only [formal_helper] at *; grind (branches := 20))",
            self.invariants,
            self.unfolded(),
        )
    }

    /// Compares the measure at the helper `w` with the one at the next helper, which the facts about
    /// the next state name.
    fn next_helper(&self) -> String {
        let count = self.own.len();
        format!(
            "have waits := formal_waits h0 s a h hp hq
  obtain ⟨v, _, hv⟩ := formal_some h0 (step s a) h' waits{}{}
  {}
  {}
  simp only [formal_rank, {}, {}]
  clear {} {}
  simp only [formal_helper, {ORDERED}
  cases a <;> simp only [step] at * <;> first
    | (split at hq <;> rename_i formal_guard <;>
        (first | simp only [if_pos formal_guard] at * | simp only [if_neg formal_guard] at *) <;>
        {unfolded} <;> grind (branches := 60) (instances := 6000))
    | ({unfolded}; grind (branches := 60) (instances := 6000))",
            self.measured("e", "s", "hw", "fun u hu => formal_one h0 s u _ h hp hu hw"),
            self.measured(
                "f",
                "(step s a)",
                "hv",
                "fun u hu => formal_one h0 (step s a) u _ h' waits hu hv"
            ),
            self.known("h", "h"),
            self.known("k", "h'"),
            numbered("e", count, ", "),
            numbered("f", count, ", "),
            numbered("e", count, " "),
            numbered("f", count, " "),
            unfolded = self.unfolded(),
        )
    }

    /// The helper is one thread, so a step that takes the help away from it hands it to the next.
    fn handed_over(&self) -> String {
        if self.own.is_empty() {
            return String::new();
        }
        let Self { state, .. } = self;
        let waits = &self.waits;
        let goal = &self.served.goal;
        format!(
            "theorem formal_one {{{N} {T} : Nat}} (h0 : {T} < {N}) (s : {state}) (v w : Nat) {holds}
    (hv : formal_helper {T} s v) (hw : formal_helper {T} s w) : v = w := by
  {known}
  first
    | {by_facts}
theorem formal_waits {given} {holds} (hq : ¬ {goal} (step s a)) :
    {waits} (step s a) := by
  {known}
  cases a <;> {obligation}
theorem formal_passes {given} (w : Nat) {holds} (h' : formal_facts {N} (step s a))
    (hw : formal_helper {T} s w) (no : ¬ formal_helper {T} (step s a) w) (hq : ¬ {goal} (step s a)) :
    {} := by
  first
    | ({})
    | ({})",
            self.lower(),
            shifted(&format!("{}\n  clear h'\n  {}", self.known("h", "h"), self.passed_on())),
            shifted(&self.next_helper()),
            given = self.given(),
            holds = self.holds(),
            known = self.known("h", "h"),
            by_facts = self.by_facts(),
            obligation = self.obligation(),
        )
    }

    fn split(&self, thread: &str) -> String {
        each(&self.helped.labels, |at, field| {
            format!("cases c{at} : s.{field} {thread} <;> ")
        })
        .concat()
    }

    pub(super) fn holds(&self) -> String {
        format!("(h : formal_facts {N} s) (hp : {} s)", self.waits)
    }

    pub(super) fn given(&self) -> String {
        format!(
            "{{{N} {T} : Nat}} (h0 : {T} < {N}) (s : {}) (a : {})",
            self.state, self.action
        )
    }

    pub(super) fn lower(&self) -> String {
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
  first
    | (simp only [{}formal_helper] at *; grind (branches := 20))
    | skip
  all_goals simp only [formal_helper, {}] at *
  all_goals first{}{named}
    | exact ⟨{T}, by grind, by grind⟩
    | grind (branches := 20)",
            self.state,
            self.holds(),
            self.taken("h", "h"),
            self.invariants,
            self.defined,
            witnesses.concat(),
        )
    }

    /// The goal when the helper of the next state may be another one, so that nothing is known
    /// about the numbers at the helper.
    fn passed_on(&self) -> String {
        format!(
            "simp only [formal_rank]\n  \
             generalize Temporal.atHelper (formal_helper {T} (step s a)) = after\n  \
             generalize Temporal.atHelper (formal_helper {T} s) = before\n  \
             simp only [formal_helper, {ORDERED}\n  \
             cases a <;> {}",
            self.obligation()
        )
    }

    /// Compares the measure before and after the step. `found` names the helper `w`, and `passed`
    /// states the goal from `less`, a proof that the measure gets smaller.
    fn compared(&self, found: &str, passed: &str) -> String {
        let obligation = self.obligation();
        let known = self.known("h", "h");
        if self.own.is_empty() {
            return format!(
                "clear h'\n  {known}\n  simp only [formal_rank, formal_helper, {ORDERED}\n  cases a <;> {obligation}"
            );
        }
        let count = self.own.len();
        let inner = |text: &str| text.replace('\n', "\n  ");
        format!(
            "{found}\n  by_cases hw' : formal_helper {T} (step s a) w\n  \
             · have waits := formal_waits h0 s a h hp hq{}{}\n    \
             clear h' waits\n    {}\n    \
             simp only [formal_rank, {}, {}]\n    \
             simp only [formal_helper, {ORDERED}\n    \
             clear {} {}\n    cases a <;> {obligation}\n  \
             · have less := formal_passes h0 s a w h hp h' hw hw' hq\n    {passed}",
            inner(&self.measured("e", "s", "hw", "fun v hv => formal_one h0 s v w h hp hv hw")),
            inner(&self.measured(
                "f",
                "(step s a)",
                "hw'",
                "fun v hv => formal_one h0 (step s a) v w h' waits hv hw'"
            )),
            inner(&known),
            numbered("e", count, ", "),
            numbered("f", count, ", "),
            numbered("e", count, " "),
            numbered("f", count, " "),
        )
    }

    fn kept(&self) -> String {
        let waits = &self.waits;
        let goal = &self.served.goal;
        format!(
            "theorem formal_kept {} {} (h' : formal_facts {N} (step s a)) (hq : ¬ {goal} (step s a)) :
    {waits} (step s a) ∧ ({} ∨ formal_rank {T} (step s a) = formal_rank {T} s) := by
  {}",
            self.given(),
            self.holds(),
            self.lower(),
            self.compared(
                "obtain ⟨w, _, hw⟩ := formal_some h0 s h hp",
                "exact ⟨formal_waits h0 s a h hp hq, .inl less⟩",
            ),
        )
    }

    fn same(&self) -> String {
        let body = if self.own.is_empty() {
            self.compared("", "")
        } else {
            format!(
                "by_cases still : formal_helper {T} (step s a) {U}\n  · exact .inr still\n  \
                 · exact .inl (formal_passes h0 s a {U} h hp h' hu still hq)"
            )
        };
        format!(
            "theorem formal_same {} ({U} : Nat) {} (h' : formal_facts {N} (step s a))
    (hu : formal_helper {T} s {U}) (hq : ¬ {} (step s a)) :
    {} ∨ formal_helper {T} (step s a) {U} := by
  {body}",
            self.given(),
            self.holds(),
            self.served.goal,
            self.lower(),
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
    | ({}grind (branches := 20))
    | ({}; grind (branches := 20))",
            self.state,
            self.holds(),
            kept.join("\n"),
            self.known("h", "h"),
            self.defined,
            numbered("g", kept.len(), " "),
            self.split(U),
            self.unfolded(),
        )
    }

    fn helps(&self) -> String {
        let Served { group, goal, .. } = self.served;
        format!(
            "theorem formal_helps {} ({U} : Nat) {}
    (h' : formal_facts {N} (step s a)) (hu : formal_helper {T} s {U}) (ha : {group} a) (hne : step s a ≠ s) (hq : ¬ {goal} (step s a)) :
    {} := by
  {}",
            self.given(),
            self.holds(),
            self.lower(),
            self.compared(
                &format!("obtain ⟨w, hw⟩ : ∃ w, w = {U} := ⟨_, rfl⟩\n  subst hw\n  have hw := hu"),
                "exact less",
            ),
        )
    }

    pub(super) fn whole(&self, id: &str) -> String {
        let Served {
            start,
            group,
            waits,
            ..
        } = self.served;
        let wider = self.helped.waits.as_ref().map_or_else(String::new, |_| {
            format!(
                "refine Temporal.leadsTo_of_wider (wider := {}) (fun s r (hp : {waits} s) => by\n  \
                 have h := facts _ r\n  clear facts\n  {}\n  {}\n  grind) ?_\n  ",
                self.waits,
                self.known("h", "h"),
                self.unfolded(),
            )
        });
        let some = each(&self.helped.starts("0"), |_, action| {
            format!(" | exact ⟨{action}⟩")
        });
        format!(
            "theorem _root_.{id}.holds : _root_.{id} := by
  intro {N} {T} ht
  have facts := formal_all (Nat.zero_lt_of_lt ht)
  {wider}exact Temporal.leadsTo_of_helper (inv := Temporal.Reachable {start} step) {} (fun {U} => {group}) (· < {N})
    (fun run hr => hr)
    (by obtain ⟨run, h⟩ := @Temporal.strong_possible {} {} (by first{}) {start} step (fun {U} => {group})
        exact ⟨run, fun {U} _ => Temporal.weak_of_strong (h {U})⟩)
    (fun _ r => r) (formal_rank {T}) (formal_helper {T})
    (fun s h hp _ => formal_some ht s (facts _ h) hp)
    (fun s a h hp _ hq => formal_kept ht s a (facts _ h) hp (facts _ (.next a h)) hq)
    (fun s a {U} h hp _ hu hq => formal_same ht s a {U} (facts _ h) hp (facts _ (.next a h)) hu hq)
    (fun s {U} h hp _ hu => formal_ready ht s {U} (facts _ h) hp hu)
    (fun s a {U} h hp _ hu ha hne hq => formal_helps ht s a {U} (facts _ h) hp (facts _ (.next a h)) hu ha hne hq)",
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
        if helped.starts(N).is_empty() {
            return None;
        }
        let machine = self.machine.as_ref()?;
        let namespace = &self.namespace;
        let step = format!("{namespace}.step");
        let served = self.served_of(id)?;
        let falling = self
            .part_of(served, "helper")
            .is_none()
            .then(|| self.measure_of(served))
            .flatten();
        let measured: &[String] = match (&falling, &helped.terms) {
            (Some(_), Some(terms)) => &terms.uses,
            _ => &[],
        };
        let (folded, defined): (Vec<&str>, Vec<&str>) = self
            .definitions
            .iter()
            .filter(|name| **name != step && !self.properties.contains(name))
            .map(String::as_str)
            .partition(|name| measured.iter().any(|used| used == name));
        let (less, founded) = smaller(guess.measure.len());
        let waits = helped.waits.as_ref().map_or_else(
            || served.waits.clone(),
            |phases| format!("(fun s => {})", renamed(phases, &[("t", T)])),
        );
        let proof = Proof {
            served,
            waits,
            helped,
            guess,
            namespace,
            invariants: each(invariants, |_, name| format!("{namespace}.{name}, ")).concat(),
            facts: self.known_facts(helped, guess, invariants, clauses),
            state: &machine.state,
            action: machine.action.as_ref()?,
            defined: defined.join(", "),
            folded: folded.join(", "),
            own: guess
                .measure
                .iter()
                .filter(|part| part.own)
                .map(|part| part.text.as_str())
                .collect(),
            less,
            founded,
            stated: self.measure_of(served).is_some(),
        };
        if let Some(measure) = falling {
            return proof.falling(id, &measure);
        }
        let parts = [
            proof.definitions(),
            proof.reached(),
            proof.some_helper(),
            proof.handed_over(),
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
