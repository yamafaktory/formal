//! The proof that each thread is served from a stated measure that every real step lowers.

use super::{
    HELPER as U,
    SIZE as N,
    THREAD as T,
    Terms,
    proof::{
        HELPED,
        Proof,
        each,
        numbered,
    },
    renamed,
};

/// How often the proof goes through the phases to rule out those in which some thread can move.
const ROUNDS: usize = 3;

/// Whether a thread acts: an action then takes its number first.
fn acts(types: &[String]) -> bool {
    types.first().is_some_and(|kind| kind == "Nat")
}

/// The arguments of an action, without the thread that acts, each as a name and its type.
fn others(types: &[String]) -> Vec<(String, &String)> {
    let named = |(at, kind)| (format!("b{at}"), kind);
    let skipped = usize::from(acts(types));
    types.iter().skip(skipped).enumerate().map(named).collect()
}

/// `action` of the thread `thread`, when one acts, with the names of its other arguments.
fn taken(action: &str, types: &[String], thread: &str) -> String {
    let thread = if acts(types) {
        format!(" {thread}")
    } else {
        String::new()
    };
    let others = others(types);
    let names = others.iter().map(|(name, _)| format!(" {name}"));
    format!("({action}{thread}{})", names.collect::<Vec<_>>().concat())
}

fn bound(others: &[(String, &String)]) -> String {
    let binders = others
        .iter()
        .map(|(name, kind)| format!(" ({name} : {kind})"));
    binders.collect::<Vec<_>>().concat()
}

/// Each sum of the measure changes only by the number of the thread that acts: how it gets smaller
/// (`p0`), and the exact change (`e0`), which costs `grind` more time.
fn sums(terms: &Terms) -> String {
    each(&terms.sums, |at, (function, size)| {
        let next = |text: &str| renamed(text, &[("s", "formal_next"), ("t", T)]);
        let now = |text: &str| renamed(text, &[("t", T)]);
        let (before, after) = (now(function), next(function));
        let (size, sized) = (now(size), next(size));
        let old = format!("Temporal.total ({before}) ({size})");
        let new = format!("Temporal.total ({after}) ({sized})");
        let given = format!(
            "(i := i) (f := {before}) (g := {after}) (by rw [hs]) (by grind) (fun u e => by rw [hs]; simp [e])"
        );
        format!(
            "
       have p{at} : ({after}) i < ({before}) i → {new} < {old} :=
         Temporal.total_change {given}
       have e{at} : {new} + ({before}) i = {old} + ({after}) i :=
         Temporal.total_balance {given}"
        )
    })
    .concat()
}

impl Proof<'_> {
    /// The facts and the condition under which the thread waits, as lines that open them.
    fn opened(&self) -> String {
        let size = if self.helped.fixed.is_empty() {
            ""
        } else {
            "\n  subst h0"
        };
        format!("{}\n  {}{size}", self.taken("h", "h"), self.unfolded())
    }

    fn measured_by(&self, measure: &str, parts: usize) -> String {
        let Self { state, .. } = self;
        let facts = each(&self.facts, |_, fact| format!("({})", fact.text));
        format!(
            "def formal_facts ({N} : Nat) (s : {state}) : Prop :=
  {}
def formal_helper (_ : Nat) (s : {state}) ({U} : Nat) : Prop := Temporal.enabled step {} s
noncomputable def formal_rank (t : Nat) (s : {state}) : {} := {measure} t s
",
            facts.join(" ∧\n  "),
            self.served.group,
            vec!["Nat"; parts].join(" × "),
        )
    }

    /// The fields of the state after the step, each as an equation: those that hold a number or a
    /// value for each thread, and the others that the measure uses.
    fn fields(&self, terms: &Terms) -> String {
        let functions = each(&self.helped.functions, |at, field| {
            format!(
                "\n       have f{at} := fun u => congrFun (congrArg {}.{field} hs) u",
                self.state
            )
        });
        let numbers = each(&self.helped.numbers, |at, field| {
            format!(
                "\n       have n{at} := congrArg (fun s : {} => {field}) hs",
                self.state
            )
        });
        let known = |field: &str| {
            self.helped.functions.iter().any(|name| name == field)
                || self.helped.numbers.contains(&format!("s.{field}"))
        };
        let state = format!("{}.{}.", self.namespace, self.state);
        let used = terms.uses.iter().filter_map(|name| {
            let field = name.strip_prefix(&state)?;
            (!known(field)).then_some(field)
        });
        let used: Vec<String> = used
            .enumerate()
            .map(|(at, field)| format!("\n       have o{at} := congrArg {}.{field} hs", self.state))
            .collect();
        functions.concat() + &numbers.concat() + &used.concat()
    }

    fn falls(&self, at: usize, (action, types): &(String, Vec<String>), terms: &Terms) -> String {
        let others = others(types);
        let next = format!("(step s {})", taken(action, types, "i"));
        let binders = bound(&others);
        let acting = if acts(types) { " (i : Nat)" } else { "" };
        let goal = &self.served.goal;
        let left = usize::from(!self.helped.fixed.is_empty());
        let known: Vec<String> = (left..self.facts.len())
            .map(|at| format!("h{at}"))
            .collect();
        let known = known.join(" ");
        let functions = self.helped.functions.len();
        let waiting = (0..functions)
            .map(|at| format!("have w{at} := f{at} {T}; "))
            .collect::<Vec<_>>()
            .concat();
        let changes = numbered("f", functions, " ");
        let summed = if acts(types) { terms.sums.len() } else { 0 };
        let falling = numbered("p", summed, " ");
        let exact = numbered("e", summed, " ");
        let without = |names: &str| {
            if summed == 0 {
                String::new()
            } else {
                format!("clear {names}; ")
            }
        };
        let phase = self
            .helped
            .labels
            .first()
            .map_or_else(String::new, |field| {
                format!(
                    "\n         | (exfalso; {}cases c : s.{field} {T} <;> grind (splits := 20))",
                    without(&format!("{falling} {exact}"))
                )
            });
        let by = format!("grind (splits := 10) [{}]", self.folded);
        let first = format!("({}{by})", without(&exact));
        let last = format!("({}{by})", without(&falling));
        format!(
            "theorem formal_falls_{at} {{{N} {T} : Nat}} (h0 : {T} < {N}) (s : {}){acting}{binders} {}
    (hq : ¬ {goal} {next}) (ne : {next} ≠ s) :
    {waits} {next} ∧ {} (formal_rank {T} {next}) (formal_rank {T} s) := by
  have formal_size := h0
  {}
  obtain ⟨formal_next, hs⟩ : ∃ s', s' = {next} := ⟨_, rfl⟩
  rw [← hs] at hq ne ⊢
  simp only [step] at hs
  (try split at hs) <;> first
    | exact absurd hs ne
    | (exfalso; omega)
    | ((try rename_i g){}{}
       (try dsimp only at *)
       clear hs ne
       refine ⟨by {waiting}clear {known} {falling} {exact} {changes}; first | (clear g; grind) | grind, ?_⟩
       simp only [formal_rank, {}] at *
       (repeat' split) <;> (try simp only [Temporal.lex_lt]) <;> first
         | {first}{phase}
         | {last})",
            self.state,
            self.holds(),
            self.less,
            self.opened(),
            if acts(types) { sums(terms) } else { String::new() },
            self.fields(terms),
            self.defined,
            waits = self.waits,
        )
    }

    /// Some thread can move. The proof assumes that none can, so the guard of each action is false,
    /// and rules out the phases of the threads one by one, from the lowest thread in each of them.
    fn moves(&self, field: &str, phases: &[String]) -> String {
        let group = renamed(&self.served.group, &[(U, "u")]);
        let idle = each(&self.helped.actions, |at, (action, types)| {
            let others = others(types);
            let action = taken(action, types, "u");
            let binders = bound(&others);
            let every = if others.is_empty() {
                String::new()
            } else {
                format!("∀{binders}, ")
            };
            let names = others.iter().map(|(name, _)| format!(" {name}"));
            let names = names.collect::<Vec<_>>().concat();
            let (open, given): (Vec<String>, Vec<String>) = others
                .iter()
                .map(|(name, kind)| {
                    if kind.starts_with("List ") {
                        (String::new(), " [default]".to_string())
                    } else {
                        (format!(" {name}"), format!(" {name}"))
                    }
                })
                .unzip();
            let (open, given) = (open.concat(), given.concat());
            format!(
                "
  first
    | (have q{at} : ∀ u, u < {N} → {every}step s {action} = s := by
         intro u hu{names}
         refine idle u hu {action} ?_
         simp [{defined}]
         done
       simp only [step, ite_eq_right_iff] at q{at}
       replace q{at} := fun u hu{open} g => congrFun (congrArg {}.{field} (q{at} u hu{given} g)) u
       simp only [if_true] at q{at})
    | skip",
                self.state,
                defined = self.defined,
            )
        });
        let any: Vec<String> = phases
            .iter()
            .map(|phase| renamed(phase, &[("t", "u")]))
            .collect();
        let folded = &self.folded;
        let round = any
            .iter()
            .map(|phase| {
                format!(
                    "
  first
    | (have r : ∀ u, ¬ ({phase}) := by
         rcases Temporal.least_or_none (fun u => {phase}) with no | ⟨i, hi, low⟩
         · exact no
         · exfalso
           (try dsimp only at hi low)
           grind (splits := 20) [{folded}]
       simp only [r, false_or, or_false] at every
       clear r)
    | skip"
                )
            })
            .collect::<Vec<_>>()
            .concat()
            .repeat(ROUNDS);
        format!(
            "theorem formal_some {{{N} {T} : Nat}} (h0 : {T} < {N}) (s : {}) {} :
    ∃ {U}, {U} < {N} ∧ formal_helper {T} s {U} := by
  have formal_size := h0
  apply Classical.byContradiction
  intro none
  have idle : ∀ u, u < {N} → ∀ a, {group} a → step s a = s := fun u hu a ha =>
    Classical.byContradiction fun ne => none ⟨u, hu, a, ha, ne⟩{}
  clear none idle
  {}
  have every : ∀ u, {} := by
    intro u
    cases s.{field} u <;> simp
  revert hp{round}
  intro hp
  have formal_waiting := every {T}
  grind (splits := 20) [{folded}]",
            self.state,
            self.holds(),
            idle.concat(),
            self.opened(),
            any.join(" ∨ "),
        )
    }

    /// Each step that changes the state lowers the measure, from the theorem of its action.
    fn stepped(&self, actions: &[(String, Vec<String>)]) -> String {
        let waits = &self.waits;
        let goal = &self.served.goal;
        let each_action = actions
            .iter()
            .map(|(_, types)| types.len())
            .enumerate()
            .map(|(at, others)| {
                format!(
                    "\n    | exact formal_falls_{at} h0 s{} h hp hq ne",
                    " _".repeat(others)
                )
            })
            .collect::<Vec<_>>()
            .concat();
        let given = self.given();
        let holds = self.holds();
        let lower = self.lower();
        let next = format!("(h' : formal_facts {N} (step s a))");
        format!(
            "theorem formal_lowers {given} {holds} (hq : ¬ {goal} (step s a)) (ne : step s a ≠ s) :
    {waits} (step s a) ∧ {lower} := by
  cases a <;> first{each_action}
theorem formal_kept {given} {holds} {next} (hq : ¬ {goal} (step s a)) :
    {waits} (step s a) ∧ ({lower} ∨ formal_rank {T} (step s a) = formal_rank {T} s) :=
  (Classical.em (step s a = s)).elim (fun e => by rw [e]; exact ⟨hp, .inr rfl⟩)
    (fun ne => (formal_lowers h0 s a h hp hq ne).imp id .inl)
theorem formal_same {given} ({U} : Nat) {holds} {next} (hu : formal_helper {T} s {U})
    (hq : ¬ {goal} (step s a)) : {lower} ∨ formal_helper {T} (step s a) {U} :=
  (Classical.em (step s a = s)).elim (fun e => .inr (by rw [e]; exact hu))
    (fun ne => .inl (formal_lowers h0 s a h hp hq ne).2)
theorem formal_ready {{{N} {T} : Nat}} (_ : {T} < {N}) (s : {}) ({U} : Nat) {holds}
    (hu : formal_helper {T} s {U}) : Temporal.enabled step {group} s := hu
theorem formal_helps {given} ({U} : Nat) {holds} {next} (_ : formal_helper {T} s {U})
    (_ : {group} a) (ne : step s a ≠ s) (hq : ¬ {goal} (step s a)) : {lower} :=
  (formal_lowers h0 s a h hp hq ne).2",
            self.state,
            group = self.served.group,
        )
    }

    /// The proof of `id` from `measure`. It needs a field whose values are the phases of a thread.
    pub(super) fn falling(&self, id: &str, measure: &str) -> Option<String> {
        let terms = self.helped.terms.as_ref()?;
        let field = self.helped.labels.first()?;
        let phases = self.helped.phases.first()?;
        let actions = &self.helped.actions;
        let falls = each(actions, |at, action| self.falls(at, action, terms));
        let namespace = self.namespace;
        let parts = [
            self.measured_by(measure, self.guess.measure.len()),
            self.reached(),
            falls.join("\n"),
            self.moves(field, phases),
            self.stepped(actions),
            self.whole(id),
        ];
        Some(format!(
            "{HELPED}\nnamespace {namespace}\nset_option linter.all false\nset_option maxHeartbeats 2000000\n\n{}\nend {namespace}\n",
            parts.join("\n")
        ))
    }
}
