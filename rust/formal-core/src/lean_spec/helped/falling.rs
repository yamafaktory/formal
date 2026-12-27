//! The proof that each thread is served from a stated measure that every real step lowers.

use super::{
    HELPER as U,
    SIZE as N,
    THREAD as T,
    Terms,
    numbers,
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

/// What `grind` must know to compare the lengths of two lists.
const LISTS: &str = "List.length_tail, List.length_pos_iff";

/// `action` with the names of its arguments. The thread `thread` is the one at the place `at`.
fn taken(action: &str, types: &[String], at: Option<usize>, thread: &str) -> String {
    let name = |other: usize| {
        if at == Some(other) {
            format!(" {thread}")
        } else {
            format!(" b{other}")
        }
    };
    let names: Vec<String> = (0..types.len()).map(name).collect();
    format!("({action}{})", names.concat())
}

/// The arguments of an action as binders, without the one at the place `at`.
fn bound(types: &[String], at: Option<usize>) -> String {
    let binders = each(types, |other, kind| {
        if at == Some(other) {
            String::new()
        } else {
            format!(" (b{other} : {kind})")
        }
    });
    binders.concat()
}

/// The names of the facts that [`sums`] writes, those of one kind.
fn summed(kind: char, types: &[String], terms: &Terms) -> Vec<String> {
    let places = numbers(types);
    let sums = 0..terms.sums.len();
    sums.flat_map(|sum| places.iter().map(move |at| format!("{kind}{sum}_{at}")))
        .collect()
}

fn cleared(names: &[String]) -> String {
    let each_name = names.iter().map(|name| format!("(try clear {name}); "));
    each_name.collect::<Vec<_>>().concat()
}

/// How each sum of the measure changes. It stays the same (`z0`), or it changes only by the number of
/// the thread that acts: how it gets smaller (`p0_1`), and the exact change (`e0_1`), which costs
/// `grind` more time. The thread is one of the arguments, so each number gets a try.
fn sums(types: &[String], terms: &Terms) -> String {
    each(&terms.sums, |sum, (function, size)| {
        let next = |text: &str| renamed(text, &[("s", "formal_next"), ("t", T)]);
        let now = |text: &str| renamed(text, &[("t", T)]);
        let (before, after) = (now(function), next(function));
        let (size, sized) = (now(size), next(size));
        let old = format!("Temporal.total ({before}) ({size})");
        let new = format!("Temporal.total ({after}) ({sized})");
        let changes = numbers(types).into_iter().map(|at| {
            let given = format!(
                "(i := b{at}) (f := {before}) (g := {after}) (by rw [hs]) (by grind) (fun u e => by rw [hs]; simp [e])"
            );
            format!(
                "
       first
         | have p{sum}_{at} : ({after}) b{at} < ({before}) b{at} → {new} < {old} :=
             Temporal.total_change {given}
         | skip
       first
         | have e{sum}_{at} : {new} + ({before}) b{at} = {old} + ({after}) b{at} :=
             Temporal.total_balance {given}
         | skip"
            )
        });
        format!(
            "
       first
         | have z{sum} : {new} = {old} := by rw [hs]
         | skip{}",
            changes.collect::<Vec<_>>().concat()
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

    /// The fields that the measure uses and that hold neither a number nor a value for each thread.
    fn used<'a>(&self, terms: &'a Terms) -> Vec<&'a str> {
        let known = |field: &str| {
            self.helped.functions.iter().any(|name| name == field)
                || self.helped.numbers.contains(&format!("s.{field}"))
        };
        let state = format!("{}.{}.", self.namespace, self.state);
        let fields = terms.uses.iter();
        fields
            .filter_map(|name| name.strip_prefix(&state))
            .filter(|field| !known(field))
            .collect()
    }

    /// What `grind` knows about the measure: its functions, and the length of a list when it uses one.
    fn rules(&self, terms: &Terms) -> String {
        let lists = if self.used(terms).is_empty() {
            None
        } else {
            Some(LISTS)
        };
        let folded = Some(self.folded.as_str()).filter(|folded| !folded.is_empty());
        folded
            .into_iter()
            .chain(lists)
            .collect::<Vec<_>>()
            .join(", ")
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
        let used = each(&self.used(terms), |at, field| {
            format!("\n       have o{at} := congrArg {}.{field} hs", self.state)
        });
        functions.concat() + &numbers.concat() + &used.concat()
    }

    fn falls(&self, at: usize, (action, types): &(String, Vec<String>), terms: &Terms) -> String {
        let next = format!("(step s {})", taken(action, types, None, T));
        let binders = bound(types, None);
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
        let falling = cleared(&summed('p', types, terms));
        let exact = cleared(&summed('e', types, terms));
        let same = cleared(&each(&terms.sums, |sum, _| format!("z{sum}")));
        let phase = self
            .helped
            .labels
            .first()
            .map_or_else(String::new, |field| {
                format!(
                    "\n         | (exfalso; {same}{falling}{exact}cases c : s.{field} {T} <;> grind (splits := 20))"
                )
            });
        let by = format!("grind (splits := 10) [{}]", self.rules(terms));
        let first = format!("({exact}{by})");
        let last = format!("({falling}{by})");
        format!(
            "theorem formal_falls_{at} {{{N} {T} : Nat}} (h0 : {T} < {N}) (s : {}){binders} {}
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
       refine ⟨by {waiting}{same}{falling}{exact}clear {known} {changes}; first | (clear g; grind) | grind, ?_⟩
       simp only [formal_rank, {}] at *
       (repeat' split) <;> (try simp only [Temporal.lex_lt]) <;> first
         | {first}{phase}
         | {last})",
            self.state,
            self.holds(),
            self.less,
            self.opened(),
            sums(types, terms),
            self.fields(terms),
            self.defined,
            waits = self.waits,
        )
    }

    /// Since no thread can move, `action` changes nothing when the thread `u` is its argument at the
    /// place `at`. The step is taken with any other arguments, and once with a default for each of them,
    /// because `grind` finds no value for an argument that the guard does not compare.
    fn idles(
        &self,
        (index, action, types): (usize, &str, &[String]),
        at: Option<usize>,
        field: &str,
        terms: &Terms,
    ) -> String {
        let taken = taken(action, types, at, "u");
        let binders = bound(types, at);
        let every = if binders.is_empty() {
            String::new()
        } else {
            format!("∀{binders}, ")
        };
        let others = |name: &dyn Fn(usize) -> String| {
            let others = (0..types.len()).filter(|other| at != Some(*other));
            others.map(name).collect::<Vec<_>>().concat()
        };
        let names = others(&|other| format!(" b{other}"));
        let defaults = others(&|other| {
            let list = types[other].starts_with("List ");
            if list { " [default]" } else { " default" }.to_string()
        });
        let place = at.map_or_else(String::new, |at| format!("_{at}"));
        let known = format!("q{index}{place}");
        let state = self.state;
        let defined = &self.defined;
        let guarded = |mark: &str, open: &str, given: &str| {
            let step = format!("({known} u hu{given} g)");
            let used = each(&self.used(terms), |at, field| {
                format!(
                    "
       first
         | have {mark}{at}_{known} := fun u hu{open} g => congrArg {state}.{field} {step}
         | skip
       (try dsimp only at {mark}{at}_{known})"
                )
            });
            format!(
                "{}
       first
         | have {mark}_{known} := fun u hu{open} g => congrFun (congrArg {state}.{field} {step}) u
         | skip
       (try simp only [if_true] at {mark}_{known})",
                used.concat()
            )
        };
        let by_default = if names.is_empty() {
            String::new()
        } else {
            guarded("d", "", &defaults)
        };
        format!(
            "
  first
    | (have {known} : ∀ u, u < {N} → {every}step s {taken} = s := by
         intro u hu{names}
         refine idle u hu {taken} ?_
         simp [{defined}]
         done
       simp only [step, ite_eq_right_iff] at {known}{by_default}{}
       clear {known})
    | skip",
            guarded("o", &names, &names),
        )
    }

    /// Some thread can move. The proof assumes that none can, so the guard of each action is false,
    /// and rules out the phases of the threads one by one, from the lowest thread in each of them.
    fn moves(&self, terms: &Terms, field: &str, phases: &[String]) -> String {
        let group = renamed(&self.served.group, &[(U, "u")]);
        let idle = each(&self.helped.actions, |at, (action, types)| {
            let places = numbers(types);
            let places: Vec<Option<usize>> = if places.is_empty() {
                vec![None]
            } else {
                places.into_iter().map(Some).collect()
            };
            let one = |place: &Option<usize>| self.idles((at, action, types), *place, field, terms);
            places.iter().map(one).collect::<Vec<_>>().concat()
        });
        let any: Vec<String> = phases
            .iter()
            .map(|phase| renamed(phase, &[("t", "u")]))
            .collect();
        let folded = self.rules(terms);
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
            self.moves(terms, field, phases),
            self.stepped(actions),
            self.whole(id),
        ];
        Some(format!(
            "{HELPED}\nnamespace {namespace}\nset_option linter.all false\nset_option maxHeartbeats 2000000\n\n{}\nend {namespace}\n",
            parts.join("\n")
        ))
    }
}
