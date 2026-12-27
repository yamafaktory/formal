//! The search for a counterexample to a property.

use std::sync::OnceLock;

use regex::Regex;

use super::{
    LeanSpec,
    blanked,
    imports::import_lines,
    syntax::{
        IDENTIFIER,
        pattern,
    },
    trace::TRACE_IMPORT,
};
use crate::lean_text::{
    imports,
    without_comments,
    without_strings,
};

const AID_IMPORT: &str = "FormalSearch";

pub(super) const COUNTED: &str = "#formal_counted";

pub(super) const SEARCHABLE: &str = "open scoped FormalRefute in #formal_searchable";

/// The module that lets a search test what a spec defines: random values of its types, and a
/// decision for each of its conditions.
pub const AID_SOURCE: &str = include_str!("../../lean/FormalSearch.lean");

const SEARCH_IMPORT: &str = "Plausible";

pub(super) const SEED: u32 = 0;

const TYPED_GOALS: [&str; 2] = [
    "set_option pp.numericTypes true",
    "set_option pp.coercions.types true",
];

pub(super) const BOUNDS: &str = include_str!("../../lean/Bounds.lean");

pub(super) const SEARCH_HELPERS: &str = "namespace FormalRefute
open Plausible

scoped instance (priority := high) {n : String} {p : Prop} [h : Decidable p] :
    Decidable (NamedBinder n p) := h

scoped instance (priority := high) {α : Type u} {l : List α} {p : α → Prop} [DecidablePred p]
    {n : String} : Decidable (∀ x, NamedBinder n (x ∈ l → p x)) :=
  inferInstanceAs (Decidable (∀ x, x ∈ l → p x))

def boundedRun {α : Type u} [Repr α] {β : α → Prop} [∀ x, Testable (β x)] (var : String)
    (cfg : Configuration) (min : Bool) : (l : List α) → Gen (TestResult (∀ x, x ∈ l → β x))
  | [] => pure (.success (PSum.inr (fun _ h => nomatch h)))
  | x :: xs => do
    match ← Testable.runProp (β x) cfg min with
    | .failure h msgs n =>
      pure (.failure (fun all => h (all x List.mem_cons_self)) (s!\"{var} := {repr x}\" :: msgs) n)
    | _ =>
      match ← boundedRun var cfg min xs with
      | .failure h msgs n =>
        pure (.failure (fun all => h (fun y hy => all y (List.mem_cons_of_mem _ hy))) msgs n)
      | _ => pure (.success (PSum.inl ()))

scoped instance (priority := high) {α : Type u} [Repr α] {l : List α} {β : α → Prop}
    [∀ x, Testable (β x)] {n n' : String} :
    Testable (NamedBinder n (∀ x, NamedBinder n' (x ∈ l → β x))) where
  run cfg min := boundedRun n cfg min l

theorem suffix_iff {α : Type u} {s a : List α} {p : List α → Prop} :
    (∃ z, s = a ++ z ∧ p z) ↔ a ++ s.drop a.length = s ∧ p (s.drop a.length) := by
  constructor
  · rintro ⟨z, rfl, h⟩
    simpa using h
  · rintro ⟨h, hp⟩
    exact ⟨_, h.symm, hp⟩

scoped instance (priority := high) {α : Type u} [DecidableEq α] {s a : List α}
    {p : List α → Prop} [DecidablePred p] : Decidable (∃ z, s = a ++ z ∧ p z) :=
  decidable_of_iff _ suffix_iff.symm

theorem around_iff {α : Type u} {s a : List α} {p : List α → List α → Prop} :
    (∃ x z, s = x ++ a ++ z ∧ p x z) ↔
      ∃ n ∈ List.range (s.length + 1), s.take n ++ a ++ s.drop (n + a.length) = s ∧
        p (s.take n) (s.drop (n + a.length)) := by
  constructor
  · rintro ⟨x, z, rfl, h⟩
    refine ⟨x.length, by simp; omega, ?_⟩
    have cut : (x ++ a ++ z).drop (x.length + a.length) = z := by
      rw [← List.length_append, List.drop_left]
    rw [cut]
    simpa [List.append_assoc] using h
  · rintro ⟨n, _, h, hp⟩
    exact ⟨_, _, h.symm, hp⟩

scoped instance (priority := high) {α : Type u} [DecidableEq α] {s a : List α}
    {p : List α → List α → Prop} [∀ x z, Decidable (p x z)] :
    Decidable (∃ x z, s = x ++ a ++ z ∧ p x z) :=
  decidable_of_iff _ around_iff.symm

theorem start_iff {α : Type u} {b : List α} {a : α} : (∀ t, b ≠ a :: t) ↔ b.head? ≠ some a := by
  cases b with
  | nil => simp
  | cons x xs =>
    constructor
    · intro h e
      exact h xs (by simp_all)
    · intro h t e
      simp_all

scoped instance (priority := high) {α : Type u} [DecidableEq α] {b : List α} {a : α} :
    Decidable (∀ t, b ≠ a :: t) := decidable_of_iff _ start_iff.symm

section
open FormalBounds
variable {α : Type} {p : α → Prop} {a : α} {n : String}

scoped instance [LE α] [Below p a] : Below (fun i => NamedBinder n (p i)) a :=
  ⟨fun i h => Below.holds (p := p) i h⟩
scoped instance [LT α] [Above p a] : Above (fun i => NamedBinder n (p i)) a :=
  ⟨fun i h => Above.holds (p := p) i h⟩
end

class Keys (α : Type) where
  keys : List α
  other : Option α

scoped instance : Keys Nat := ⟨List.range 4, some 4⟩
scoped instance : Keys Bool := ⟨[false, true], none⟩
scoped instance {n : Nat} : Keys (Fin n) := ⟨(List.finRange n).take 4, (List.finRange n)[4]?⟩

scoped instance : Keys Int := ⟨[-1, 0, 1, 2], some 3⟩

scoped instance : Keys String := ⟨[\"\", \"a\", \"b\"], some \"c\"⟩

scoped instance (priority := low) {α β : Type} [Keys α] [DecidableEq α] [Arbitrary β] :
    Arbitrary (α → β) where
  arbitrary := do
    let rest ← (Arbitrary.arbitrary : Gen β)
    let rows ← (Keys.keys (α := α)).mapM fun key => return (key, ← (Arbitrary.arbitrary : Gen β))
    return fun a => ((rows.find? (·.1 = a)).map (·.2)).getD rest

scoped instance (priority := low) {α β : Type} [Keys α] [Repr α] [Repr β] : Repr (α → β) where
  reprPrec f _ :=
    let other := (Keys.other (α := α)).map fun a => (repr a, repr (f a))
    let shared := other.map (toString ·.2)
    let rows := (Keys.keys (α := α)).filterMap fun a =>
      let said := repr (f a)
      if shared == some (toString said) then none else some f!\"| {repr a} => {said} \"
    let rest := (other.map fun (a, said) => f!\"| {a} => {said} | …\").getD .nil
    f!\"(fun {Std.Format.join rows}{rest})\"

def withSamples {α : Type} [Arbitrary α] (samples : List α) : Gen α :=
  Gen.frequency Arbitrary.arbitrary
    [(1, Arbitrary.arbitrary), (1, Gen.oneOfWithDefault Arbitrary.arbitrary (samples.map pure))]

end FormalRefute";

const UNREFUTED_MARK: &str = "Unable to find a counter-example";

const COUNTEREXAMPLE_MARK: &str = "Found a counter-example!";

const GAVE_UP_MARK: &str =
    "Gave up after failing to generate values that fulfill the preconditions";

/// A property the search found a counterexample to.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Refutation {
    /// The property, as `<namespace>.<name>`.
    pub id: String,
    /// The value of each variable, as Plausible prints it.
    pub counterexample: Vec<String>,
    /// What does not hold for those values.
    pub issue: String,
}

/// What Lean said on the line of one search.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
#[serde(tag = "answer")]
pub enum Answer {
    /// Lean said nothing, because the search never ran.
    Silent,
    /// The search ran and found no counterexample. An older formal saved an error of Lean as
    /// `Unrefuted`, so the name in the cache is another one.
    #[serde(rename = "Searched")]
    Unrefuted,
    /// The search found a counterexample.
    Refuted(Refutation),
    /// A hypothesis failed on each input the search drew.
    Vacuous,
    /// Lean could not run the search.
    Untested {
        /// What Lean said.
        said: String,
    },
}

/// The file that searches properties for a counterexample, and the line of each search.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Search {
    /// The file, ready for Lean.
    pub lean_code: String,
    /// Each property, and the line that searches it.
    pub lines: Vec<(String, u32)>,
}

pub(super) fn search_of(id: &str, unfolded: &str) -> String {
    format!(
        "open FormalRefute in example : _root_.{id} := by unfold {unfolded}; \
         plausible (config := {{ randomSeed := some {SEED} }})"
    )
}

/// Whether a type that the spec defines may hold a function. It reads the text alone, so it takes
/// each definition that may be a type, and Lean then looks at the type itself.
fn names_a_function_type(source: &str) -> bool {
    static TYPE: OnceLock<Regex> = OnceLock::new();
    static NEXT: OnceLock<Regex> = OnceLock::new();
    static FUNCTION: OnceLock<Regex> = OnceLock::new();
    let code = without_strings(&without_comments(source));
    let starts = pattern(&TYPE, || {
        r"\b(?:structure|inductive|class|abbrev)\s|\bdef\s+[^\s({\[:]+\s*(?:[({\[][^)}\]]*[)}\]]\s*)*(?::\s*Type\b[^:=]*)?:=".to_string()
    });
    let next = pattern(&NEXT, || {
        r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial)\s+)*(?:def|theorem|instance|structure|inductive|class|abbrev|namespace|end|open|section|variable)\b".to_string()
    });
    let function = pattern(&FUNCTION, || {
        format!(r"→|->|∀|(?m)(?:^|\bwhere\b|::)[ \t]*{IDENTIFIER}[ \t]*[({{\[]")
    });
    starts.find_iter(&code).any(|start| {
        let rest = &code[start.end()..];
        function.is_match(next.find(rest).map_or(rest, |end| &rest[..end.start()]))
    })
}

/// What Lean said on each line of `search`, one answer per line, in order.
#[must_use]
pub fn read_search(search: &Search, said: &[(u32, String)]) -> Vec<Answer> {
    search
        .lines
        .iter()
        .map(|(id, line)| {
            let on_line: Vec<&str> = said
                .iter()
                .filter(|(at, _)| at == line)
                .map(|(_, data)| data.as_str())
                .collect();
            if let Some(found) = on_line.iter().find_map(|data| refutation(id, data)) {
                Answer::Refuted(found)
            } else if on_line.iter().any(|data| data.starts_with(GAVE_UP_MARK)) {
                Answer::Vacuous
            } else if on_line.iter().any(|data| data.starts_with(UNREFUTED_MARK)) {
                Answer::Unrefuted
            } else {
                on_line
                    .first()
                    .map_or(Answer::Silent, |data| Answer::Untested {
                        said: (*data).to_string(),
                    })
            }
        })
        .collect()
}

const LONGEST_VALUE: usize = 10_000;

/// What Plausible says when it has no text for the statement that fails.
const UNPRINTED: [&str; 2] = ["⋯ does not hold", "¬⋯ does not hold"];

fn shortened(value: &str) -> String {
    match value.char_indices().nth(LONGEST_VALUE) {
        Some((end, _)) => format!(
            "{} … ({} more characters)",
            &value[..end],
            value[end..].chars().count()
        ),
        None => value.to_string(),
    }
}

fn refutation(id: &str, data: &str) -> Option<Refutation> {
    let (_, found) = data.split_once(COUNTEREXAMPLE_MARK)?;
    let mut entries: Vec<String> = Vec::new();
    for line in found.split('\n').filter(|line| !line.is_empty()) {
        if line.starts_with('(') || line.starts_with('-') {
            break;
        }
        match entries.last_mut() {
            Some(entry) if line.starts_with(' ') => {
                entry.push('\n');
                entry.push_str(line);
            }
            _ => entries.push(line.to_string()),
        }
    }
    let issue = entries
        .iter()
        .find_map(|entry| entry.strip_prefix("issue: "))?;
    Some(Refutation {
        id: id.to_string(),
        counterexample: entries
            .iter()
            .filter(|entry| !entry.starts_with("issue: ") && !entry.starts_with("guard:"))
            .map(|entry| shortened(entry))
            .collect(),
        issue: if UNPRINTED.contains(&issue) {
            String::new()
        } else {
            shortened(issue)
        },
    })
}

impl LeanSpec {
    /// The cache key of the search for a counterexample to the property `id`.
    #[must_use]
    pub fn search_key(&self, id: &str) -> String {
        self.line_key(&self.search_line(id))
    }

    /// The cache key of the search for a counterexample to a goal a failed proof leaves.
    #[must_use]
    pub fn goal_key(&self, goal: &str) -> String {
        self.line_key(&self.goal_line(goal))
    }

    /// The file that checks `proof` against the property `id` and prints each coercion and
    /// numeral with its type, so that a goal the proof leaves reads back as the same goal.
    #[must_use]
    pub fn typed_goals(&self, id: &str, proof: &str) -> String {
        let composed = self.compose(id, proof);
        let mut lines: Vec<&str> = composed.lean_code.split('\n').collect();
        let at = usize::try_from(composed.offset)
            .unwrap_or(usize::MAX)
            .min(lines.len());
        lines.splice(at..at, TYPED_GOALS);
        lines.join("\n")
    }

    fn goal_line(&self, goal: &str) -> String {
        format!(
            "set_option autoImplicit false in open FormalRefute in open {} in example : {goal} := by \
             plausible (config := {{ randomSeed := some {SEED} }})",
            self.namespace
        )
    }

    fn search_line(&self, id: &str) -> String {
        match self.invariant_of(id) {
            Some(invariant) => search_of(
                id,
                &format!("_root_.{id} _root_.{}.{invariant}", self.namespace),
            ),
            None => search_of(id, &format!("_root_.{id}")),
        }
    }

    pub(super) fn plausible_prelude(
        &self,
        extra: &[&str],
        aid: Option<&str>,
        scope: &str,
    ) -> Vec<String> {
        let spec = self.source.trim_start_matches('\u{feff}');
        let spec_imports = imports(spec);
        let mut lines = import_lines(
            std::iter::once(SEARCH_IMPORT)
                .chain(extra.iter().copied())
                .chain(spec_imports.iter().map(|import| import.module.as_str())),
        );
        lines.extend(blanked(spec, &spec_imports).split('\n').map(str::to_string));
        lines.extend(
            [BOUNDS, SEARCH_HELPERS]
                .iter()
                .flat_map(|text| text.lines())
                .map(str::to_string),
        );
        let namespace = &self.namespace;
        lines.extend(aid.map(str::to_string));
        lines.extend(self.derived(scope));
        lines.extend(self.sampled.iter().map(|sampled| {
            let unsampled = if scope.is_empty() {
                String::new()
            } else {
                format!("#formal_unsampled {namespace}.{sampled} ")
            };
            format!(
                "{unsampled}open {namespace} in instance (priority := high) : Plausible.Arbitrary {sampled} := \
                 ⟨FormalRefute.withSamples {namespace}.{sampled}.samples⟩"
            )
        }));
        lines
    }

    /// The same spec, whose search gets no generator and no decision beyond those of a machine.
    /// A search that runs out of time runs again on it, so that a slow one costs no other its answer.
    #[must_use]
    pub fn bare(&self) -> Self {
        Self {
            bare: true,
            ..self.clone()
        }
    }

    /// Whether this is what [`LeanSpec::bare`] gives.
    #[must_use]
    pub fn is_bare(&self) -> bool {
        self.bare
    }

    pub(super) fn search_prelude(&self, extra: &[&str]) -> Vec<String> {
        let folded = self.folded();
        let tables = folded.as_ref().map(|_| TRACE_IMPORT);
        let imports: Vec<&str> = std::iter::once(AID_IMPORT)
            .chain(tables)
            .chain(extra.iter().copied())
            .collect();
        let mut lines = self.plausible_prelude(
            &imports,
            (!self.bare).then_some(SEARCHABLE),
            "#formal_missing ",
        );
        if let Some(folded) = folded {
            lines.extend(self.deriving(
                self.machine.as_ref(),
                &["DecidableEq", "Hashable"],
                "#formal_try ",
            ));
            lines.push(folded);
        }
        lines
    }

    pub(super) fn folded(&self) -> Option<String> {
        let namespace = &self.namespace;
        self.machine
            .as_ref()
            .filter(|machine| machine.runs() && machine.computable && names_a_function_type(&self.source))
            .map(|_| {
                format!(
                    "#formal_fold _root_.{namespace}.run _root_.{namespace}.init _root_.{namespace}.step"
                )
            })
    }

    /// The file that searches each property in `ids` for a counterexample.
    ///
    /// The values of a type the spec lists samples of are drawn half from
    /// those samples. Each search is one line, and Lean answers it on that line.
    #[must_use]
    pub fn search(&self, ids: &[&str]) -> Search {
        self.searching(
            ids.iter()
                .map(|id| ((*id).to_string(), self.search_line(id))),
        )
    }

    /// The file that searches each goal for a counterexample, one goal per line. Each goal is
    /// a proposition, which also names its line.
    #[must_use]
    pub fn goal_search(&self, goals: &[&str]) -> Search {
        self.searching(
            goals
                .iter()
                .map(|goal| ((*goal).to_string(), self.goal_line(goal))),
        )
    }

    fn searching(&self, commands: impl Iterator<Item = (String, String)>) -> Search {
        let mut lines = self.search_prelude(&[]);
        let mut searched = Vec::new();
        for (id, line) in commands {
            lines.extend([COUNTED.to_string(), line]);
            searched.push((id, u32::try_from(lines.len()).unwrap_or(u32::MAX)));
        }
        Search {
            lean_code: format!("{}\n", lines.join("\n")),
            lines: searched,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        super::testing::{
            COUNTER,
            DEMO,
            demo,
            parse,
            with,
        },
        *,
    };

    #[test]
    fn a_type_with_samples_inside_the_namespace_is_sampled() {
        let spec = with("def Char.samples : List Char := ['a']\ndef Nat.samples : List Nat := [0]")
            .expect("it parses");
        assert_eq!(spec.sampled, ["Char", "Nat"]);
        assert_eq!(
            parse(&format!("def Char.samples : List Char := ['a']\n{DEMO}"))
                .expect("it parses")
                .sampled,
            Vec::<String>::new()
        );
    }

    #[test]
    fn the_search_draws_from_the_samples_and_gives_each_property_its_own_line() {
        let spec = with("def Char.samples : List Char := ['a']").expect("it parses");
        let search = spec.search(&["Demo.double_even", "Demo.double_mono"]);
        let lines: Vec<&str> = search.lean_code.split('\n').collect();
        assert_eq!(lines[0], "import Plausible");
        assert!(search.lean_code.contains(
            "open Demo in instance (priority := high) : Plausible.Arbitrary Char := ⟨FormalRefute.withSamples Demo.Char.samples⟩"
        ));
        for (id, line) in &search.lines {
            let at = usize::try_from(*line).expect("it fits") - 1;
            assert_eq!(
                lines[at],
                format!(
                    "open FormalRefute in example : _root_.{id} := by unfold _root_.{id}; plausible (config := {{ randomSeed := some 0 }})"
                )
            );
        }
    }

    const SEARCHED: &str = "namespace Demo\n\ndef double (n : Nat) : Nat := n + n\n\ndef double_odd : Prop := ∀ n, double n % 2 = 1\n\ndef double_mono : Prop := ∀ a b, a ≤ b → double a ≤ double b\n\ndef Char.samples : List Char := ['\\u2028']\n\ndef space_free : Prop := ∀ s : List Char, ∀ c ∈ s, c.toNat < 128\n\nend Demo\n";

    #[test]
    fn a_very_long_value_or_issue_says_how_much_it_leaves_out() {
        let long = "é".repeat(LONGEST_VALUE + 7);
        let said = format!(
            "\n===================\n{COUNTEREXAMPLE_MARK}\nn := {long}\nissue: {long} does not hold\n(1 shrinks)\n-------------------"
        );
        let found = refutation("P.a", &said).expect("a counterexample");
        assert!(found.counterexample[0].ends_with("é … (12 more characters)"));
        assert!(found.issue.ends_with("é … (21 more characters)"));
        let unprinted = said.replace(&format!("issue: {long} does"), "issue: ⋯ does");
        let found = refutation("P.a", &unprinted).expect("a counterexample");
        assert_eq!(found.issue, "");
    }

    #[test]
    fn what_lean_said_on_a_search_line_is_read_as_a_refutation_or_as_nothing_found() {
        let spec = parse(SEARCHED).expect("it parses");
        let search = spec.search(&["Demo.double_odd", "Demo.double_mono", "Demo.space_free"]);
        let line = |at: usize| search.lines[at].1;
        let said = [
            (
                line(0),
                "\n===================\nFound a counter-example!\nn := 0\nissue: 0 = 1 does not hold\n(0 shrinks)\n-------------------".to_string(),
            ),
            (line(1), "Unable to find a counter-example".to_string()),
            (line(1), "declaration uses `sorry`".to_string()),
            (
                line(2),
                "\n===================\nFound a counter-example!\ns := ['\u{2028}']\nc := '\u{2028}'\nissue: 8232 < 128 does not hold\n(5 shrinks)\n-------------------".to_string(),
            ),
        ];
        let refutation = |id: &str, counterexample: &[&str], issue: &str| {
            Answer::Refuted(Refutation {
                id: id.to_string(),
                counterexample: counterexample.iter().map(ToString::to_string).collect(),
                issue: issue.to_string(),
            })
        };
        assert_eq!(
            read_search(&search, &said),
            [
                refutation("Demo.double_odd", &["n := 0"], "0 = 1 does not hold"),
                Answer::Unrefuted,
                refutation(
                    "Demo.space_free",
                    &["s := ['\u{2028}']", "c := '\u{2028}'"],
                    "8232 < 128 does not hold"
                ),
            ]
        );
        assert_eq!(
            read_search(&search, &said[1..3]),
            [Answer::Silent, Answer::Unrefuted, Answer::Silent]
        );
    }

    #[test]
    fn a_search_line_where_lean_reports_an_error_is_not_read_as_nothing_found() {
        let spec = parse(SEARCHED).expect("it parses");
        let search = spec.search(&["Demo.double_mono"]);
        let said = [(
            search.lines[0].1,
            "Failed to create a `testable` instance for `p`.\nWhat to do:".to_string(),
        )];
        assert_eq!(
            read_search(&search, &said),
            [Answer::Untested {
                said: said[0].1.clone()
            }]
        );
    }

    #[test]
    fn a_search_that_never_met_the_hypotheses_is_read_as_vacuous() {
        let spec = parse(SEARCHED).expect("it parses");
        let search = spec.search(&["Demo.double_mono", "Demo.double_odd"]);
        let line = |at: usize| search.lines[at].1;
        let said = [
            (
                line(0),
                "Gave up after failing to generate values that fulfill the preconditions 100 times."
                    .to_string(),
            ),
            (line(0), "declaration uses `sorry`".to_string()),
            (line(1), "Unable to find a counter-example".to_string()),
        ];
        assert_eq!(
            read_search(&search, &said),
            [Answer::Vacuous, Answer::Unrefuted]
        );
    }

    #[test]
    fn a_value_lean_wraps_over_several_lines_stays_one_value() {
        let spec = demo();
        let search = spec.search(&["Demo.double_even"]);
        let line = search.lines[0].1;
        let found = "\n===================\nFound a counter-example!\ns := [0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0]\nissue: 45 < 45 does not hold\n(211 shrinks)\n-------------------";
        let read = read_search(&search, &[(line, found.to_string())]);
        let [Answer::Refuted(refutation)] = read.as_slice() else {
            panic!("one refutation, got {read:?}");
        };
        assert_eq!(
            refutation.counterexample,
            [
                "s := [0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0]"
            ]
        );
        assert_eq!(refutation.issue, "45 < 45 does not hold");
    }

    #[test]
    fn the_search_derives_the_machine_types_and_unfolds_each_invariant() {
        let spec = parse(COUNTER).expect("it parses");
        let search = spec.search(&["Counter.count_below_three.always"]);
        for line in [
            "deriving instance Plausible.Arbitrary for Counter.Action",
            "deriving instance Plausible.Shrinkable for Counter.State",
            "deriving instance Repr for Counter.Action",
            "open FormalRefute in example : _root_.Counter.count_below_three.always := by unfold _root_.Counter.count_below_three.always _root_.Counter.count_below_three; plausible (config := { randomSeed := some 0 })",
        ] {
            assert!(search.lean_code.contains(line), "{line}");
        }
    }

    #[test]
    fn only_a_machine_whose_types_may_hold_a_function_gets_the_tables() {
        let folds = |text: &str| {
            let search = parse(text)
                .expect("it parses")
                .search(&["Counter.count_below_three.always"]);
            let imported = search.lean_code.contains("import FormalTrace");
            assert_eq!(imported, search.lean_code.contains("#formal_fold"));
            imported
        };
        let with = |declared: &str| COUNTER.replace("def init", &format!("{declared}\n\ndef init"));
        assert!(!folds(COUNTER));
        assert!(!folds(&with(
            "def holds : Prop := ∀ n : Nat, n = 0 → n < 1"
        )));
        assert!(!folds(&with(
            "def next (n : Nat) : Nat → Nat := fun m => m + n"
        )));
        assert!(!folds(&with(
            "inductive Move where\n  | put (n : Nat)\n  | drop"
        )));
        for held in [
            "structure Table where\n  at_ : Nat → Nat",
            "structure Table where\n  at_ : Nat -> Nat",
            "abbrev Table := Nat → Nat",
            "def Table := Nat → Nat",
            "def Table : Type := Nat → Nat",
            "def Table (α : Type) := Nat → α",
            "def Table (α : Type) : Type := Nat → α",
            "structure Table where\n  at_ (n : Nat) : Nat",
            "structure Table where at_ (n : Nat) : Nat",
            "structure Table where\n  at_ : ∀ _ : Nat, Nat",
        ] {
            assert!(folds(&with(held)), "{held}");
        }
    }

    #[test]
    fn a_bare_search_leaves_out_only_what_formal_adds_to_it() {
        let spec = parse("namespace Demo\n\ndef p : Prop := ∀ n : Nat, n = n\n\nend Demo\n")
            .expect("it parses");
        let aided = spec.search(&["Demo.p"]).lean_code;
        let bare = spec.bare().search(&["Demo.p"]).lean_code;
        assert_eq!(aided.replace(&format!("{SEARCHABLE}\n"), ""), bare);
        assert_ne!(aided, bare);
    }
}
