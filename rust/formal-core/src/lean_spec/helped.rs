//! The liveness properties of each thread, for any number of threads.

use super::{
    LeanSpec,
    learn::LEARNED,
    syntax::{
        arguments,
        identifier_pattern,
        own,
        parenthesized,
    },
};
use crate::{
    lean_text::names_code,
    pystr,
};

const HELP_MODULE: &str = "FormalHelp";

const HELP_MARK: &str = "formal-helped";

const HELPED: &str = include_str!("../../lean/Helped.lean");

/// Closes one case of a step: it follows the step, splits its guards and leaves the rest to `grind`.
const OBLIGATION: &str = "first
    | (simp only [step] at * <;> split at hq <;> rename_i formal_guard <;> (first | simp only [if_pos formal_guard] at * | simp only [if_neg formal_guard] at *) <;> grind (branches := 40) (instances := 4000))
    | (simp only [step] at *; split at hq <;> grind (branches := 20))
    | (simp only [step] at *; split <;> grind (branches := 20))
    | (simp only [step] at *; grind (branches := 20))
    | grind (branches := 20)";

const THREADS: u32 = 3;

const HELPED_STATES: u32 = 1_000;

/// A property `∀ n t, t < n → Temporal.leadsTo start step fair p q`, where `fair` says that each
/// thread `u < n` acts when it can act from some point on.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Served {
    /// The property's name in the spec.
    pub name: String,
    /// The variable for the number of threads.
    pub size: String,
    /// The variable for the thread that waits.
    pub thread: String,
    /// The state each run starts from, a term over `size`.
    pub start: String,
    /// The variable for the thread that acts in `group`.
    pub helper: String,
    /// The actions of `helper`, a predicate on actions.
    pub group: String,
    /// Where the thread waits, a predicate on states over `thread`.
    pub waits: String,
    /// What must follow, a predicate on states over `thread`.
    pub goal: String,
}

/// A guess that the search in `FormalHelp` made: who brings a waiting thread closer to its goal, and
/// the numbers that say how far away the goal is. Only a proof that Lean accepts makes it count.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Guess {
    /// The conditions on the helper `u`, over the state `s` and the waiting thread `t`.
    pub helper: Vec<String>,
    /// The numbers of the measure, the first one counting most.
    pub measure: Vec<String>,
    /// Facts about each state that say that such a helper exists.
    pub held: Vec<String>,
}

/// What the search found, and what a proof must know about the state and the actions.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Helped {
    /// The guesses, the shortest measures first.
    pub found: Vec<Guess>,
    /// The numbers of the state that stay equal to the number of threads.
    pub fixed: Vec<String>,
    /// The fields that hold a value for each thread.
    pub functions: Vec<String>,
    /// Those of `functions` whose values are the constructors of an enumeration.
    pub labels: Vec<String>,
    /// The actions that take one number, one of which may start the machine.
    pub starters: Vec<String>,
}

/// What the file of [`LeanSpec::helping`] printed for `id`.
#[must_use]
pub fn read_helped(id: &str, printed: &[&str]) -> Option<Helped> {
    let mark = format!("{HELP_MARK} {id} ");
    let helped: Helped = printed
        .iter()
        .flat_map(|text| text.lines())
        .find_map(|line| serde_json::from_str(line.strip_prefix(&mark)?).ok())?;
    let runs = helped
        .found
        .iter()
        .flat_map(|guess| [&guess.helper, &guess.measure, &guess.held])
        .chain([
            &helped.fixed,
            &helped.functions,
            &helped.labels,
            &helped.starters,
        ])
        .flatten()
        .any(|text| names_code(text));
    (!runs).then_some(helped)
}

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

impl LeanSpec {
    pub(super) fn served_of(&self, id: &str) -> Option<&Served> {
        let name = self.named(id)?;
        self.machine
            .as_ref()?
            .served
            .iter()
            .find(|served| served.name == name)
    }

    /// The file that searches a small instance for a helper and a measure that prove `id`.
    #[must_use]
    pub fn helping(&self, id: &str) -> Option<String> {
        let served = self.served_of(id)?;
        let machine = self.machine.as_ref()?;
        let namespace = &self.namespace;
        let (mut lines, action) = self.instance(Some(THREADS), HELP_MODULE)?;
        lines.extend(self.deriving(Some(machine), &["DecidableEq"], "#formal_maybe "));
        let Served {
            size,
            thread,
            start,
            helper,
            group,
            waits,
            goal,
            ..
        } = served;
        let at = |predicate: &str| {
            format!("(fun formal_s => let {thread} : Nat := 0; decide ({predicate} formal_s))")
        };
        lines.push(format!(
            "open {namespace} in\n\
             #eval IO.println (FormalHelp.report \"{HELP_MARK}\" \"{id}\"\n  \
             (let {size} : Nat := {THREADS}\n  \
             FormalHelp.search (formal_words {namespace}.{} {action}) {THREADS} 0 [{start}] {namespace}.step\n    \
             (formal_samples {action}) (fun {helper} formal_a => decide ({group} formal_a))\n    \
             {} {} {HELPED_STATES}))",
            machine.state,
            at(waits),
            at(goal),
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    /// A proof of `id` from `guess`: `learned` and the facts of the guess hold by induction, and then
    /// each step keeps the measure or lowers it, and the helper's step lowers it.
    #[must_use]
    pub fn helped_proof(
        &self,
        id: &str,
        helped: &Helped,
        guess: &Guess,
        learned: &[String],
    ) -> Option<String> {
        let clauses: Vec<String> = learned
            .iter()
            .chain(guess.held.iter().filter(|fact| !learned.contains(fact)))
            .cloned()
            .collect();
        let served = self.served_proof(id, helped, guess, &clauses)?;
        let (extended, mut definitions) = self.with_learned(&clauses)?;
        let every = extended.invariants();
        let (own, added) = every.split_at(every.len() - clauses.len());
        let names: Vec<&str> = added.iter().chain(own).copied().collect();
        let namespace = &self.namespace;
        for name in added {
            definitions.push_str(&format!(
                "\ndef _root_.{namespace}.{name}.always : Prop := ∀ actions, _root_.{namespace}.{name} (_root_.{namespace}.run actions)"
            ));
        }
        let proof = extended.inductive_proof(&names, added.len()).lean_code;
        Some(format!(
            "{}\n{served}",
            proof.replacen("\n\n", &format!("\n\n{definitions}\n\n"), 1)
        ))
    }

    fn served_proof(
        &self,
        id: &str,
        helped: &Helped,
        guess: &Guess,
        clauses: &[String],
    ) -> Option<String> {
        let Served {
            size,
            thread,
            start,
            helper: u,
            group,
            waits,
            goal,
            ..
        } = self.served_of(id)?;
        let machine = self.machine.as_ref()?;
        let (state, action) = (&machine.state, machine.action.as_ref()?);
        let namespace = &self.namespace;
        let (began, moved) = (head(start), head(group));
        let own = |part: &String| part.strip_prefix("at ").map(str::to_string);
        let parts: Vec<String> = guess
            .measure
            .iter()
            .map(|part| {
                own(part).map_or_else(
                    || format!("({part})"),
                    |own| format!("(Temporal.atHelper (formal_helper t s) (fun u => {own}))"),
                )
            })
            .collect();
        let at_helper: Vec<String> = guess.measure.iter().filter_map(own).collect();
        let kind = vec!["Nat"; parts.len()].join(" × ");
        let rank = nested(&parts);
        let (less, founded) = smaller(parts.len());
        let facts: Vec<String> = helped
            .fixed
            .iter()
            .map(|field| format!("{field} = {size}"))
            .chain(clauses.iter().map(|clause| format!("({clause})")))
            .collect();
        let names: Vec<String> = (0..facts.len()).map(|at| format!("h{at}")).collect();
        let taken = format!("obtain ⟨{}⟩ := h", names.join(", "));
        let ranges: Vec<&str> = clauses
            .iter()
            .zip(&names[helped.fixed.len()..])
            .filter(|(clause, _)| guess.held.contains(clause))
            .map(|(_, name)| name.as_str())
            .collect();
        let known = if ranges.is_empty() {
            taken.clone()
        } else {
            format!("{taken}\n  clear {}", ranges.join(" "))
        };
        let proved: Vec<String> = (0..helped.fixed.len())
            .map(|at| format!("formal_fixed_{at} hn _ hs"))
            .chain((0..clauses.len()).map(|at| format!("{LEARNED}_{at}.always.holds actions")))
            .collect();
        let fixed: Vec<String> = helped
            .fixed
            .iter()
            .enumerate()
            .map(|(at, field)| {
                format!(
                    "theorem formal_fixed_{at} {{{size} : Nat}} (h0 : 0 < {size}) : ∀ s, Temporal.Reachable {start} step s → {field} = {size} :=\n  \
                     Temporal.always_of_inductive (by first | rfl | simp [{began}])\n    \
                     (fun s a h => by cases a <;> simp only [step] <;> (try split) <;> grind [{began}])"
                )
            })
            .collect();
        let starts: Vec<String> = helped
            .starters
            .iter()
            .map(|name| format!(" | exact ⟨[{name} {size}], by simp [step, init, {began}]⟩"))
            .collect();
        let some: Vec<String> = helped
            .starters
            .iter()
            .map(|name| format!(" | exact ⟨{name} 0⟩"))
            .collect();
        let kept: Vec<String> = helped
            .functions
            .iter()
            .enumerate()
            .map(|(at, field)| {
                format!(
                    "  have g{at} : ∀ a, {group} a → (step s a).{field} {u} = s.{field} {u} := fun a h => by rw [all a h]"
                )
            })
            .collect();
        let at_kept: Vec<String> = (0..kept.len()).map(|at| format!("g{at}")).collect();
        let split = |thread: &str| {
            helped
                .labels
                .iter()
                .enumerate()
                .map(|(at, field)| format!("cases c{at} : s.{field} {thread} <;> "))
                .collect::<String>()
        };
        let witnesses: Vec<String> = guess
            .held
            .iter()
            .filter_map(|fact| {
                let at = clauses.iter().position(|clause| clause == fact)?;
                let low = fact.split_once(", ")?.1.split_once(" ≤ ")?.0;
                Some(format!(
                    "\n    | (obtain ⟨w, hw⟩ := h{} ({low}) (by grind) (by grind)\n       \
                     exact ⟨w, by {}grind, by grind⟩)",
                    at + helped.fixed.len(),
                    split("w")
                ))
            })
            .collect();
        let state_name = state;
        let unfolded = "simp only [formal_rank, formal_helper, Temporal.lex_lt, Temporal.bit_lt, Temporal.bit_eq, Prod.mk.injEq] at *";
        let counted = |found: &str, rest: &str| {
            if at_helper.is_empty() {
                return format!("{unfolded}\n  cases a <;> {rest}{OBLIGATION}");
            }
            let equal = |name: &str, state: &str, one: &str| -> String {
                at_helper
                    .iter()
                    .enumerate()
                    .map(|(at, own)| {
                        format!(
                            "have {name}{at} := Temporal.atHelper_eq (f := fun u => (fun s : {state_type} => {own}) {state}) {one}\n    ",
                            state_type = state_name
                        )
                    })
                    .collect()
            };
            let rewritten = |name: &str| {
                (0..at_helper.len())
                    .map(|at| format!("{name}{at}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            format!(
                "{found}have one : ∀ v, formal_helper {thread} s v → v = w := by\n    \
                 intro v hv\n    simp only [formal_helper] at hv hw\n    grind (branches := 20)\n  \
                 by_cases hw' : formal_helper {thread} (step s a) w\n  \
                 · have one' : ∀ v, formal_helper {thread} (step s a) v → v = w := by\n      \
                 intro v hv\n      simp only [formal_helper] at hv hw hw'\n      cases a <;> {rest}{OBLIGATION}\n    \
                 {}{}simp only [formal_rank, {}, {}]\n    \
                 simp only [formal_helper, Temporal.lex_lt, Temporal.bit_lt, Temporal.bit_eq, Prod.mk.injEq] at *\n    \
                 clear one one' {} {}\n    \
                 cases a <;> {rest}{OBLIGATION}\n  \
                 · clear one\n    simp only [formal_rank]\n    \
                 generalize Temporal.atHelper (formal_helper {thread} (step s a)) = after\n    \
                 generalize Temporal.atHelper (formal_helper {thread} s) = before\n    \
                 simp only [formal_helper, Temporal.lex_lt, Temporal.bit_lt, Temporal.bit_eq, Prod.mk.injEq] at *\n    \
                 cases a <;> {rest}{OBLIGATION}",
                equal("e", "s", "hw one"),
                equal("f", "(step s a)", "hw' one'"),
                rewritten("e"),
                rewritten("f"),
                rewritten("e").replace(',', ""),
                rewritten("f").replace(',', ""),
            )
        };
        let given = format!(
            "{{{size} {thread} : Nat}} (h0 : {thread} < {size}) (s : {state}) (a : {action})"
        );
        let holds = format!("(h : formal_facts {size} s) (hp : {waits} s)");
        let lower = format!("{less} (formal_rank {thread} (step s a)) (formal_rank {thread} s)");
        helped.starters.first()?;
        Some(format!(
            "{HELPED}
namespace {namespace}
set_option linter.all false

def formal_facts ({size} : Nat) (s : {state}) : Prop :=
  {facts}
def formal_helper (t : Nat) (s : {state}) (u : Nat) : Prop := {helper}
open Temporal Classical in
noncomputable def formal_rank (t : Nat) (s : {state}) : {kind} := {rank}

{fixed}
theorem formal_from {{{size} : Nat}} : Temporal.always {start} step (fun s => ∃ actions : List {action}, s = actions.foldl step init) :=
  Temporal.always_of_inductive (by first | exact ⟨[], rfl⟩{starts})
    (fun s a ⟨actions, h⟩ => ⟨actions ++ [a], by simp [h]⟩)
theorem formal_all {{{size} : Nat}} (hn : 0 < {size}) : Temporal.always {start} step (formal_facts {size}) := by
  intro s hs
  obtain ⟨actions, rfl⟩ := formal_from s hs
  exact ⟨{proved}⟩
theorem formal_some {{{size} {thread} : Nat}} (h0 : {thread} < {size}) (s : {state}) {holds} :
    ∃ {u}, {u} < {size} ∧ formal_helper {thread} s {u} := by
  {taken}
  simp only [formal_helper] at *
  first{witnesses}
    | grind (branches := 20)
theorem formal_kept {given} {holds} (hq : ¬ {goal} (step s a)) :
    {waits} (step s a) ∧ ({lower} ∨ formal_rank {thread} (step s a) = formal_rank {thread} s) := by
  {some_first}{known}
  {kept_body}
theorem formal_same {given} ({u} : Nat) {holds}
    (hu : formal_helper {thread} s {u}) (hq : ¬ {goal} (step s a)) :
    {lower} ∨ formal_helper {thread} (step s a) {u} := by
  {known}
  {same_body}
theorem formal_ready {{{size} {thread} : Nat}} (s : {state}) ({u} : Nat) {holds} (hu : formal_helper {thread} s {u}) :
    Temporal.enabled step {group} s := by
  apply Classical.byContradiction
  intro no
  have all : ∀ a, {group} a → step s a = s := fun a h => Classical.byContradiction fun e => no ⟨a, h, e⟩
{kept}
  clear all no
  {known}
  simp only [{moved}, forall_eq_or_imp, forall_eq, step, formal_helper] at {at_kept} hu
  first
    | grind (branches := 20)
    | ({splits}grind (branches := 20))
theorem formal_helps {given} ({u} : Nat) {holds}
    (hu : formal_helper {thread} s {u}) (ha : {group} a) (hne : step s a ≠ s) (hq : ¬ {goal} (step s a)) :
    {lower} := by
  {known}
  {helps_body}
theorem _root_.{id}.holds : _root_.{id} := by
  intro {size} {thread} ht
  exact Temporal.leadsTo_of_helper (inv := formal_facts {size}) {founded} (fun {u} => {group}) (· < {size})
    (fun run hr => hr)
    (by obtain ⟨run, h⟩ := @Temporal.strong_possible {state} {action} (by first{some}) {start} step (fun {u} => {group})
        exact ⟨run, fun {u} _ => Temporal.weak_of_strong (h {u})⟩)
    (formal_all (Nat.zero_lt_of_lt ht)) (formal_rank {thread}) (formal_helper {thread})
    (fun s h hp _ => formal_some ht s h hp)
    (fun s a h hp _ hq => formal_kept ht s a h hp hq)
    (fun s a {u} h hp _ hu hq => formal_same ht s a {u} h hp hu hq)
    (fun s {u} h hp _ hu => formal_ready s {u} h hp hu)
    (fun s a {u} h hp _ hu ha hne hq => formal_helps ht s a {u} h hp hu ha hne hq)
end {namespace}
",
            some_first = if at_helper.is_empty() {
                String::new()
            } else {
                format!("obtain ⟨w, _, hw⟩ := formal_some h0 s h hp\n  ")
            },
            kept_body = counted("", ""),
            same_body = if at_helper.is_empty() {
                counted("", "")
            } else {
                format!(
                    "by_cases still : formal_helper {thread} (step s a) {u}\n  · exact .inr still\n  \
                     · left\n    simp only [formal_rank]\n    \
                     generalize Temporal.atHelper (formal_helper {thread} (step s a)) = after\n    \
                     generalize Temporal.atHelper (formal_helper {thread} s) = before\n    \
                     simp only [formal_helper, Temporal.lex_lt, Temporal.bit_lt, Temporal.bit_eq, Prod.mk.injEq] at *\n    \
                     cases a <;> {OBLIGATION}"
                )
            },
            helps_body = counted(
                &format!("obtain ⟨w, hw⟩ : ∃ w, w = {u} := ⟨_, rfl⟩\n  subst hw\n  have hw := hu\n  "),
                &format!("simp only [{moved}] at ha <;> "),
            ),
            facts = facts.join(" ∧\n  "),
            helper = guess.helper.join(" ∧ "),
            fixed = fixed.join("\n"),
            starts = starts.concat(),
            some = some.concat(),
            proved = proved.join(", "),
            witnesses = witnesses.concat(),
            kept = kept.join("\n"),
            at_kept = at_kept.join(" "),
            splits = split(u),
        ))
    }
}

fn quantified(text: &str) -> Option<(Vec<&str>, &str)> {
    let (binders, rest) = pystr::strip(text).strip_prefix('∀')?.split_once(',')?;
    let names = binders
        .split_once(':')
        .map_or(binders, |(names, kind)| {
            if pystr::strip(kind) == "Nat" {
                names
            } else {
                ""
            }
        })
        .split_whitespace()
        .collect::<Vec<_>>();
    let plain = !names.is_empty() && names.iter().all(|name| identifier_pattern().is_match(name));
    plain.then_some((names, rest))
}

fn below<'a>(text: &'a str, low: &str, high: &str) -> Option<&'a str> {
    let (guard, rest) = text.split_once('→')?;
    (guard.split_whitespace().collect::<Vec<_>>() == [low, "<", high]).then_some(rest)
}

pub(super) fn served(name: &str, body: &str, namespace: &str) -> Option<Served> {
    let (binders, rest) = quantified(body)?;
    let [size, thread] = binders.as_slice() else {
        return None;
    };
    let words = arguments(below(rest, thread, size)?)?;
    let ["Temporal.leadsTo", start, step, assumed, waits, goal] = words.as_slice() else {
        return None;
    };
    let (run, fair) = parenthesized(assumed)?
        .strip_prefix("fun ")?
        .split_once("=>")?;
    let (binders, rest) = quantified(fair)?;
    let [helper] = binders.as_slice() else {
        return None;
    };
    let words = arguments(below(rest, helper, size)?)?;
    let ["Temporal.weak", again, stepped, group, last] = words.as_slice() else {
        return None;
    };
    let same = again == start && *last == pystr::strip(run);
    if !same || !own(step, "step", namespace) || !own(stepped, "step", namespace) {
        return None;
    }
    Some(Served {
        name: name.to_string(),
        size: (*size).to_string(),
        thread: (*thread).to_string(),
        start: (*start).to_string(),
        helper: (*helper).to_string(),
        group: (*group).to_string(),
        waits: (*waits).to_string(),
        goal: (*goal).to_string(),
    })
}

#[cfg(test)]
mod tests {
    use super::{
        super::testing::parse,
        *,
    };
    use crate::lean_text::screened;

    const TICKET: &str = include_str!("../../../../bench/protocols/Ticket.lean");

    const BODY: &str = "\n  ∀ n t, t < n →\n    Temporal.leadsTo (begun n) step\n      \
        (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)\n      \
        (fun s => s.pc t = .waiting) (fun s => s.pc t = .critical)\n";

    #[test]
    fn a_property_of_each_thread_gives_its_parts() {
        assert_eq!(
            served("non_starvation", BODY, "Ticket"),
            Some(Served {
                name: "non_starvation".to_string(),
                size: "n".to_string(),
                thread: "t".to_string(),
                start: "(begun n)".to_string(),
                helper: "u".to_string(),
                group: "(moves u)".to_string(),
                waits: "(fun s => s.pc t = .waiting)".to_string(),
                goal: "(fun s => s.pc t = .critical)".to_string(),
            })
        );
        assert_eq!(
            served("p", &BODY.replace("∀ n t,", "∀ n t : Nat,"), "Ticket").map(|found| found.size),
            Some("n".to_string())
        );
    }

    #[test]
    fn the_search_reads_what_lean_printed_and_no_code() {
        let line = r#"formal-helped T.p {"fixed":["s.n"],"found":[{"held":[],"helper":["u = t"],"measure":["s.a"]}],"functions":["pc"],"labels":["pc"],"starters":["T.Action.go"]}"#;
        let found = read_helped("T.p", &["noise", line]).expect("a guess");
        assert_eq!(found.found[0].measure, ["s.a"]);
        assert_eq!(found.fixed, ["s.n"]);
        assert_eq!(read_helped("T.q", &[line]), None);
        let running = line.replace("s.a", "(by run_tac f)");
        assert_eq!(read_helped("T.p", &[&running]), None);
    }

    #[test]
    fn the_proof_passes_the_screen_of_any_proof() {
        let spec = parse(TICKET).expect("it parses");
        let text = |parts: &[&str]| parts.iter().map(ToString::to_string).collect::<Vec<_>>();
        let guess = Guess {
            helper: text(&["s.m u = s.service", "s.pc u ≠ Ticket.Location.idle"]),
            measure: text(&[
                "s.m t - s.service",
                "bit (¬ ∃ u, s.pc u = Ticket.Location.critical)",
            ]),
            held: text(&[
                "∀ k : Nat, s.service ≤ k → k < s.nextTicket → ∃ u, s.pc u ≠ Ticket.Location.idle ∧ s.m u = k",
            ]),
        };
        let helped = Helped {
            found: vec![guess.clone()],
            fixed: text(&["s.n"]),
            functions: text(&["pc", "m"]),
            labels: text(&["pc"]),
            starters: text(&["Ticket.Action.start"]),
        };
        let learned = text(&["¬(s.nextTicket < s.service)"]);
        let proof = spec
            .helped_proof("Ticket.non_starvation", &helped, &guess, &learned)
            .expect("a proof");
        assert_eq!(screened(&proof), None);
    }

    #[test]
    fn another_shape_gives_nothing() {
        for (from, to) in [
            ("∀ n t, t < n →", "∀ n t,"),
            ("∀ n t, t < n →", "∀ n t, t ≤ n →"),
            ("∀ n t,", "∀ n t : Int,"),
            ("weak (begun n) step", "weak (begun 3) step"),
            ("weak (begun n) step", "strong (begun n) step"),
            ("∀ u, u < n →", "∀ u, u < t →"),
            ("(moves u) run)", "(moves u) other)"),
            (
                "Temporal.leadsTo (begun n) step",
                "Temporal.leadsTo (begun n) other",
            ),
        ] {
            let body = BODY.replacen(from, to, 1);
            assert_ne!(body, BODY, "{from}");
            assert_eq!(served("p", &body, "Ticket"), None, "{to}");
        }
    }
}
