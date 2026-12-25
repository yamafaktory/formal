//! The liveness properties of each thread, for any number of threads.

mod falling;
mod proof;
mod refute;

use std::sync::OnceLock;

use regex::{
    Captures,
    Regex,
};
use serde_json::Value;

use super::{
    LeanSpec,
    syntax::{
        IDENTIFIER,
        arguments,
        identifier_pattern,
        own,
        parenthesized,
        pattern,
    },
};
use crate::{
    lean_text::names_code,
    pystr,
};

const HELP_MODULE: &str = "FormalHelp";

const HELP_MARK: &str = "formal-helped";

/// How many threads the small instance has.
pub const THREADS: u32 = 3;

/// How many states the search for a measure looks at.
const HELPED_STATES: u32 = 1_000;

/// The variable for the number of threads in each term of a [`Served`].
const SIZE: &str = "formal_n";

/// The variable for the thread that waits.
const THREAD: &str = "formal_t";

/// The variable for the thread that acts.
const HELPER: &str = "formal_u";

/// A property `∀ n t, t < n → Temporal.leadsTo start step fair p q`, where `fair` says that each
/// thread `u < n` acts when it can act from some point on. Its terms name the three variables
/// [`SIZE`], [`THREAD`] and [`HELPER`], so that no name of the spec meets one of the proof.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Served {
    /// The property's name in the spec.
    pub name: String,
    /// The state each run starts from.
    pub start: String,
    /// The actions of the thread that acts, a predicate on actions.
    pub group: String,
    /// Where the thread waits, a predicate on states.
    pub waits: String,
    /// What must follow, a predicate on states.
    pub goal: String,
}

/// A guess that the search in `FormalHelp` made: who brings a waiting thread closer to its goal, and
/// the numbers that say how far away the goal is. Only a proof that Lean accepts makes it count.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Guess {
    /// The conditions on the helper `u`, over the state `s` and the waiting thread `t`.
    pub helper: Vec<String>,
    /// The number of the state that names the helper, when one does.
    pub node: Option<String>,
    /// The numbers of the measure, the first one counting most.
    pub measure: Vec<Part>,
    /// Facts about each state that say that such a helper exists.
    pub held: Vec<Held>,
}

/// A number of a measure.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Part {
    /// The number, over the state `s` and the waiting thread `t`, or the helper `u` when it is
    /// `own`.
    pub text: String,
    /// Whether the number belongs to the helper.
    pub own: bool,
}

/// A fact about each state.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Held {
    /// The fact, over the state `s`.
    pub fact: String,
    /// The first number that belongs to a thread, when the fact names a thread for each number
    /// from there.
    pub low: Option<String>,
}

/// A fair run of the small instance on which a thread waits for good. Only a proof that Lean accepts
/// makes it count.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Stuck {
    /// The thread that waits.
    pub thread: u32,
    /// The actions to a state where it waits, each as Lean prints it.
    pub lead: Vec<String>,
    /// The actions from there to the loop.
    pub before: Vec<String>,
    /// The actions that the run repeats.
    #[serde(rename = "loop")]
    pub around: Vec<String>,
    /// For each thread, a place of the loop where it acts, or where it cannot act (`true`).
    pub turns: Vec<(u32, bool)>,
}

/// A state of the small instance where the measure that the spec states does not prove that a thread
/// is served.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Breaks {
    /// The condition on the measure that fails.
    pub condition: String,
    /// The thread that waits.
    pub thread: u32,
    /// The state, as Lean prints it.
    pub state: String,
    /// The action that breaks the condition, when a step does.
    pub action: Option<String>,
    /// The state after the action.
    pub next: Option<String>,
    /// The numbers of the measure at the state.
    pub before: Vec<u64>,
    /// The numbers of the measure after the action.
    pub after: Vec<u64>,
}

/// `actions` as one list of Lean.
#[must_use]
pub fn listed<'a>(actions: impl IntoIterator<Item = &'a String>) -> String {
    let actions: Vec<&str> = actions.into_iter().map(String::as_str).collect();
    format!("[{}]", actions.join(", "))
}

/// What the search found, and what a proof must know about the state and the actions.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Helped {
    /// The guesses, the shortest measures first.
    pub found: Vec<Guess>,
    /// Facts that hold in each state of the small instance, for a proof by induction.
    pub facts: Vec<String>,
    /// A run on which a thread waits for good, when there is one. Then `found` holds the measure that
    /// the spec states or nothing.
    pub stuck: Option<Stuck>,
    /// Where the measure that the spec states fails, when it does. Then `found` is empty.
    pub breaks: Option<Breaks>,
    /// The phases a waiting thread passes through before its goal, over the state `s` and the
    /// thread `t`, when it leaves the ones that the property names.
    pub waits: Option<String>,
    /// The numbers of the state that stay equal to the number of threads.
    pub fixed: Vec<String>,
    /// The fields that hold a value for each thread.
    pub functions: Vec<String>,
    /// Those of `functions` whose values are the constructors of an enumeration.
    pub labels: Vec<String>,
    /// Each action with the types of its arguments.
    pub actions: Vec<(String, Vec<String>)>,
    /// The fields that hold one number, over the state `s`.
    pub numbers: Vec<String>,
    /// For each of `labels`, the conditions `s.f t = c` for its constructors.
    pub phases: Vec<Vec<String>>,
    /// What a proof must know about the measure that the spec states, when it states one.
    pub terms: Option<Terms>,
    /// Whether the search saw each state of the small instance that the tried arguments lead to.
    pub whole: bool,
}

impl Helped {
    /// Each action that takes a number, once with `number` as each of them. One may start the machine.
    fn starts(&self, number: &str) -> Vec<String> {
        let with = |(name, types): &(String, Vec<String>)| -> Vec<String> {
            let given = |at: usize| {
                let one = |other: usize| if other == at { number } else { "default" };
                let given: Vec<&str> = (0..types.len()).map(one).collect();
                format!("({name} {})", given.join(" "))
            };
            numbers(types).into_iter().map(given).collect()
        };
        self.actions.iter().flat_map(with).collect()
    }
}

/// The places of the numbers among the arguments of an action, one of which may name the thread.
fn numbers(types: &[String]) -> Vec<usize> {
    (0..types.len()).filter(|at| types[*at] == "Nat").collect()
}

/// The text of a measure that a spec states.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Terms {
    /// Each sum over the threads, as its function and its last thread, over the state `s` and the
    /// waiting thread `t`.
    pub sums: Vec<(String, String)>,
    /// The definitions of the spec that the measure uses.
    pub uses: Vec<String>,
}

fn holds_code(read: &Value) -> bool {
    match read {
        Value::String(text) => names_code(text),
        Value::Array(parts) => parts.iter().any(holds_code),
        Value::Object(fields) => fields.values().any(holds_code),
        _ => false,
    }
}

/// What the file of [`LeanSpec::helping`] printed for `id`.
#[must_use]
pub fn read_helped(id: &str, printed: &[&str]) -> Option<Helped> {
    let mark = format!("{HELP_MARK} {id} ");
    let read: Value = printed
        .iter()
        .flat_map(|text| text.lines())
        .find_map(|line| serde_json::from_str(line.strip_prefix(&mark)?).ok())?;
    if holds_code(&read) {
        return None;
    }
    serde_json::from_value(read).ok()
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

    fn part_of(&self, served: &Served, part: &str) -> Option<String> {
        let name = format!("{}.{}.{part}", self.namespace, served.name);
        self.definitions.contains(&name).then_some(name)
    }

    /// Whether the spec states a measure for `id`.
    #[must_use]
    pub fn states_measure(&self, id: &str) -> bool {
        self.served_of(id)
            .is_some_and(|served| self.measure_of(served).is_some())
    }

    /// The definition that states the measure of `served`.
    fn measure_of(&self, served: &Served) -> Option<String> {
        self.part_of(served, "measure")
    }

    /// The measure that the spec states for `served` as `<name>.measure`, with its `<name>.helper`.
    fn stated(&self, served: &Served) -> String {
        let namespace = &self.namespace;
        let Some(measure) = self.measure_of(served) else {
            return String::new();
        };
        let helper = self.part_of(served, "helper").map_or_else(
            || "none".to_string(),
            |name| format!("(some (\"{name} t s u\", fun t s u => decide ({name} t s u)))"),
        );
        format!(
            "\n    (some ⟨\"{measure} t s\", formal_terms {measure} {namespace}, fun t s => FormalHelp.Measured.numbers ({measure} t s), {helper}⟩)"
        )
    }

    /// The file that searches a small instance for a helper and a measure that prove `id`.
    #[must_use]
    pub fn helping(&self, id: &str) -> Option<String> {
        let served = self.served_of(id)?;
        self.searched(id, served, &self.stated(served))
    }

    /// The same file without the measure that the spec states.
    #[must_use]
    pub fn helping_unstated(&self, id: &str) -> Option<String> {
        self.searched(id, self.served_of(id)?, "")
    }

    fn searched(&self, id: &str, served: &Served, stated: &str) -> Option<String> {
        let machine = self.machine.as_ref().filter(|machine| machine.init)?;
        let namespace = &self.namespace;
        let (mut lines, action) = self.instance(Some(THREADS), HELP_MODULE)?;
        lines.extend(self.deriving(Some(machine), &["DecidableEq"], "#formal_maybe "));
        let Served {
            start,
            group,
            waits,
            goal,
            ..
        } = served;
        let at = |predicate: &str| {
            format!("(fun ({THREAD} : Nat) formal_s => decide ({predicate} formal_s))")
        };
        lines.push(format!(
            "attribute [local instance] FormalFinite.lists\n\
             open {namespace} in\n\
             #eval IO.println (FormalHelp.report \"{HELP_MARK}\" \"{id}\"\n  \
             (FormalHelp.search (formal_words {namespace}.{} {action}) {THREADS} (fun ({SIZE} : Nat) => {start}) {namespace}.step\n    \
             (formal_samples {action}) (fun ({HELPER} : Nat) formal_a => decide ({group} formal_a))\n    \
             {} {} {HELPED_STATES}{}))",
            machine.state,
            at(waits),
            at(goal),
            stated,
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    /// A proof of `id` from `guess`: `invariants` of the spec, `learned` and the facts of the guess
    /// hold by induction, and then each step keeps the measure or lowers it, and the helper's step
    /// lowers it.
    #[must_use]
    pub fn helped_proof(
        &self,
        id: &str,
        helped: &Helped,
        guess: &Guess,
        invariants: &[&str],
        learned: &[String],
    ) -> Option<String> {
        let held = guess.held.iter().map(|held| &held.fact);
        let clauses: Vec<String> = learned
            .iter()
            .chain(held.filter(|fact| !learned.contains(fact)))
            .cloned()
            .collect();
        let served = self.served_proof(id, helped, guess, invariants, &clauses)?;
        let (extended, mut definitions) = if clauses.is_empty() {
            (self.clone(), String::new())
        } else {
            self.with_learned(&clauses)?
        };
        let every = extended.invariants();
        let added = &every[every.len() - clauses.len()..];
        let names: Vec<&str> = added.iter().chain(invariants).copied().collect();
        let namespace = &self.namespace;
        let machine = self.machine.as_ref()?;
        if !machine.runs() && !clauses.is_empty() {
            if self.definitions.contains(&format!("{namespace}.run")) {
                return None;
            }
            definitions.extend(["\n", &machine.run(namespace)]);
        }
        for name in added {
            definitions.extend([
                "\ndef _root_.",
                &format!("{namespace}.{name}.always : Prop := ∀ actions, "),
                &format!("_root_.{namespace}.{name} (_root_.{namespace}.run actions)"),
            ]);
        }
        let proof = extended
            .inductive_proof(&names, names.len())
            .defining(&definitions);
        Some(format!("{}\n{served}", proof.lean_code))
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

/// `term` with other names for its variables. A name before `:=` is a field of a structure and
/// stays.
fn renamed(term: &str, names: &[(&str, &str)]) -> String {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || format!(r"\.?{IDENTIFIER}"))
        .replace_all(term, |found: &Captures<'_>| {
            let word = found.get_match();
            let field = term[word.end()..].trim_start().starts_with(":=");
            names
                .iter()
                .find(|(from, _)| *from == word.as_str() && !field)
                .map_or_else(|| word.as_str().to_string(), |(_, to)| (*to).to_string())
        })
        .into_owned()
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
    let variables = [(*size, SIZE), (*thread, THREAD)];
    let read = |term: &str| renamed(term, &variables);
    Some(Served {
        name: name.to_string(),
        start: read(start),
        group: renamed(group, &[(*helper, HELPER), variables[0], variables[1]]),
        waits: read(waits),
        goal: read(goal),
    })
}

#[cfg(test)]
mod tests {
    use super::{
        super::testing::parse,
        *,
    };
    use crate::lean_text::screened;

    const TICKET: &str = include_str!("../../../../../bench/protocols/Ticket.lean");

    const BODY: &str = "\n  ∀ n t, t < n →\n    Temporal.leadsTo (begun n) step\n      \
        (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)\n      \
        (fun s => s.pc t = .waiting) (fun s => s.pc t = .critical)\n";

    #[test]
    fn a_property_of_each_thread_gives_its_parts() {
        assert_eq!(
            served("non_starvation", BODY, "Ticket"),
            Some(Served {
                name: "non_starvation".to_string(),
                start: "(begun formal_n)".to_string(),
                group: "(moves formal_u)".to_string(),
                waits: "(fun s => s.pc formal_t = .waiting)".to_string(),
                goal: "(fun s => s.pc formal_t = .critical)".to_string(),
            })
        );
        let typed = BODY.replace("∀ n t,", "∀ n t : Nat,");
        assert_eq!(served("p", &typed, "Ticket"), served("p", BODY, "Ticket"));
    }

    #[test]
    fn the_names_that_the_spec_gives_its_variables_do_not_matter() {
        let other = BODY
            .replace("∀ n t, t < n", "∀ m a, a < m")
            .replace("begun n", "begun m")
            .replace("∀ u, u < n", "∀ h, h < m")
            .replace("moves u", "moves h")
            .replace("s.pc t", "s.pc a");
        assert_eq!(served("p", &other, "Ticket"), served("p", BODY, "Ticket"));
        assert_eq!(
            renamed("(fun s => s.n < n ∧ n.succ = t)", &[("n", "x"), ("t", "y")]),
            "(fun s => s.n < x ∧ x.succ = y)"
        );
        assert_eq!(
            renamed("{ n := n, m := t }", &[("n", "x")]),
            "{ n := x, m := t }"
        );
    }

    #[test]
    fn the_search_reads_what_lean_printed_and_no_code() {
        let line = r#"formal-helped T.p {"stuck":null,"waits":null,"facts":[],"fixed":["s.n"],"found":[{"held":[],"helper":["u = t"],"node":null,"measure":[{"text":"s.a","own":false}]}],"functions":["pc"],"labels":["pc"],"actions":[],"whole":true,"numbers":["s.n"],"phases":[["s.pc t = T.go"]],"terms":null}"#;
        let found = read_helped("T.p", &["noise", line]).expect("a guess");
        assert_eq!(found.found[0].measure[0].text, "s.a");
        assert_eq!(found.fixed, ["s.n"]);
        assert_eq!(read_helped("T.q", &[line]), None);
        let stuck =
            r#"{"thread":0,"lead":["CODE"],"before":[],"loop":["T.Action.go"],"turns":[[0,true]]}"#;
        let waiting = line.replace("\"stuck\":null", &format!("\"stuck\":{stuck}"));
        let found = read_helped("T.p", &[&waiting.replace("CODE", "T.Action.go")]);
        assert_eq!(
            found
                .and_then(|found| found.stuck)
                .map(|stuck| stuck.around),
            Some(vec!["T.Action.go".to_string()])
        );
        let fact = |text: &str| line.replace("\"facts\":[]", &format!("\"facts\":[\"{text}\"]"));
        let found = read_helped("T.p", &[&fact("s.n = 0")]).expect("a guess");
        assert_eq!(found.facts, ["s.n = 0"]);
        assert_eq!(read_helped("T.p", &[&fact("(by\\nrun_tac f)")]), None);
        let hidden = waiting.replace("CODE", "(by\\nrun_tac f)");
        assert_eq!(read_helped("T.p", &[&hidden]), None);
        for code in ["(by run_tac f)", "(by\\nrun_tac f)"] {
            let running = line.replace("s.a", code);
            assert_ne!(running, line);
            assert_eq!(read_helped("T.p", &[&running]), None, "{code}");
        }
    }

    #[test]
    fn a_step_that_breaks_a_measure_and_its_sums_are_read_without_code() {
        let line = r#"formal-helped T.p {"stuck":null,"waits":null,"facts":[],"fixed":[],"found":[],"functions":[],"labels":[],"actions":[],"whole":true,"numbers":[],"phases":[],"breaks":{"condition":"the measure stays","thread":1,"state":"STATE","action":null,"next":null,"before":[2,1],"after":[]},"terms":{"sums":[["SUM","s.n"]],"uses":["T.left"]}}"#;
        let written = |state: &str, sum: &str| line.replace("STATE", state).replace("SUM", sum);
        let found = read_helped("T.p", &[&written("{ n := 3 }", "fun u => T.left u")]);
        let found = found.expect("an answer");
        let breaks = found.breaks.expect("a step");
        assert_eq!((breaks.thread, breaks.before), (1, vec![2, 1]));
        assert_eq!(found.terms.expect("the sums").uses, ["T.left"]);
        let code = "(by run_tac f)";
        assert_eq!(read_helped("T.p", &[&written(code, "s.n")]), None);
        assert_eq!(read_helped("T.p", &[&written("{ n := 3 }", code)]), None);
    }

    #[test]
    fn a_proof_from_a_stated_measure_covers_each_action() {
        let spec = parse(include_str!(
            "../../../../../tests/fixtures/machines/WorkLog.lean"
        ))
        .expect("it parses");
        let text = |parts: &[&str]| parts.iter().map(ToString::to_string).collect::<Vec<_>>();
        let action = |name: &str, types: &[&str]| (format!("WorkLog.Action.{name}"), text(types));
        let part = Part {
            text: "(WorkLog.finishes.measure t s)".to_string(),
            own: false,
        };
        let guess = Guess {
            helper: Vec::new(),
            node: None,
            measure: vec![part],
            held: Vec::new(),
        };
        let helped = Helped {
            found: vec![guess.clone()],
            facts: Vec::new(),
            stuck: None,
            breaks: None,
            waits: None,
            fixed: text(&["s.n"]),
            functions: text(&["pc"]),
            labels: text(&["pc"]),
            whole: true,
            actions: vec![
                action("start", &["Nat", "Nat"]),
                action("rush", &["Nat", "Nat"]),
                action("trim", &["Nat"]),
                action("clear", &[]),
            ],
            numbers: text(&["s.n"]),
            phases: vec![text(&["s.pc t = WorkLog.Phase.ready"])],
            terms: Some(Terms {
                sums: vec![(
                    "fun u => WorkLog.left (s.pc u)".to_string(),
                    "s.n".to_string(),
                )],
                uses: text(&["WorkLog.left", "WorkLog.State.pc", "WorkLog.State.log"]),
            }),
        };
        let written =
            |helped: &Helped| spec.helped_proof("WorkLog.finishes", helped, &guess, &[], &[]);
        let proof = written(&helped).expect("a proof");
        assert_eq!(screened(&proof), None);
        assert_eq!(proof.matches("theorem formal_falls_").count(), 4);
        for text in [
            "⟨[(WorkLog.Action.start formal_n default)]",
            "⟨[(WorkLog.Action.start default formal_n)]",
            "(step s (WorkLog.Action.rush b0 b1))",
            "∀ (b0 : Nat), step s (WorkLog.Action.rush b0 u) = s",
            "∀ (b1 : Nat), step s (WorkLog.Action.rush u b1) = s",
            "have p0_0 ",
            "(q1_1 u hu default g)",
            "have p0_1 ",
            "have z0 ",
            "(step s (WorkLog.Action.clear))",
            "congrArg State.log hs",
            "List.length_pos_iff",
        ] {
            assert!(proof.contains(text), "{text}\n{proof}");
        }
        let flat = Helped {
            phases: Vec::new(),
            ..helped
        };
        assert_eq!(written(&flat), None);
    }

    #[test]
    fn the_proof_passes_the_screen_of_any_proof() {
        let spec = parse(TICKET).expect("it parses");
        let text = |parts: &[&str]| parts.iter().map(ToString::to_string).collect::<Vec<_>>();
        let part = |text: &str| Part {
            text: text.to_string(),
            own: false,
        };
        let guess = Guess {
            helper: text(&["s.m u = s.service", "s.pc u ≠ Ticket.Location.idle"]),
            node: None,
            measure: vec![
                part("s.m t - s.service"),
                part("Temporal.bit (¬ ∃ u, s.pc u = Ticket.Location.critical)"),
            ],
            held: vec![Held {
                fact: "∀ k : Nat, s.service ≤ k → k < s.nextTicket → ∃ u, s.pc u ≠ Ticket.Location.idle ∧ s.m u = k".to_string(),
                low: Some("s.service".to_string()),
            }],
        };
        let helped = Helped {
            found: vec![guess.clone()],
            facts: Vec::new(),
            stuck: None,
            breaks: None,
            waits: None,
            fixed: text(&["s.n"]),
            functions: text(&["pc", "m"]),
            labels: text(&["pc"]),
            whole: true,
            actions: vec![("Ticket.Action.start".to_string(), text(&["Nat"]))],
            numbers: Vec::new(),
            phases: Vec::new(),
            terms: None,
        };
        let written = |guess: &Guess, invariants: &[&str], learned: &[&str]| {
            spec.helped_proof(
                "Ticket.non_starvation",
                &helped,
                guess,
                invariants,
                &text(learned),
            )
            .expect("a proof")
        };
        let proof = written(
            &guess,
            &["mutual_exclusion"],
            &["¬(s.nextTicket < s.service)"],
        );
        assert!(proof.contains("(Ticket.mutual_exclusion s)"), "{proof}");
        assert!(!proof.contains("Temporal.atHelper ("), "{proof}");
        let own = Guess {
            measure: vec![Part {
                text: "Temporal.bit (s.pc u = Ticket.Location.waiting)".to_string(),
                own: true,
            }],
            ..guess.clone()
        };
        let own = written(&own, &[], &[]);
        assert_eq!(screened(&own), None);
        assert!(
            own.contains(
                "(Temporal.atHelper (formal_helper t s) (fun u => Temporal.bit (s.pc u = Ticket.Location.waiting)))"
            ),
            "{own}"
        );
        let bare = Guess {
            held: Vec::new(),
            ..guess
        };
        assert!(!written(&bare, &[], &[]).contains("mutual_exclusion.always.holds"));
        assert_eq!(screened(&proof), None);
        assert!(!proof.contains("leadsTo_of_wider (wider"), "{proof}");
        let phases = "s.pc t = Ticket.Location.waiting ∨ s.pc t = Ticket.Location.critical";
        let passing = Helped {
            waits: Some(phases.to_string()),
            ..helped
        };
        let wider = spec
            .helped_proof("Ticket.non_starvation", &passing, &bare, &[], &[])
            .expect("a proof");
        let given = format!("(fun s => {})", phases.replace("s.pc t", "s.pc formal_t"));
        assert!(
            wider.contains(&format!("leadsTo_of_wider (wider := {given})")),
            "{wider}"
        );
        assert!(wider.contains(&format!("(hp : {given} s)")), "{wider}");
        assert_eq!(screened(&wider), None);
    }

    #[test]
    fn a_spec_that_only_says_that_each_thread_is_served_is_searched() {
        let stated = "def mutual_exclusion (s : State) : Prop :=";
        assert!(TICKET.contains(stated));
        let (before, after) = TICKET.split_once(stated).expect("the invariant");
        let (_, after) = after.split_once("def moves").expect("the groups");
        let spec = parse(&format!("{before}def moves{after}")).expect("it parses");
        assert_eq!(spec.invariants(), Vec::<&str>::new());
        assert!(spec.helping("Ticket.non_starvation").is_some());
        let guess = Guess {
            helper: vec!["u = t".to_string()],
            node: None,
            measure: vec![Part {
                text: "s.m t".to_string(),
                own: false,
            }],
            held: vec![Held {
                fact: "s.service ≤ s.nextTicket".to_string(),
                low: None,
            }],
        };
        let helped = Helped {
            found: Vec::new(),
            facts: Vec::new(),
            stuck: None,
            breaks: None,
            waits: None,
            fixed: Vec::new(),
            functions: Vec::new(),
            labels: Vec::new(),
            whole: true,
            actions: vec![("Ticket.Action.start".to_string(), vec!["Nat".to_string()])],
            numbers: Vec::new(),
            phases: Vec::new(),
            terms: None,
        };
        let proof = spec
            .helped_proof("Ticket.non_starvation", &helped, &guess, &[], &[])
            .expect("a proof");
        assert_eq!(proof.matches("def _root_.Ticket.run :=").count(), 1);
    }

    #[test]
    fn a_predicate_of_the_spec_as_helper_holds_below_the_number_of_threads() {
        let spec = parse(TICKET).expect("it parses");
        let text = |parts: &[&str]| parts.iter().map(ToString::to_string).collect::<Vec<_>>();
        let written = |helper: &str, fixed: &[&str]| {
            let guess = Guess {
                helper: text(&[helper]),
                node: None,
                measure: vec![Part {
                    text: "if u ≤ t then t - u else t + s.n - u".to_string(),
                    own: true,
                }],
                held: vec![Held {
                    fact: "∃ u, s.m u = 0".to_string(),
                    low: Some("0".to_string()),
                }],
            };
            let helped = Helped {
                found: vec![guess.clone()],
                facts: Vec::new(),
                stuck: None,
                breaks: None,
                waits: None,
                fixed: text(fixed),
                functions: text(&["pc", "m"]),
                labels: text(&["pc"]),
                whole: true,
                actions: vec![("Ticket.Action.start".to_string(), text(&["Nat"]))],
                numbers: Vec::new(),
                phases: Vec::new(),
                terms: None,
            };
            let learned = text(&["∃ u, s.m u = 0"]);
            spec.helped_proof("Ticket.non_starvation", &helped, &guess, &[], &learned)
                .expect("a proof")
        };
        let named = written("Ticket.holds s u", &["s.n"]);
        assert!(named.contains("(u : Nat) : Prop := u < s.n ∧ Ticket.holds s u\n"));
        let unsized_ = written("Ticket.holds s u", &[]);
        assert!(unsized_.contains("(u : Nat) : Prop := Ticket.holds s u\n"));
        let field = written("s.m u = 0", &["s.n"]);
        assert!(field.contains("(u : Nat) : Prop := s.m u = 0\n"));
        assert!(named.contains("obtain ⟨k0, k1⟩ := h'\n       clear k1\n"));
        assert!(named.contains("\n    obtain ⟨h0, h1⟩ := h\n    clear h1\n"));
        assert!(named.contains("if u ≤ t then t - u else t + s.n - u) formal_t (step s a))"));
    }

    #[test]
    fn a_machine_without_a_start_gets_no_search() {
        let spec = TICKET.replace(
            "def init : State := begun 0",
            "def settles : Prop := Temporal.stable (fun _ => True) step (fun s => s.n = s.n)",
        );
        assert_ne!(spec, TICKET);
        let spec = parse(&spec).expect("it parses");
        assert!(spec.served_of("Ticket.non_starvation").is_some());
        assert_eq!(spec.helping("Ticket.non_starvation"), None);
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
