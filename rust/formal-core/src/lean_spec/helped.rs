//! The liveness properties of each thread, for any number of threads.

use super::{
    LeanSpec,
    syntax::{
        arguments,
        identifier_pattern,
        own,
        parenthesized,
    },
};
use crate::pystr;

const HELP_MODULE: &str = "FormalHelp";

const HELP_MARK: &str = "formal-helped";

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
pub struct Helped {
    /// The condition on the helper `u`, over the state `s` and the waiting thread `t`.
    pub helper: String,
    /// The numbers of the measure, the first one counting most.
    pub measure: Vec<String>,
}

/// What the file of [`LeanSpec::helping`] printed for `id`.
#[must_use]
pub fn read_helped(id: &str, printed: &[&str]) -> Vec<Helped> {
    let mark = format!("{HELP_MARK} {id} ");
    printed
        .iter()
        .flat_map(|text| text.lines())
        .filter_map(|line| {
            let mut parts = line.strip_prefix(&mark)?.trim_end().split('\u{1f}');
            let helper = parts.next()?.to_string();
            let measure: Vec<String> = parts.map(str::to_string).collect();
            (!measure.is_empty()).then_some(Helped { helper, measure })
        })
        .collect()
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
             FormalHelp.search (formal_words {namespace}.{}) {THREADS} 0 [{start}] {namespace}.step\n    \
             (formal_samples {action}) (fun {helper} formal_a => decide ({group} formal_a))\n    \
             {} {} {HELPED_STATES}))",
            machine.state,
            at(waits),
            at(goal),
        ));
        Some(format!("{}\n", lines.join("\n")))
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
    use super::*;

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
    fn the_search_reads_a_guess_from_each_line() {
        let printed = [
            "noise\nformal-helped T.p s.m u = s.a\u{1f}s.m t - s.a\u{1f}sum s.c u | s.m u = s.a\n",
            "formal-helped T.q u = t\u{1f}s.b\nformal-helped T.p u = t",
        ];
        assert_eq!(
            read_helped("T.p", &printed),
            [Helped {
                helper: "s.m u = s.a".to_string(),
                measure: vec![
                    "s.m t - s.a".to_string(),
                    "sum s.c u | s.m u = s.a".to_string()
                ],
            }]
        );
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
