//! What `formal check` prints about each property and each machine.

use std::path::Path;

use formal_service::{
    checker::{
        Outcome,
        Status,
        same_failure,
    },
    session::{
        Comparison,
        MeasureStop,
        NoAnswer,
        Origin,
        Session,
        Stop,
        TraceCheck,
    },
};

use super::{
    functions::{
        advise,
        compared,
    },
    proofs::Proof,
    traces::traced_lines,
};

const LONGEST_TRACE: usize = 200;

/// The fields of `next` that differ from those of `state`, when both print as a structure.
fn changed(state: &str, next: &str) -> String {
    let (Some(before), Some(after)) = (fields(state), fields(next)) else {
        return next.to_string();
    };
    let differ: Vec<&str> = after
        .iter()
        .copied()
        .filter(|field| !before.contains(field))
        .collect();
    if before.len() != after.len() || differ.is_empty() || differ.len() == after.len() {
        return next.to_string();
    }
    format!("{{ {}, and the rest as before }}", differ.join(", "))
}

fn fields(shown: &str) -> Option<Vec<&str>> {
    let inside = shown.strip_prefix("{ ")?.strip_suffix(" }")?;
    let mut depth = 0i32;
    let mut quoted = false;
    let mut escaped = false;
    let mut start = 0;
    let mut found = Vec::new();
    for (at, c) in inside.char_indices() {
        match c {
            _ if escaped => escaped = false,
            '\\' if quoted => escaped = true,
            '"' => quoted = !quoted,
            _ if quoted => {}
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 && starts_field(&inside[at + 1..]) => {
                found.push(inside[start..at].trim());
                start = at + 1;
            }
            _ => {}
        }
    }
    found.push(inside[start..].trim());
    Some(found)
}

fn starts_field(rest: &str) -> bool {
    rest.trim_start()
        .split_once(" := ")
        .is_some_and(|(name, _)| !name.contains(char::is_whitespace))
}

/// The line that says why the search gave no answer on `id`. A reason other than the time matters
/// only when nothing else looked at the property.
fn unsearched(session: &Session, id: &str) -> Option<String> {
    let lost = session.unsearched.iter().find(|lost| lost.id == id)?;
    let settled = session.verified.contains_key(id)
        || session.bounded.iter().any(|bound| bound.id == id)
        || session.unreached.iter().any(|bound| bound.id == id)
        || session.symbolic.iter().any(|found| found.id == id)
        || session.stopped.iter().any(|stopped| {
            stopped.id == id && matches!(stopped.stop, Stop::Time(_) | Stop::States(_))
        });
    (lost.why == NoAnswer::Time || !settled).then(|| format!("  {lost}"))
}

/// The line that says whether the walk reached what the reachability property `id` asks for.
fn reach(session: &Session, id: &str) -> Option<String> {
    let reached = session.reached.iter().find(|reached| reached.id == id);
    let missed = session.unreached.iter().find(|missed| missed.id == id);
    reached
        .map(|reached| format!("  reached by {}", shown(&reached.trace)))
        .or_else(|| {
            missed.map(|missed| {
                format!(
                    "  not reached up to depth {} ({} states)",
                    missed.depth, missed.states
                )
            })
        })
}

/// The line that says why the measure that the spec states for `id` proved nothing.
fn measured(session: &Session, id: &str) -> Option<String> {
    let measure = session.measures.iter().find(|measure| measure.id == id)?;
    let stop = &measure.stop;
    let place = match stop {
        MeasureStop::Breaks(breaks) => match (&breaks.action, &breaks.next) {
            (Some(action), Some(next)) => format!(
                ": from {}, {action} leads to {}",
                breaks.state,
                changed(&breaks.state, next)
            ),
            _ => format!(": at {}", breaks.state),
        },
        _ => String::new(),
    };
    Some(format!("  stated measure: {stop}{place}"))
}

pub(super) fn render(
    session: &Session,
    outcomes: &[Outcome],
    comparison: &Comparison,
    traced: Option<&TraceCheck>,
    files: &[Proof<'_>],
    inputs: Option<&Path>,
) -> String {
    let mut lines = Vec::new();
    let mut printed: Vec<(&Path, &Outcome)> = Vec::new();
    let mut hints: Vec<&str> = Vec::new();
    for spec in &session.specs {
        let id = spec.id.as_str();
        let settled = session.verified.contains_key(id)
            || session.refuted.iter().any(|refuted| refuted.id == id);
        property(
            session,
            outcomes,
            files,
            id,
            &mut printed,
            &mut hints,
            &mut lines,
        );
        if session.vacuous.iter().any(|vacuous| vacuous == id) {
            lines.push(
                "  maybe vacuous: on each input the search drew, a hypothesis failed".to_string(),
            );
        }
        lines.extend(unsearched(session, id));
        advise(&session.too_weak, id, &mut lines);
        if let Some(bound) = session.bounded.iter().find(|bound| bound.id == id) {
            lines.push(if id.ends_with(".always") {
                let wandered = if bound.runs == 0 {
                    String::new()
                } else {
                    format!(
                        " and on {} random runs of {} actions",
                        bound.runs, bound.steps
                    )
                };
                format!(
                    "  held in every state up to depth {} ({} states){wandered}",
                    bound.depth, bound.states
                )
            } else {
                format!("  held in all {} states the machine reaches", bound.states)
            });
        }
        lines.extend(
            session
                .stopped
                .iter()
                .filter(|stopped| stopped.id == id && !(settled && stopped.stop == Stop::Unsettled))
                .map(|stopped| format!("  {}", stopped.stop)),
        );
        if let Some(symbolic) = session
            .symbolic
            .iter()
            .find(|found| found.id == id && !settled)
        {
            lines.push(format!(
                "  proved for any {} actions or fewer, whatever their arguments",
                symbolic.steps
            ));
        }
        lines.extend(reach(session, id));
        lines.extend(measured(session, id).filter(|_| !settled));
        if let Some(step) = session
            .not_inductive
            .iter()
            .find(|step| step.id == id && !settled)
        {
            lines.push(format!(
                "  not inductive: from {}, {} leads to {}",
                step.state,
                step.action,
                changed(&step.state, &step.next)
            ));
        }
    }
    if !session.learned.is_empty() {
        lines.push("· formal learned these invariants, and Lean proves them too:".to_string());
        lines.extend(session.learned.iter().map(|clause| format!("    {clause}")));
    }
    for idle in &session.idle {
        lines.push(format!(
            "· {} never changes a state up to depth {} ({} states)",
            idle.action, idle.depth, idle.states
        ));
    }
    let left = |id: &String| !session.verified.contains_key(id);
    if session.inductive_together.iter().any(left) {
        lines.push(format!(
            "· inductive together, prove them in one induction: {}",
            session.inductive_together.join(", ")
        ));
    }
    compared(session, comparison, inputs, &mut lines);
    if let Some(check) = traced {
        lines.extend(traced_lines(check));
    }
    lines.push(summary(session, comparison, traced));
    lines.join("\n")
}

fn shown(trace: &str) -> String {
    let line = trace.split_whitespace().collect::<Vec<_>>().join(" ");
    if line.chars().count() <= LONGEST_TRACE {
        return line;
    }
    let cut: String = line.chars().take(LONGEST_TRACE).collect();
    format!("{cut}…")
}

/// What a counterexample says: with a gap in the model, it holds for one guess at the unknown code.
fn refutation(session: &Session) -> &'static str {
    let spec = session.lean_spec.as_ref();
    if spec.is_some_and(|spec| spec.incomplete.is_some()) {
        "not provable while the model has gaps, because one guess at them breaks it"
    } else {
        "refuted"
    }
}

fn property<'a>(
    session: &Session,
    outcomes: &'a [Outcome],
    files: &'a [Proof],
    id: &str,
    printed: &mut Vec<(&'a Path, &'a Outcome)>,
    hints: &mut Vec<&'a str>,
    lines: &mut Vec<String>,
) {
    if let Some(refuted) = session.refuted.iter().find(|refuted| refuted.id == id) {
        lines.push(format!(
            "✗ {id}  {}: {}",
            refutation(session),
            refuted.counterexample.join(", ")
        ));
        if !refuted.issue.is_empty() {
            lines.push(format!("  {}", refuted.issue));
        }
        return;
    }
    if session.verified.contains_key(id) {
        let how = match session.origin(id) {
            Origin::Cache => "cached",
            Origin::Recovered => "verified by formal's own tactics",
            Origin::Submitted => "verified",
        };
        lines.push(format!("✓ {id}  {how}"));
        return;
    }
    let Some(file) = files.iter().find(|file| file.id == id) else {
        return;
    };
    let Some(failed) = outcomes
        .iter()
        .find(|outcome| outcome.id == id && outcome.status == Status::Failed)
    else {
        lines.push(format!(
            "· {id}  no proof: write {} declaring `theorem {id}.holds : {id}`",
            file.path.display()
        ));
        return;
    };
    let place = match (failed.line, failed.col) {
        (Some(line), Some(col)) => format!("{}:{line}:{col}", file.path.display()),
        _ => file.path.display().to_string(),
    };
    let as_above = printed
        .iter()
        .any(|(path, earlier)| *path == file.path && same_failure(earlier, failed));
    if as_above {
        lines.push(format!("✗ {id}  {place}, as above"));
        return;
    }
    printed.push((&file.path, failed));
    lines.push(format!("✗ {id}  {place}"));
    lines.extend(failed.error.lines().map(|line| format!("    {line}")));
    let before = lines.len();
    lines.extend(
        session
            .dead_ends
            .iter()
            .filter(|dead| dead.id == id)
            .map(|dead| format!("  {dead}")),
    );
    if failed.hint.is_empty() || lines.len() > before {
        return;
    }
    if hints.contains(&failed.hint.as_str()) {
        lines.push("  hint: as above".to_string());
    } else {
        hints.push(&failed.hint);
        let mut hint = failed.hint.lines();
        lines.push(format!("  hint: {}", hint.next().unwrap_or_default()));
        lines.extend(hint.map(|line| format!("    {line}")));
    }
}

fn summary(session: &Session, comparison: &Comparison, traced: Option<&TraceCheck>) -> String {
    let holding = session.cached_ids().len();
    let total = session.specs.len();
    let mut parts = vec![format!("{holding} of {total} properties hold")];
    let open = session.work_ids();
    let bounded = session
        .bounded
        .iter()
        .filter(|bound| bound.id.ends_with(".always") && open.contains(&bound.id.as_str()))
        .count();
    if bounded > 0 {
        parts.push(format!("{bounded} held only up to a depth"));
    }
    let spec = session.lean_spec.as_ref();
    let gaps = spec.and_then(|spec| spec.incomplete.as_ref());
    if let Some((_, gaps)) = gaps {
        parts.push(format!("the model has {} gaps", gaps.len()));
    }
    if !session.refuted.is_empty() {
        let how = if gaps.is_some() {
            "not provable yet"
        } else {
            "refuted"
        };
        parts.push(format!("{} {how}", session.refuted.len()));
    }
    let functions = session.evaluated.len();
    if functions > 0 {
        let matched = comparison.matched.len() + comparison.kept.len();
        parts.push(format!("{matched} of {functions} functions match the code"));
    }
    if let Some(check) = traced {
        let allowed = check.allowed.len();
        let total = check.total();
        parts.push(format!("{allowed} of {total} traces allowed"));
    }
    parts.join(", ")
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use formal_core::lean_spec::{
        Advice,
        Bound,
        Breaks,
        Pair,
        Refutation,
    };
    use formal_service::session::{
        DeadEnd,
        Idle,
        Native,
        Reached,
        SecondModel,
        Seen,
        StatedMeasure,
        Stopped,
        Unsearched,
    };

    use super::{
        super::{
            passed,
            testing::{
                failure,
                session,
                wrap,
            },
        },
        *,
    };

    fn file(id: &str, own: bool) -> Proof<'static> {
        let path = PathBuf::from(format!("proofs/R/{}.lean", id.trim_start_matches("R.")));
        Proof {
            id: id.to_string(),
            path: path.clone(),
            own,
            files: Vec::new(),
        }
    }

    #[test]
    fn a_verified_property_is_one_line_and_the_run_passes() {
        let mut session = session(&["R.p"]);
        session.verified.insert("R.p".to_string(), String::new());
        assert_eq!(
            render(&session, &[], &Comparison::default(), None, &[], None),
            "✓ R.p  verified\n1 of 1 properties hold"
        );
        assert!(passed(&session, &Comparison::default()));
    }

    #[test]
    fn a_stated_measure_that_proves_nothing_says_why() {
        let breaks = Breaks {
            condition: "the measure stays".to_string(),
            thread: 0,
            state: "{ n := 3, service := 1 }".to_string(),
            action: Some("R.Action.enter 0".to_string()),
            next: Some("{ n := 3, service := 2 }".to_string()),
            before: vec![0, 1],
            after: vec![0, 1],
        };
        let still = Breaks {
            condition: "no thread helps".to_string(),
            action: None,
            next: None,
            after: Vec::new(),
            ..breaks.clone()
        };
        let said = |stop: MeasureStop| {
            let mut session = session(&["R.p"]);
            let id = "R.p".to_string();
            session.measures.push(StatedMeasure { id, stop });
            let files = [file("R.p", true)];
            let report = render(&session, &[], &Comparison::default(), None, &files, None);
            report.lines().nth(1).expect("a second line").to_string()
        };
        assert_eq!(
            said(MeasureStop::Breaks(breaks)),
            "  stated measure: thread 0 waits and the measure stays (the measure is (0, 1), then \
             (0, 1)): from { n := 3, service := 1 }, R.Action.enter 0 leads to { service := 2, \
             and the rest as before }"
        );
        assert_eq!(
            said(MeasureStop::Breaks(still)),
            "  stated measure: thread 0 waits and no thread helps: at { n := 3, service := 1 }"
        );
        assert!(said(MeasureStop::Unanswered).contains("must be a `Nat` or a tuple of them"));
        let unproved = said(MeasureStop::Unproved(Seen::Whole));
        assert!(unproved.contains("it holds for 3 threads"), "{unproved}");
        assert!(unproved.contains("an invariant may be missing"));
        let part = said(MeasureStop::Unwritten(Seen::Part));
        assert!(
            part.contains("in the states of 3 threads that formal checked"),
            "{part}"
        );
        assert!(part.contains("a phase from an enumeration"));
        assert!(said(MeasureStop::Unfinished).contains("did not finish"));
    }

    #[test]
    fn a_failure_names_its_place_and_its_hint() {
        let session = session(&["R.p"]);
        let report = render(
            &session,
            &[failure("R.p", "reduce the term first")],
            &Comparison::default(),
            None,
            &[file("R.p", true)],
            None,
        );
        assert_eq!(
            report,
            "✗ R.p  proofs/R/p.lean:4:2\n    omega could not prove the goal\n    b ≤ -1\n  hint: reduce the term first\n0 of 1 properties hold"
        );
        assert!(!passed(&session, &Comparison::default()));
    }

    #[test]
    fn a_hint_already_given_is_not_repeated() {
        let session = session(&["R.p", "R.q"]);
        let report = render(
            &session,
            &[failure("R.p", "reduce it"), failure("R.q", "reduce it")],
            &Comparison::default(),
            None,
            &[file("R.p", true), file("R.q", true)],
            None,
        );
        assert_eq!(report.matches("reduce it").count(), 1, "{report}");
        assert!(report.contains("  hint: as above"), "{report}");
    }

    #[test]
    fn a_missing_proof_names_the_file_and_the_theorem() {
        let session = session(&["R.p"]);
        let report = render(
            &session,
            &[],
            &Comparison::default(),
            None,
            &[file("R.p", false)],
            None,
        );
        assert!(
            report.starts_with(
                "· R.p  no proof: write proofs/R/p.lean declaring `theorem R.p.holds : R.p`"
            ),
            "{report}"
        );
    }

    #[test]
    fn a_refuted_property_shows_its_counterexample_and_fails_the_run() {
        let mut session = session(&["R.p"]);
        session.refuted.push(Refutation {
            id: "R.p".to_string(),
            counterexample: vec!["x := 0".to_string()],
            issue: "0 < 0 does not hold".to_string(),
        });
        let report = render(&session, &[], &Comparison::default(), None, &[], None);
        assert!(
            report.starts_with("✗ R.p  refuted: x := 0\n  0 < 0 does not hold"),
            "{report}"
        );
        assert!(!passed(&session, &Comparison::default()));
    }

    #[test]
    fn a_verified_property_the_search_never_met_is_marked_and_still_passes() {
        let mut session = session(&["R.p"]);
        session.verified.insert("R.p".to_string(), String::new());
        session.vacuous.push("R.p".to_string());
        assert_eq!(
            render(&session, &[], &Comparison::default(), None, &[], None),
            "✓ R.p  verified\n  maybe vacuous: on each input the search drew, a hypothesis failed\n\
             1 of 1 properties hold"
        );
        assert!(passed(&session, &Comparison::default()));
    }

    #[test]
    fn a_lost_search_is_said_and_an_untestable_property_only_when_nothing_settles_it() {
        let lost = |verified: bool, why: NoAnswer| {
            let mut session = session(&["R.p"]);
            if verified {
                session.verified.insert("R.p".to_string(), String::new());
            }
            session.unsearched.push(Unsearched {
                id: "R.p".to_string(),
                why,
            });
            render(&session, &[], &Comparison::default(), None, &[], None)
        };
        let line = "  not searched for a counterexample: Lean ";
        for verified in [false, true] {
            assert!(lost(verified, NoAnswer::Time).contains(&format!("{line}ran out of time\n")));
        }
        let error = || NoAnswer::Error("no instance".to_string());
        assert!(
            lost(false, error()).contains(&format!("{line}stopped on an error: no instance\n"))
        );
        assert!(lost(false, NoAnswer::Silent).contains(&format!("{line}printed no answer\n")));
        assert!(!lost(true, error()).contains(line));
    }

    #[test]
    fn a_walk_that_gave_no_answer_does_not_hide_a_lost_search() {
        let shown = |stop: Stop| {
            let mut session = session(&["R.p"]);
            session.unsearched.push(Unsearched {
                id: "R.p".to_string(),
                why: NoAnswer::Error("no instance".to_string()),
            });
            session.stopped.push(Stopped {
                id: "R.p".to_string(),
                stop,
            });
            render(&session, &[], &Comparison::default(), None, &[], None)
                .contains("not searched for a counterexample")
        };
        assert!(shown(Stop::Unsettled));
        assert!(shown(Stop::Unwalked(Native::Uncompiled, NoAnswer::Silent)));
        assert!(!shown(Stop::States(3)));
    }

    #[test]
    fn a_step_shows_only_the_fields_it_changes() {
        let state = "{ term := fun _ => 1, seen := [1, 2], role := fun | 0, 1 => \"a, b := \" | _, _ => \"\" }";
        let next = state.replace("[1, 2]", "[1, 2, 3]");
        assert_eq!(
            changed(state, &next),
            "{ seen := [1, 2, 3], and the rest as before }"
        );
        assert_eq!(changed("{ n := 4 }", "{ n := 5 }"), "{ n := 5 }");
        assert_eq!(changed("(1, 2)", "(1, 3)"), "(1, 3)");
        assert_eq!(changed(state, state), state);
    }

    #[test]
    fn a_liveness_bound_says_the_walk_reached_every_state() {
        let id = "Live.a_fair_reset_empties_it";
        let mut session = session(&[id]);
        session.bounded.push(Bound {
            id: id.to_string(),
            depth: 10,
            states: 3,
            runs: 0,
            steps: 0,
        });
        let report = render(
            &session,
            &[],
            &Comparison::default(),
            None,
            &[file(id, false)],
            None,
        );
        assert!(
            report.contains("\n  held in all 3 states the machine reaches\n"),
            "{report}"
        );
    }

    #[test]
    fn a_bound_is_shown_under_its_property() {
        let mut session = session(&["R.inv.always", "R.live"]);
        for id in ["R.inv.always", "R.live"] {
            session.bounded.push(Bound {
                id: id.to_string(),
                depth: 10,
                states: 42,
                runs: 0,
                steps: 0,
            });
        }
        let report = render(
            &session,
            &[],
            &Comparison::default(),
            None,
            &[file("R.inv.always", false), file("R.live", false)],
            None,
        );
        assert!(
            report.contains("\n  held in every state up to depth 10 (42 states)\n"),
            "{report}"
        );
        assert!(
            report.ends_with("\n0 of 2 properties hold, 1 held only up to a depth"),
            "{report}"
        );
    }

    #[test]
    fn a_bound_names_the_random_runs_past_the_walk() {
        let id = "R.inv.always";
        let mut session = session(&[id]);
        session.bounded.push(Bound {
            id: id.to_string(),
            depth: 10,
            states: 11,
            runs: 1000,
            steps: 1000,
        });
        let report = render(
            &session,
            &[],
            &Comparison::default(),
            None,
            &[file(id, false)],
            None,
        );
        assert!(
            report.contains(
                "\n  held in every state up to depth 10 (11 states) and on 1000 random runs of 1000 actions\n"
            ),
            "{report}"
        );
    }

    #[test]
    fn a_dead_end_is_shown_under_its_failed_proof() {
        let mut session = session(&["R.p"]);
        session.dead_ends.push(DeadEnd {
            id: "R.p".to_string(),
            goal: "case right".to_string(),
            refutation: Refutation {
                id: "∀ (l : List Nat), l = []".to_string(),
                counterexample: vec!["l := [0]".to_string()],
                issue: "[0] = [] does not hold".to_string(),
            },
        });
        let failed = Outcome::rejected("R.p", "", "unsolved goals", "Close each one.");
        let report = render(
            &session,
            &[failed],
            &Comparison::default(),
            None,
            &[file("R.p", true)],
            None,
        );
        assert!(
            report.contains(
                "\n    unsolved goals\n  dead end: case right fails for l := [0] ([0] = [] does \
                 not hold). No tactic proves it, so go back to the step that made it.\n"
            ),
            "{report}"
        );
        session.dead_ends[0].refutation.issue.clear();
        assert_eq!(
            session.dead_ends[0].to_string(),
            "dead end: case right fails for l := [0]. No tactic proves it, so go back to the step that made it."
        );
        assert!(!report.contains("Close each one."), "{report}");
    }

    #[test]
    fn a_walk_that_stopped_says_why_under_its_property() {
        let mut session = session(&["R.inv.always"]);
        session.stopped.push(Stopped {
            id: "R.inv.always".to_string(),
            stop: Stop::Unwalked(Native::Unbuilt, NoAnswer::Time),
        });
        let report = render(
            &session,
            &[],
            &Comparison::default(),
            None,
            &[file("R.inv.always", false)],
            None,
        );
        assert!(
            report.contains(
                "\n  not walked: the native program did not build, and the interpreter ran out of \
                 time\n"
            ),
            "{report}"
        );
    }

    #[test]
    fn a_walk_that_settled_nothing_is_not_shown_under_a_proved_property() {
        let mut session = session(&["R.live"]);
        session.stopped.push(Stopped {
            id: "R.live".to_string(),
            stop: Stop::Unsettled,
        });
        let shown = |session: &Session| {
            let files = [file("R.live", false)];
            render(session, &[], &Comparison::default(), None, &files, None).contains("not settled")
        };
        assert!(shown(&session));
        session.verified.insert("R.live".to_string(), String::new());
        assert!(!shown(&session));
    }

    #[test]
    fn a_machine_s_reach_and_its_idle_actions_are_shown() {
        let mut session = session(&["R.seen", "R.missed"]);
        session.reached.push(Reached {
            id: "R.seen".to_string(),
            trace: "[R.Action.up]".to_string(),
        });
        session.unreached.push(Bound {
            id: "R.missed".to_string(),
            depth: 2,
            states: 3,
            runs: 0,
            steps: 0,
        });
        session.idle.push(Idle {
            action: "R.Action.down".to_string(),
            depth: 2,
            states: 3,
        });
        let files = [file("R.seen", false), file("R.missed", false)];
        let report = render(&session, &[], &Comparison::default(), None, &files, None);
        assert_eq!(shown("[a,\n b]"), "[a, b]");
        assert_eq!(shown(&"x".repeat(600)).chars().count(), LONGEST_TRACE + 1);
        for line in [
            "\n  reached by [R.Action.up]\n",
            "\n  not reached up to depth 2 (3 states)\n",
            "\n· R.Action.down never changes a state up to depth 2 (3 states)\n",
        ] {
            assert!(report.contains(line), "{report}");
        }
    }

    #[test]
    fn an_error_in_a_file_that_two_properties_share_is_shown_once() {
        let session = session(&["R.p", "R.q"]);
        let shared = |id: &str| Proof {
            id: id.to_string(),
            path: PathBuf::from("proofs/R/both.lean"),
            own: false,
            files: Vec::new(),
        };
        let mut failed =
            ["R.p", "R.q"].map(|id| Outcome::rejected(id, "", "type mismatch", "swap"));
        for outcome in &mut failed {
            (outcome.line, outcome.col) = (Some(4), Some(2));
        }
        let files = [shared("R.p"), shared("R.q")];
        assert_eq!(
            render(
                &session,
                &failed,
                &Comparison::default(),
                None,
                &files,
                None
            ),
            "✗ R.p  proofs/R/both.lean:4:2\n    type mismatch\n  hint: swap\n\
             ✗ R.q  proofs/R/both.lean:4:2, as above\n0 of 2 properties hold"
        );
    }

    #[test]
    fn a_shared_error_is_shown_in_full_at_the_first_property_that_prints_it() {
        let mut session = session(&["R.o", "R.p", "R.q"]);
        session.verified.insert("R.o".to_string(), String::new());
        let shared = |id: &str| Proof {
            id: id.to_string(),
            path: PathBuf::from("proofs/R/both.lean"),
            own: false,
            files: Vec::new(),
        };
        let mut failed =
            ["R.o", "R.q", "R.p"].map(|id| Outcome::rejected(id, "", "type mismatch", ""));
        for outcome in &mut failed {
            (outcome.line, outcome.col) = (Some(4), Some(2));
        }
        let report = render(
            &session,
            &failed,
            &Comparison::default(),
            None,
            &[shared("R.o"), shared("R.p"), shared("R.q")],
            None,
        );
        assert!(
            report.contains(
                "✗ R.p  proofs/R/both.lean:4:2\n    type mismatch\n✗ R.q  proofs/R/both.lean:4:2, as above"
            ),
            "{report}"
        );
    }

    #[test]
    fn advice_sits_under_its_function_and_its_property_and_fails_nothing() {
        let mut session = session(&["R.p"]);
        session.evaluated.push(wrap());
        let advice = |subject: &str, said: &str| Advice {
            subject: subject.to_string(),
            said: said.to_string(),
        };
        session.lints.push(advice(
            "R.wrap",
            "`%` with no guard that the divisor is not 0",
        ));
        session.too_few.push(advice(
            "R.wrap",
            "inputs too few: `Int.fmod` for `%` gives the same answers",
        ));
        session.too_weak.push(advice(
            "R.p",
            "too weak: no counterexample when R.wrap uses `Int.fmod` for `%`",
        ));
        session.verified.insert("R.p".to_string(), String::new());
        let comparison = Comparison {
            uncompared: Vec::new(),
            kept: Vec::new(),
            matched: vec!["R.wrap".to_string()],
            differed: Vec::new(),
        };
        let report = render(&session, &[], &comparison, None, &[], None);
        assert!(
            report.contains(
                "\n  too weak: no counterexample when R.wrap uses `Int.fmod` for `%`\n✓ R.wrap  matches ring.py \
                 wrap\n  `%` with no guard that the divisor is not 0\n  inputs too few: `Int.fmod` \
                 for `%` gives the same answers\n  a second model, written from the code alone, can \
                 find such inputs: ask the user, then use --second\n"
            ),
            "{report}"
        );
        assert!(passed(&session, &comparison));
        session.paired.push((
            Pair {
                first: "R.wrap".to_string(),
                second: "S.wrap".to_string(),
                id: "FormalSecond.wrap".to_string(),
            },
            SecondModel::Proved,
        ));
        let report = render(&session, &[], &comparison, None, &[], None);
        assert!(!report.contains("a second model"), "{report}");
    }
}
