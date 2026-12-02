use std::{
    fs,
    path::{
        Path,
        PathBuf,
    },
    process::ExitCode,
};

use formal_core::{
    lean_spec::LeanSpec,
    lean_text::blank_comments,
    proof_cache::sha256_hex,
};
use formal_lean::{
    audit::UNAUDITED,
    env::Env,
    logger,
    toolchain::Toolchain,
    verifier::LeanResult,
};
use formal_server::AppState;
use formal_service::{
    checker::{
        Checker,
        Outcome,
        Status,
    },
    session::{
        CompareError,
        Comparison,
        Origin,
        Session,
    },
};
use serde_json::{
    Value,
    json,
};

use crate::{
    FAILED,
    REFUSED,
};

struct Proof {
    id: String,
    path: PathBuf,
    found: bool,
}

const INLINE_INPUTS: usize = 200;

const LONGEST_TRACE: usize = 200;

const LONGEST_REJECTION: usize = 300;

pub(crate) struct Paths<'a> {
    pub(crate) spec: &'a Path,
    pub(crate) proofs: &'a Path,
    pub(crate) answers: Option<&'a Path>,
    pub(crate) inputs: Option<&'a Path>,
}

pub(crate) fn run(env: &Env, paths: &Paths<'_>) -> ExitCode {
    logger::silence();
    match check(env, paths) {
        Ok((report, true)) => {
            println!("{report}");
            ExitCode::SUCCESS
        }
        Ok((report, false)) => {
            println!("{report}");
            ExitCode::from(FAILED)
        }
        Err(refusal) => {
            eprintln!("formal: {refusal}");
            ExitCode::from(REFUSED)
        }
    }
}

fn check(env: &Env, paths: &Paths<'_>) -> Result<(String, bool), String> {
    let path =
        fs::canonicalize(paths.spec).map_err(|e| format!("{}: {e}", paths.spec.display()))?;
    let spec = LeanSpec::load(&path.to_string_lossy()).map_err(|e| e.to_string())?;
    let answers = paths.answers.map(read_answers).transpose()?;
    let layout: Vec<(String, PathBuf)> = spec
        .properties
        .iter()
        .map(|id| (id.clone(), spec.proof_path(paths.proofs, id)))
        .collect();
    let source = spec.source.clone();
    let text = fs::read_to_string(&path).map_err(|e| format!("{}: {e}", paths.spec.display()))?;
    let text = blank_comments(&text);
    let state = AppState::resolve(env).map_err(|e| e.to_string())?;
    let session = state
        .sessions
        .open_spec(&state.runner, &state.cache, spec)
        .map_err(|e| {
            let rejected = matches!(e, CompareError::Evaluation(_))
                .then(|| state.runner.verify(&source, None))
                .and_then(|alone| unusable(&alone, &source, &text, paths.spec));
            rejected.unwrap_or_else(|| e.to_string())
        })?;
    let mut session = session
        .lock()
        .map_err(|_| "the session lock is poisoned".to_string())?;

    let comparison = answers
        .map(|answers| session.compare(&answers))
        .transpose()
        .map_err(|e| e.to_string())?;
    if let Some(file) = paths.inputs {
        write_inputs(&session, file)?;
    }

    let files = proof_files(&session, &layout);
    let submitted: Vec<(String, String)> = files
        .iter()
        .filter(|proof| proof.found)
        .map(|proof| {
            fs::read_to_string(&proof.path)
                .map(|lean| (proof.id.clone(), lean))
                .map_err(|e| format!("{}: {e}", proof.path.display()))
        })
        .collect::<Result<_, _>>()?;
    let checker = Checker::new(&state.runner, state.table);
    let mut outcomes = session
        .check(&checker, &state.cache, &submitted)
        .map_err(|e| e.to_string())?;
    let missing: Vec<String> = files
        .iter()
        .filter(|proof| !proof.found)
        .map(|proof| proof.id.clone())
        .collect();
    outcomes.extend(session.prove(&checker, &state.cache, &missing));
    if !session.work_ids().is_empty() && !outcomes.iter().any(reached_the_proof) {
        let key = sha256_hex(&format!("accepted spec\n{source}"));
        let known = outcomes.is_empty()
            && Toolchain::resolve(env).which("lake").is_some()
            && state.cache.load::<Value>(&key).is_some();
        if !known {
            let alone = state.runner.verify(&source, None);
            if let Some(refusal) = unusable(&alone, &source, &text, paths.spec) {
                return Err(refusal);
            }
            state.cache.save(&key, &json!({ "accepted": true }));
        }
    }

    Ok((
        render(
            &session,
            &outcomes,
            comparison.as_ref(),
            &files,
            paths.inputs,
        ),
        passed(&session, comparison.as_ref()),
    ))
}

fn reached_the_proof(outcome: &Outcome) -> bool {
    outcome.verified() || outcome.line.is_some()
}

fn unusable(alone: &LeanResult, source: &str, text: &str, spec: &Path) -> Option<String> {
    if alone.success {
        return None;
    }
    let output = alone.output.trim();
    let first = alone.first_error();
    let unrun = first.is_none_or(|error| error.data == "timeout" || error.data == UNAUDITED);
    if unrun {
        let why = match first {
            Some(error) if output.is_empty() => &error.data,
            _ => output,
        };
        return Some(format!("could not run Lean on the spec: {why}"));
    }
    let error = first?;
    let lines = u32::try_from(text.lines().count()).unwrap_or(u32::MAX);
    let place = match error.position() {
        _ if !source.starts_with(text) => format!("{} or a spec it imports", spec.display()),
        (Some(line), Some(col)) if line <= lines => format!("{}:{line}:{col}", spec.display()),
        _ => spec.display().to_string(),
    };
    let what: String = error
        .data
        .split("\n\n")
        .next()
        .unwrap_or_default()
        .chars()
        .take(LONGEST_REJECTION)
        .collect();
    Some(format!("Lean rejected the spec: {place}\n{what}"))
}

fn read_answers(path: &Path) -> Result<Vec<(String, Vec<Value>)>, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    parse_answers(&text).map_err(|e| format!("{}: {e}", path.display()))
}

fn parse_answers(text: &str) -> Result<Vec<(String, Vec<Value>)>, String> {
    let parsed: serde_json::Map<String, Value> = serde_json::from_str(text)
        .map_err(|e| format!("{e}: expected {{\"<function>\": [answers]}}"))?;
    parsed
        .into_iter()
        .map(|(function, answers)| match answers {
            Value::Array(answers) => Ok((function, answers)),
            _ => Err(format!("the answers for {function} are not a list")),
        })
        .collect()
}

fn write_inputs(session: &Session, file: &Path) -> Result<(), String> {
    let inputs: serde_json::Map<String, Value> = session
        .evaluated
        .iter()
        .map(|function| {
            (
                function.function.clone(),
                Value::Array(function.inputs.clone()),
            )
        })
        .collect();
    fs::write(file, Value::Object(inputs).to_string())
        .map_err(|e| format!("{}: {e}", file.display()))
}

fn proof_files(session: &Session, layout: &[(String, PathBuf)]) -> Vec<Proof> {
    let work = session.work_ids();
    layout
        .iter()
        .filter(|(id, _)| work.contains(&id.as_str()))
        .filter(|(id, _)| session.refuted.iter().all(|refuted| refuted.id != *id))
        .map(|(id, path)| Proof {
            id: id.clone(),
            found: path.is_file(),
            path: path.clone(),
        })
        .collect()
}

fn passed(session: &Session, comparison: Option<&Comparison>) -> bool {
    let compared = session.evaluated.iter().all(|function| {
        comparison.is_some_and(|comparison| comparison.matched.contains(&function.function))
    });
    session.complete() && compared
}

fn render(
    session: &Session,
    outcomes: &[Outcome],
    comparison: Option<&Comparison>,
    files: &[Proof],
    inputs: Option<&Path>,
) -> String {
    let mut lines = Vec::new();
    let mut hints: Vec<&str> = Vec::new();
    for spec in &session.specs {
        let id = spec.id.as_str();
        property(session, outcomes, files, id, &mut hints, &mut lines);
        if let Some(bound) = session.bounded.iter().find(|bound| bound.id == id) {
            lines.push(format!(
                "  held in every state up to depth {} ({} states)",
                bound.depth, bound.states
            ));
        }
        if let Some(symbolic) = session.symbolic.iter().find(|found| found.id == id) {
            lines.push(format!(
                "  proved for any {} actions or fewer, whatever their arguments",
                symbolic.steps
            ));
        }
        if let Some(reached) = session.reached.iter().find(|reached| reached.id == id) {
            lines.push(format!("  reached by {}", shown(&reached.trace)));
        }
        if let Some(missed) = session.unreached.iter().find(|missed| missed.id == id) {
            lines.push(format!(
                "  not reached up to depth {} ({} states)",
                missed.depth, missed.states
            ));
        }
        if let Some(step) = session
            .not_inductive
            .iter()
            .find(|step| step.id == id && !session.verified.contains_key(id))
        {
            lines.push(format!(
                "  not inductive: from {}, {} leads to {}",
                step.state, step.action, step.next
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
    lines.push(summary(session, comparison));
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

fn property<'a>(
    session: &Session,
    outcomes: &'a [Outcome],
    files: &[Proof],
    id: &str,
    hints: &mut Vec<&'a str>,
    lines: &mut Vec<String>,
) {
    if let Some(refuted) = session.refuted.iter().find(|refuted| refuted.id == id) {
        lines.push(format!(
            "✗ {id}  refuted: {}",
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
    lines.push(format!("✗ {id}  {place}"));
    lines.extend(failed.error.lines().map(|line| format!("    {line}")));
    if failed.hint.is_empty() {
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

fn compared(
    session: &Session,
    comparison: Option<&Comparison>,
    inputs: Option<&Path>,
    lines: &mut Vec<String>,
) {
    for function in &session.evaluated {
        let name = &function.function;
        let differed =
            comparison.and_then(|found| found.differed.iter().find(|d| d.function == *name));
        let matched = comparison.is_some_and(|found| found.matched.contains(name));
        if let Some(difference) = differed {
            lines.push(format!(
                "✗ {name}  differs from {} at {}: spec {}, code {}",
                function.code, difference.input, difference.spec, difference.code
            ));
        } else if matched {
            lines.push(format!("✓ {name}  matches {}", function.code));
        } else {
            let count = function.inputs.len();
            let inline = Value::Array(function.inputs.clone()).to_string();
            let what = match inputs {
                Some(file) => format!(
                    "run {} on the {count} inputs in {}",
                    function.code,
                    file.display()
                ),
                None if inline.len() <= INLINE_INPUTS => {
                    format!("run {} on {inline}", function.code)
                }
                None => format!(
                    "{count} inputs: write them with --inputs <file>, run {} on each",
                    function.code
                ),
            };
            lines.push(format!(
                "· {name}  compare: {what}, then pass --answers <file> holding {{\"{name}\": [answers]}}"
            ));
        }
    }
}

fn summary(session: &Session, comparison: Option<&Comparison>) -> String {
    let holding = session.cached_ids().len();
    let total = session.specs.len();
    let mut parts = vec![format!("{holding} of {total} properties hold")];
    if !session.refuted.is_empty() {
        parts.push(format!("{} refuted", session.refuted.len()));
    }
    let functions = session.evaluated.len();
    if functions > 0 {
        let matched = comparison.map_or(0, |found| found.matched.len());
        parts.push(format!("{matched} of {functions} functions match the code"));
    }
    parts.join(", ")
}

#[cfg(test)]
mod tests {
    use std::{
        collections::HashMap,
        time::Instant,
    };

    use formal_core::{
        lean_spec::{
            Bound,
            Difference,
            Evaluated,
            Refutation,
        },
        property::PropertySpec,
    };
    use formal_service::session::{
        Idle,
        Reached,
    };

    use super::*;

    fn session(ids: &[&str]) -> Session {
        Session {
            id: "s".to_string(),
            created_at: Instant::now(),
            specs: ids
                .iter()
                .map(|id| PropertySpec {
                    id: (*id).to_string(),
                    ..PropertySpec::default()
                })
                .collect(),
            keys: HashMap::new(),
            verified: HashMap::new(),
            attempts: HashMap::new(),
            hits: HashMap::new(),
            stale: Vec::new(),
            recovered: Vec::new(),
            lean_spec: None,
            evaluated: Vec::new(),
            refuted: Vec::new(),
            bounded: Vec::new(),
            not_inductive: Vec::new(),
            inductive_together: Vec::new(),
            idle: Vec::new(),
            reached: Vec::new(),
            unreached: Vec::new(),
            symbolic: Vec::new(),
            learned: Vec::new(),
        }
    }

    fn file(id: &str, found: bool) -> Proof {
        Proof {
            id: id.to_string(),
            path: PathBuf::from(format!("proofs/R/{}.lean", id.trim_start_matches("R."))),
            found,
        }
    }

    fn failure(id: &str, hint: &str) -> Outcome {
        Outcome {
            line: Some(4),
            col: Some(2),
            ..Outcome::rejected(id, "", "omega could not prove the goal\nb ≤ -1", hint)
        }
    }

    fn wrap() -> Evaluated {
        Evaluated {
            function: "R.wrap".to_string(),
            code: "ring.py wrap".to_string(),
            inputs: vec![json!([7, -3])],
            answers: vec![json!(1)],
        }
    }

    #[test]
    fn a_verified_property_is_one_line_and_the_run_passes() {
        let mut session = session(&["R.p"]);
        session.verified.insert("R.p".to_string(), String::new());
        assert_eq!(
            render(&session, &[], None, &[], None),
            "✓ R.p  verified\n1 of 1 properties hold"
        );
        assert!(passed(&session, None));
    }

    #[test]
    fn a_failure_names_its_place_and_its_hint() {
        let session = session(&["R.p"]);
        let report = render(
            &session,
            &[failure("R.p", "reduce the term first")],
            None,
            &[file("R.p", true)],
            None,
        );
        assert_eq!(
            report,
            "✗ R.p  proofs/R/p.lean:4:2\n    omega could not prove the goal\n    b ≤ -1\n  hint: reduce the term first\n0 of 1 properties hold"
        );
        assert!(!passed(&session, None));
    }

    #[test]
    fn a_hint_already_given_is_not_repeated() {
        let session = session(&["R.p", "R.q"]);
        let report = render(
            &session,
            &[failure("R.p", "reduce it"), failure("R.q", "reduce it")],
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
        let report = render(&session, &[], None, &[file("R.p", false)], None);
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
        let report = render(&session, &[], None, &[], None);
        assert!(
            report.starts_with("✗ R.p  refuted: x := 0\n  0 < 0 does not hold"),
            "{report}"
        );
        assert!(!passed(&session, None));
    }

    #[test]
    fn a_bound_is_shown_under_its_property() {
        let mut session = session(&["R.inv.always"]);
        session.bounded.push(Bound {
            id: "R.inv.always".to_string(),
            depth: 10,
            states: 42,
        });
        let report = render(&session, &[], None, &[file("R.inv.always", false)], None);
        assert!(
            report.contains("\n  held in every state up to depth 10 (42 states)"),
            "{report}"
        );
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
        });
        session.idle.push(Idle {
            action: "R.Action.down".to_string(),
            depth: 2,
            states: 3,
        });
        let files = [file("R.seen", false), file("R.missed", false)];
        let report = render(&session, &[], None, &files, None);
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
    fn a_function_without_answers_asks_for_them_and_fails_the_run() {
        let mut session = session(&[]);
        session.evaluated.push(wrap());
        let report = render(&session, &[], None, &[], None);
        assert!(
            report.starts_with("· R.wrap  compare: run ring.py wrap on [[7,-3]], then pass --answers <file> holding {\"R.wrap\": [answers]}"),
            "{report}"
        );
        assert!(!passed(&session, None));
    }

    #[test]
    fn many_inputs_are_counted_rather_than_printed() {
        let mut session = session(&[]);
        let mut many = wrap();
        many.inputs = (0..1000).map(|n| json!([n, 3])).collect();
        session.evaluated.push(many);
        let report = render(&session, &[], None, &[], None);
        assert!(report.len() < 400, "{report}");
        assert!(report.contains("1000 inputs"), "{report}");
    }

    #[test]
    fn inputs_written_to_a_file_are_named_by_that_file() {
        let mut session = session(&[]);
        session.evaluated.push(wrap());
        let report = render(&session, &[], None, &[], Some(Path::new("inputs.json")));
        assert!(
            report
                .starts_with("· R.wrap  compare: run ring.py wrap on the 1 inputs in inputs.json,"),
            "{report}"
        );
    }

    #[test]
    fn a_spec_that_imports_a_missing_mathlib_is_refused() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let env = Env::from_pairs([("FORMAL_HOME", dir.path().display().to_string())]);
        let lib = formal_lean::paths::Paths::resolve(&env).package_lib("plausible");
        fs::create_dir_all(&lib).expect("writable");
        fs::write(lib.join("Plausible.olean"), "").expect("writable");
        for import in ["Mathlib", "Mathlib.Tactic.Ring", "Batteries"] {
            let spec = dir.path().join("M.lean");
            fs::write(
                &spec,
                format!("import {import}\n\nnamespace M\ndef p : Prop := (1 : Nat) = 1\nend M\n"),
            )
            .expect("the spec is written");
            let refusal = check(
                &env,
                &super::Paths {
                    spec: &spec,
                    proofs: dir.path(),
                    answers: None,
                    inputs: None,
                },
            )
            .expect_err("Mathlib is not there");
            assert!(refusal.contains("formal setup --mathlib"), "{refusal}");
        }
    }

    mod the_spec_alone {
        use formal_lean::verifier::LeanError;

        use super::*;

        fn said(data: &str, line: u32, output: &str) -> LeanResult {
            LeanResult {
                success: false,
                output: output.to_string(),
                errors: vec![LeanError {
                    severity: "error".to_string(),
                    data: data.to_string(),
                    line: Some(line),
                    col: Some(4),
                    pos: None,
                }],
                ..LeanResult::default()
            }
        }

        fn told(alone: &LeanResult, source: &str, text: &str) -> Option<String> {
            unusable(alone, source, text, Path::new("S.lean"))
        }

        #[test]
        fn a_spec_lean_accepts_is_usable() {
            let alone = LeanResult {
                success: true,
                ..LeanResult::default()
            };
            assert_eq!(told(&alone, "a\n", "a\n"), None);
        }

        #[test]
        fn an_error_is_placed_in_the_file_that_holds_it() {
            let alone = said("boom\n\nnote", 2, "");
            assert_eq!(
                told(&alone, "a\nb\n", "a\nb\n").as_deref(),
                Some("Lean rejected the spec: S.lean:2:4\nboom")
            );
        }

        #[test]
        fn an_error_in_what_formal_adds_to_a_machine_has_no_line() {
            let refusal = told(&said("boom", 9, ""), "a\nb\nrun", "a\nb\n");
            assert_eq!(
                refusal.as_deref(),
                Some("Lean rejected the spec: S.lean\nboom")
            );
        }

        #[test]
        fn an_error_in_a_spec_with_imports_is_not_blamed_on_one_file() {
            let refusal = told(&said("boom", 1, ""), "other\na\n", "import Spec.X\na\n");
            assert_eq!(
                refusal.as_deref(),
                Some("Lean rejected the spec: S.lean or a spec it imports\nboom")
            );
        }

        #[test]
        fn a_crash_is_not_a_rejection() {
            for alone in [
                said(UNAUDITED, 1, "bwrap: no permission"),
                said("timeout", 0, "Lean verification timed out after 40s"),
                LeanResult {
                    output: "Could not run Lean".to_string(),
                    ..LeanResult::default()
                },
            ] {
                let refusal = told(&alone, "a\n", "a\n").expect("it is refused");
                assert_eq!(
                    refusal,
                    format!("could not run Lean on the spec: {}", alone.output)
                );
            }
        }

        #[test]
        fn only_a_proof_lean_reached_shows_that_the_spec_is_usable() {
            assert!(reached_the_proof(&failure("R.p", "")));
            assert!(!reached_the_proof(&Outcome::rejected("R.p", "", "e", "")));
        }
    }

    #[test]
    fn answers_are_read_by_function() {
        assert_eq!(
            parse_answers(r#"{"R.wrap": [1, -2]}"#),
            Ok(vec![("R.wrap".to_string(), vec![json!(1), json!(-2)])])
        );
    }

    #[test]
    fn answers_that_are_not_a_list_are_refused() {
        assert_eq!(
            parse_answers(r#"{"R.wrap": 1}"#),
            Err("the answers for R.wrap are not a list".to_string())
        );
    }

    #[test]
    fn only_work_that_is_not_refuted_looks_for_a_proof() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let written = dir.path().join("p.lean");
        fs::write(&written, "").expect("the proof is written");
        let mut session = session(&["R.p", "R.q", "R.r"]);
        session.verified.insert("R.q".to_string(), String::new());
        session.refuted.push(Refutation {
            id: "R.r".to_string(),
            counterexample: Vec::new(),
            issue: String::new(),
        });
        let layout = vec![
            ("R.p".to_string(), written.clone()),
            ("R.q".to_string(), dir.path().join("q.lean")),
            ("R.r".to_string(), dir.path().join("r.lean")),
        ];
        let files = proof_files(&session, &layout);
        assert_eq!(files.len(), 1);
        assert_eq!(files[0].id, "R.p");
        assert!(files[0].found);
    }

    #[test]
    fn a_difference_names_the_input_and_both_answers() {
        let mut session = session(&[]);
        session.evaluated.push(wrap());
        let comparison = Comparison {
            matched: Vec::new(),
            differed: vec![Difference {
                function: "R.wrap".to_string(),
                input: json!([7, -3]),
                spec: json!(1),
                code: json!(-2),
            }],
        };
        let report = render(&session, &[], Some(&comparison), &[], None);
        assert!(
            report.starts_with("✗ R.wrap  differs from ring.py wrap at [7,-3]: spec 1, code -2"),
            "{report}"
        );
        assert!(!passed(&session, Some(&comparison)));
    }

    #[test]
    fn a_matching_function_passes() {
        let mut session = session(&[]);
        session.evaluated.push(wrap());
        let comparison = Comparison {
            matched: vec!["R.wrap".to_string()],
            differed: Vec::new(),
        };
        assert_eq!(
            render(&session, &[], Some(&comparison), &[], None),
            "✓ R.wrap  matches ring.py wrap\n0 of 0 properties hold, 1 of 1 functions match the code"
        );
        assert!(passed(&session, Some(&comparison)));
    }
}
