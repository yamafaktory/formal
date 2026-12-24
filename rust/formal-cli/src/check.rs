use std::{
    cmp::Reverse,
    collections::BTreeSet,
    fs,
    path::{
        Path,
        PathBuf,
    },
    process::ExitCode,
};

use formal_core::{
    lean_spec::{
        Advice,
        Evaluated,
        LeanSpec,
        Pair,
        SEEDS,
        Second,
        TRACE_BUDGET,
        declared_theorems,
    },
    lean_text::{
        blank_comments,
        imports,
    },
};
use formal_lean::{
    env::Env,
    logger,
    run::{
        CodeError,
        Runner,
    },
    toolchain::Toolchain,
};
use formal_server::AppState;
use formal_service::{
    cache::ProofCache,
    checker::{
        Checker,
        Outcome,
        Status,
        Verifier,
        same_failure,
    },
    session::{
        CompareError,
        Comparison,
        NoAnswer,
        Origin,
        Partial,
        SecondModel,
        Session,
        Sessions,
        Step,
        Stop,
        TraceCheck,
        TraceError,
        accepted_key,
        check_traces,
        dead_ends,
        refusal,
        rejection,
    },
};
use serde_json::{
    Value,
    json,
};

use crate::{
    DIFFERS,
    FAILED,
    REFUSED,
    approve,
};

struct Proof<'a> {
    id: String,
    path: PathBuf,
    own: bool,
    files: Vec<&'a Beside>,
}

/// A file next to the proofs of a spec, with the theorems it declares.
struct Beside {
    path: PathBuf,
    text: Result<String, String>,
    theorems: Vec<String>,
}

impl Beside {
    fn read(&self) -> Result<&str, String> {
        self.text
            .as_deref()
            .map_err(|e| format!("{}: {e}", self.path.display()))
    }
}

const INLINE_INPUTS: usize = 200;

const LONGEST_TRACE: usize = 200;

const CHOSEN_SHOWN: usize = 5;

#[derive(Clone, Copy)]
pub(crate) struct Command<'a> {
    pub(crate) command: &'a str,
    pub(crate) confined: bool,
}

pub(crate) struct Paths<'a> {
    pub(crate) spec: &'a Path,
    pub(crate) proofs: &'a Path,
    pub(crate) answers: Option<&'a Path>,
    pub(crate) run: Option<Command<'a>>,
    pub(crate) inputs: Option<&'a Path>,
    pub(crate) trace: Option<&'a Path>,
    pub(crate) second: Option<&'a Path>,
}

fn writes_core_files(source: &str) -> bool {
    imports(source).is_empty()
}

pub(crate) fn run(env: &Env, paths: &Paths<'_>) -> ExitCode {
    logger::silence();
    let spec = match approve::load_approved(paths.spec) {
        Ok(Ok(spec)) => spec,
        Ok(Err(report)) => {
            println!("{report}");
            return ExitCode::from(DIFFERS);
        }
        Err(refusal) => {
            eprintln!("formal: {refusal}");
            return ExitCode::from(REFUSED);
        }
    };
    let state = match AppState::resolve(env) {
        Ok(state) => state,
        Err(e) => {
            eprintln!("formal: {e}");
            return ExitCode::from(REFUSED);
        }
    };
    if writes_core_files(&spec.source) {
        state.runner.start_formal_leans();
    }
    let checked = check(env, &state, paths, spec);
    let unconfined = state
        .runner
        .unconfined()
        .map(|reason| format!("\n! {reason}"))
        .unwrap_or_default();
    match checked {
        Ok((report, true)) => {
            println!("{report}{unconfined}");
            ExitCode::SUCCESS
        }
        Ok((report, false)) => {
            println!("{report}{unconfined}");
            ExitCode::from(FAILED)
        }
        Err(refusal) => {
            eprintln!("formal: {refusal}{unconfined}");
            ExitCode::from(REFUSED)
        }
    }
}

fn check(
    env: &Env,
    state: &AppState,
    paths: &Paths<'_>,
    spec: LeanSpec,
) -> Result<(String, bool), String> {
    let path = spec.files[0].clone();
    let second = second_of(&spec, paths.second)?;
    let answers = paths.answers.map(read_answers).transpose()?;
    let recorded = paths.trace.map(read_traces).transpose()?;
    let layout: Vec<(String, PathBuf)> = spec
        .properties
        .iter()
        .map(|id| (id.clone(), spec.proof_path(paths.proofs, id)))
        .collect();
    let source = spec.source.clone();
    let accepted = accepted_key(&spec.key_source());
    let text = fs::read_to_string(&path).map_err(|e| format!("{}: {e}", paths.spec.display()))?;
    let text = blank_comments(&text);
    let session = state
        .sessions
        .open_weighed(&state.runner, &state.cache, spec)
        .map_err(|e| match e {
            CompareError::Rejected(error) => rejection(&error, &source, &text, paths.spec),
            e => e.to_string(),
        })?;
    let mut session = session
        .lock()
        .map_err(|_| "the session lock is poisoned".to_string())?;
    if let Some(second) = &second {
        session.pair(&state.runner, &state.cache, second, &equal(state, second)?);
    }

    if let Some(file) = paths.inputs {
        write_inputs(&session, file)?;
    }
    let answers = match paths.run {
        Some(run) => Some(ask(&state.runner, &session, run)?),
        None => answers,
    };
    let comparison = compare(state, &session, paths, answers)?;
    let traced = recorded
        .map(|recorded| {
            let spec = session
                .lean_spec
                .as_ref()
                .ok_or_else(|| TraceError::NoMachine.to_string())?;
            check_traces(&state.runner, &state.cache, spec, &recorded).map_err(|e| e.to_string())
        })
        .transpose()?;

    let mut beside = proofs_beside(&layout);
    reopen_changed(&mut session, &state.cache, &layout, &beside);
    let mut files = proof_files(&session, &layout, &mut beside);
    let checker = Checker::new(&state.runner, state.table);
    let mut outcomes = submit(&mut session, &checker, &state.cache, &mut files)?;
    session.dead_ends = session
        .lean_spec
        .as_ref()
        .map(|spec| dead_ends(&state.runner, &state.cache, spec, &outcomes))
        .unwrap_or_default();
    let missing: Vec<String> = files
        .iter()
        .filter(|proof| !proof.own)
        .filter(|proof| !session.verified.contains_key(&proof.id))
        .map(|proof| proof.id.clone())
        .collect();
    outcomes.extend(session.prove(&checker, &state.cache, &missing));
    for proof in &files {
        if let Ok(texts) = texts_of(&proof.files) {
            session.keep_files(&state.cache, &proof.id, &texts);
        }
    }
    if !session.work_ids().is_empty() && !outcomes.iter().any(reached_the_proof) {
        let known = outcomes.is_empty()
            && Toolchain::resolve(env).which("lake").is_some()
            && state.cache.load::<Value>(&accepted).is_some();
        if !known {
            let alone = state.runner.verify(&source, None);
            if let Some(refused) = refusal(&alone, &source, &text, paths.spec) {
                return Err(refused);
            }
            state.cache.save(&accepted, &json!({ "accepted": true }));
        }
    }

    let report = render(
        &session,
        &outcomes,
        &comparison,
        traced.as_ref(),
        &files,
        paths.inputs,
    );
    Ok((
        report + &ran_outside(&state.runner, paths.run),
        passed(&session, &comparison)
            && traced.is_none_or(|check| check.allowed.len() == check.total()),
    ))
}

fn reached_the_proof(outcome: &Outcome) -> bool {
    outcome.verified() || outcome.line.is_some()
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

fn read_traces(path: &Path) -> Result<Vec<Vec<Step>>, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    serde_json::from_str(&text).map_err(|e| {
        format!(
            "{}: {e}: expected [[{{\"action\": ..., \"state\": ...}}]]",
            path.display()
        )
    })
}

fn compare(
    state: &AppState,
    session: &Session,
    paths: &Paths<'_>,
    answers: Option<Vec<(String, Vec<Value>)>>,
) -> Result<Comparison, String> {
    session
        .compare(&state.cache, &answers.unwrap_or_default())
        .map_err(|e| match (e, paths.inputs) {
            (e @ CompareError::Count { .. }, Some(file)) => format!(
                "{e}. Run the code on each input in {}, in order.",
                file.display()
            ),
            (e @ CompareError::Count { .. }, None) => format!(
                "{e}. Write the inputs with --inputs <file>, and run the code on each, in order."
            ),
            (e, _) => e.to_string(),
        })
}

fn confined(runner: &Runner, run: Command<'_>) -> bool {
    run.confined && !runner.sandbox().turned_off()
}

fn ran_outside(runner: &Runner, run: Option<Command<'_>>) -> String {
    run.filter(|run| !confined(runner, *run))
        .map(|run| {
            format!(
                "\n! `{}` ran outside the sandbox, with your files and the network.",
                run.command
            )
        })
        .unwrap_or_default()
}

fn ask(
    runner: &Runner,
    session: &Session,
    run: Command<'_>,
) -> Result<Vec<(String, Vec<Value>)>, String> {
    let command = run.command;
    let asked: Vec<&Evaluated> = session
        .evaluated
        .iter()
        .filter(|function| !function.inputs.is_empty())
        .collect();
    if asked.is_empty() {
        return Err(format!(
            "no function of the spec has inputs to compare, so `{command}` did not run"
        ));
    }
    let advice = if confined(runner, run) {
        "\nIn the sandbox, a command reads the current directory and the system, and nothing else \
         of your home directory. It has no network. When it needs more, add --run-unconfined."
    } else {
        ""
    };
    let dir = std::env::current_dir().map_err(|e| e.to_string())?;
    let said = runner
        .run_code(command, &inputs_of(session), &dir, run.confined)
        .map_err(|e| {
            let advice = match e {
                CodeError::Failed { .. } => advice,
                _ => "",
            };
            format!("`{command}` gave no answers: {e}{advice}")
        })?;
    parse_answers(&said.answers)
        .and_then(|answers| {
            for function in asked {
                let (name, wanted) = (&function.function, function.inputs.len());
                let given = answers
                    .iter()
                    .find(|(answered, _)| answered == name)
                    .map_or(0, |(_, answers)| answers.len());
                if given != wanted {
                    return Err(format!(
                        "{given} answers for the {wanted} inputs of {name}. It must print one \
                         answer for each input, in order"
                    ));
                }
            }
            Ok(answers)
        })
        .map_err(|e| {
            let errors = if said.errors.is_empty() {
                String::new()
            } else {
                format!("\n{}", said.errors)
            };
            format!("`{command}` printed no usable answers: {e}{errors}{advice}")
        })
}

fn inputs_of(session: &Session) -> String {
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
    Value::Object(inputs).to_string()
}

fn write_inputs(session: &Session, file: &Path) -> Result<(), String> {
    fs::write(file, inputs_of(session)).map_err(|e| format!("{}: {e}", file.display()))
}

/// Put back to work each property whose proof files are not the ones that gave its proof.
fn reopen_changed(
    session: &mut Session,
    cache: &ProofCache,
    layout: &[(String, PathBuf)],
    beside: &[Beside],
) {
    for (id, path) in layout {
        let files = files_of(id, path, beside);
        let known = files.is_empty()
            || texts_of(&files).is_ok_and(|texts| session.came_from(cache, id, &texts));
        if !known {
            session.reopen(id);
        }
    }
}

/// The file of `id`, or without one each file of `beside` that declares its theorem.
fn files_of<'a>(id: &str, path: &Path, beside: &'a [Beside]) -> Vec<&'a Beside> {
    if let Some(own) = beside.iter().find(|file| file.path == path) {
        return vec![own];
    }
    let theorem = format!("{id}.holds");
    beside
        .iter()
        .filter(|file| file.theorems.contains(&theorem))
        .collect()
}

/// The texts of `files` in the order of their paths.
fn texts_of<'a>(files: &[&'a Beside]) -> Result<Vec<&'a str>, String> {
    let mut files = files.to_vec();
    files.sort_by_key(|file| &file.path);
    files.into_iter().map(Beside::read).collect()
}

fn proof_files<'a>(
    session: &Session,
    layout: &[(String, PathBuf)],
    beside: &'a mut [Beside],
) -> Vec<Proof<'a>> {
    let work = session.work_ids();
    let mut proofs: Vec<Proof> = layout
        .iter()
        .filter(|(id, _)| work.contains(&id.as_str()))
        .filter(|(id, _)| session.refuted.iter().all(|refuted| refuted.id != *id))
        .map(|(id, path)| Proof {
            id: id.clone(),
            path: path.clone(),
            own: beside.iter().any(|file| file.path == *path),
            files: Vec::new(),
        })
        .collect();
    let theorems: Vec<String> = proofs
        .iter()
        .map(|proof| format!("{}.holds", proof.id))
        .collect();
    beside.sort_by_key(|file| {
        Reverse(
            file.theorems
                .iter()
                .filter(|name| theorems.contains(name))
                .count(),
        )
    });
    let beside: &'a [Beside] = beside;
    for proof in &mut proofs {
        proof.files = files_of(&proof.id, &proof.path, beside);
        if let Some(file) = proof.files.first() {
            proof.path.clone_from(&file.path);
        }
    }
    proofs
}

/// Check each proof that has a file. A property that takes the file of another one tries the
/// next file that declares its theorem, until one holds.
fn submit<V: Verifier>(
    session: &mut Session,
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    files: &mut [Proof<'_>],
) -> Result<Vec<Outcome>, String> {
    let mut outcomes: Vec<Outcome> = Vec::new();
    let mut round: Vec<&mut Proof<'_>> = files
        .iter_mut()
        .filter(|proof| !proof.files.is_empty())
        .collect();
    let mut turn = 0;
    while !round.is_empty() {
        let submitted: Vec<(String, String)> = round
            .iter()
            .map(|proof| {
                proof.files[turn]
                    .read()
                    .map(|lean| (proof.id.clone(), lean.to_string()))
            })
            .collect::<Result<_, _>>()?;
        outcomes.retain(|outcome| submitted.iter().all(|(id, _)| *id != outcome.id));
        outcomes.extend(
            session
                .check(checker, cache, &submitted)
                .map_err(|e| e.to_string())?,
        );
        turn += 1;
        round.retain_mut(|proof| {
            let next = proof
                .files
                .get(turn)
                .filter(|_| !session.verified.contains_key(&proof.id));
            next.is_some_and(|next| {
                proof.path.clone_from(&next.path);
                true
            })
        });
    }
    Ok(outcomes)
}

/// Each Lean file in the directories of `layout`, by name.
fn proofs_beside(layout: &[(String, PathBuf)]) -> Vec<Beside> {
    let directories: BTreeSet<&Path> = layout
        .iter()
        .filter_map(|(_, path)| path.parent())
        .collect();
    let files: BTreeSet<PathBuf> = directories
        .into_iter()
        .filter_map(|directory| fs::read_dir(directory).ok())
        .flatten()
        .filter_map(|entry| Some(entry.ok()?.path()))
        .filter(|path| {
            path.is_file()
                && path
                    .extension()
                    .is_some_and(|extension| extension == "lean")
        })
        .collect();
    files
        .into_iter()
        .map(|path| {
            let text = fs::read_to_string(&path).map_err(|e| e.to_string());
            Beside {
                theorems: text.as_deref().map(declared_theorems).unwrap_or_default(),
                path,
                text,
            }
        })
        .collect()
}

fn passed(session: &Session, comparison: &Comparison) -> bool {
    let compared = session.evaluated.iter().all(|function| {
        comparison.matched.contains(&function.function)
            || comparison.kept.contains(&function.function)
    });
    session.complete() && compared
}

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

fn render(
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

fn second_of(spec: &LeanSpec, second: Option<&Path>) -> Result<Option<Second>, String> {
    second
        .map(|second| {
            spec.second(&approve::load(second)?)
                .map_err(|e| e.to_string())
        })
        .transpose()
}

fn equal(state: &AppState, second: &Second) -> Result<Vec<String>, String> {
    let joint = Sessions::default()
        .open_spec(&state.runner, &state.cache, second.spec.clone())
        .map_err(|e| format!("the two models do not compose: {e}"))?;
    let mut joint = joint
        .lock()
        .map_err(|_| "the session lock is poisoned".to_string())?;
    let open: Vec<String> = joint
        .work_ids()
        .into_iter()
        .filter(|id| joint.refuted.iter().all(|refuted| refuted.id != *id))
        .map(String::from)
        .collect();
    joint.prove(
        &Checker::new(&state.runner, state.table),
        &state.cache,
        &open,
    );
    Ok(joint.cached_ids().into_iter().map(String::from).collect())
}

fn chosen(partial: &Partial) -> String {
    let shown = partial
        .chosen
        .iter()
        .take(CHOSEN_SHOWN)
        .map(|(step, action)| format!("step {step} {action}"));
    let more = partial.chosen.len().saturating_sub(CHOSEN_SHOWN);
    shown
        .chain((more > 0).then(|| format!("and {more} more")))
        .collect::<Vec<_>>()
        .join(", ")
}

fn named(field: &str) -> &str {
    if field.is_empty() { "the state" } else { field }
}

fn left_out(partial: &Partial) -> String {
    let states = partial.steps - partial.stateless;
    let stateless = (partial.stateless > 0).then(|| {
        format!(
            "the state of {} of {} steps",
            partial.stateless, partial.steps
        )
    });
    let fields = partial
        .left_out
        .iter()
        .map(|(field, count)| format!("{} in {count} of {states} states", named(field)));
    let functions = partial
        .functions
        .iter()
        .map(|function| format!("{} at unrecorded arguments", named(function)));
    stateless
        .into_iter()
        .chain(fields)
        .chain(functions)
        .collect::<Vec<_>>()
        .join(", ")
}

fn traced_lines(check: &TraceCheck) -> Vec<String> {
    let mut lines: Vec<(usize, String)> = check
        .allowed
        .iter()
        .map(|&trace| {
            let left_out = check
                .partial
                .iter()
                .find(|partial| partial.trace == trace)
                .map(|partial| {
                    [
                        ("not compared", left_out(partial)),
                        ("one explanation", chosen(partial)),
                    ]
                    .into_iter()
                    .filter(|(_, said)| !said.is_empty())
                    .map(|(kind, said)| format!("\n  {kind}: {said}"))
                    .collect::<Vec<_>>()
                    .concat()
                })
                .unwrap_or_default();
            (
                trace,
                format!("✓ trace {trace}  allowed by the spec{left_out}"),
            )
        })
        .chain(check.departed.iter().map(|departure| {
            (
                departure.trace,
                format!(
                    "✗ trace {}  departs at step {}, {}{}: spec {}, trace {}",
                    departure.trace,
                    departure.step,
                    if departure.searched {
                        "and no choice for the steps without an action fits. After "
                    } else {
                        ""
                    },
                    departure.action,
                    departure.spec,
                    departure.recorded
                ),
            )
        }))
        .collect();
    lines.extend(check.unrecorded.iter().map(|&trace| {
        (
            trace,
            format!("✗ trace {trace}  records no value of any state, so nothing was compared"),
        )
    }));
    lines.extend(check.unsettled.iter().map(|&(trace, step)| {
        (
            trace,
            format!(
                "✗ trace {trace}  not settled: the log can mean too many things. formal took \
                 {TRACE_BUDGET} steps of the spec by step {step}. Record more of the state, or \
                 more actions"
            ),
        )
    }));
    lines.sort_by_key(|(trace, _)| *trace);
    lines.into_iter().map(|(_, line)| line).collect()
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
    files: &'a [Proof],
    id: &str,
    printed: &mut Vec<(&'a Path, &'a Outcome)>,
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

fn compared(
    session: &Session,
    comparison: &Comparison,
    inputs: Option<&Path>,
    lines: &mut Vec<String>,
) {
    let code = session
        .lean_spec
        .as_ref()
        .map(|spec| spec.code_advice(&session.evaluated))
        .unwrap_or_default();
    for function in &session.evaluated {
        let name = &function.function;
        let differed = comparison.differed.iter().find(|d| d.function == *name);
        let matched = comparison.matched.contains(name);
        let kept = comparison.kept.contains(name);
        if let Some(difference) = differed {
            lines.push(format!(
                "✗ {name}  differs from {} at {}: spec {}, code {}",
                function.code, difference.input, difference.spec, difference.code
            ));
        } else if matched {
            lines.push(format!("✓ {name}  matches {}", function.code));
        } else if kept {
            lines.push(format!(
                "✓ {name}  matches {}, as at the last match of the same spec and code",
                function.code
            ));
        } else if function.inputs.is_empty() {
            lines.push(format!(
                "✗ {name}  not compared with {}: no input is left. Add one to \
                 {name}.inputs that {name}.valid accepts, if the spec defines it",
                function.code
            ));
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
        advise(&code, name, lines);
        if function.left_out > 0 {
            lines.push(format!(
                "  formal read the first {SEEDS} of the {} numbers of {name}.valid: list in \
                 {name}.inputs any other bound that matters",
                SEEDS + function.left_out as usize
            ));
        }
        if let Some(refused) = &function.refused {
            let mut example: String = refused.example.to_string();
            if let Some((end, _)) = example.char_indices().nth(INLINE_INPUTS) {
                example.truncate(end);
                example.push('…');
            }
            lines.push(format!(
                "  {name}.valid leaves out {} of {} inputs, such as {example}: does the code refuse them?",
                refused.count, refused.drawn
            ));
        }
        if !function.unseeded.is_empty() {
            lines.push(format!(
                "  formal draws few values of {}: list in {name}.inputs the values that matter",
                function.unseeded.join(", ")
            ));
        }
        let paired = session.paired.iter().find(|(pair, _)| pair.first == *name);
        if let Some((pair, found)) = paired {
            lines.push(format!("  {}", second_line(pair, found, matched || kept)));
        }
        advise(&session.lints, name, lines);
        advise(&session.too_few, name, lines);
        if paired.is_none() && session.too_few.iter().any(|advice| advice.subject == *name) {
            lines.push(
                "  a second model, written from the code alone, can find such inputs: ask the \
                 user, then use --second"
                    .to_string(),
            );
        }
    }
}

fn second_line(pair: &Pair, found: &SecondModel, matched: bool) -> String {
    let second = &pair.second;
    let apart = match found {
        SecondModel::Proved => {
            return format!("{second} answers the same on every input: Lean proves it");
        }
        SecondModel::Unanswered => {
            return format!("the search for an input where {second} answers apart gave no answer");
        }
        SecondModel::Searched(apart) => apart,
    };
    let Some((input, first, other)) = apart.apart.first() else {
        return format!(
            "{second} answers the same on {} inputs, and Lean does not prove it on all",
            apart.tried
        );
    };
    let count = apart.apart.len();
    let decided = if matched {
        format!("the code answers {first} too, so {second} is wrong there")
    } else {
        "the code's answer says which one is wrong".to_string()
    };
    format!(
        "{second} answers {other} at {input}, where this spec answers {first} ({count} of {} \
         inputs answer apart): {decided}",
        apart.tried
    )
}

fn advise(advice: &[Advice], subject: &str, lines: &mut Vec<String>) {
    lines.extend(
        advice
            .iter()
            .filter(|advice| advice.subject == subject)
            .map(|advice| format!("  {}", advice.said)),
    );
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
    if !session.refuted.is_empty() {
        parts.push(format!("{} refuted", session.refuted.len()));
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
    use std::{
        collections::HashMap,
        time::Instant,
    };

    use formal_core::{
        lean_spec::{
            Apart,
            Bound,
            Difference,
            Evaluated,
            Pair,
            Refused,
            Refutation,
        },
        property::PropertySpec,
    };
    use formal_service::session::{
        DeadEnd,
        Departure,
        Idle,
        Native,
        NoAnswer,
        Reached,
        Stopped,
        Unsearched,
    };

    use super::*;

    #[test]
    fn the_leans_for_formal_files_start_only_for_a_spec_without_imports() {
        assert!(writes_core_files("namespace Demo\ndef p : Prop := True\n"));
        for header in [
            "import Mathlib",
            "import Mathlib.Tactic",
            "import Std.Data.HashSet",
        ] {
            assert!(
                !writes_core_files(&format!("{header}\nnamespace Demo\n")),
                "{header}"
            );
        }
    }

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
            vacuous: Vec::new(),
            unsearched: Vec::new(),
            bounded: Vec::new(),
            not_inductive: Vec::new(),
            inductive_together: Vec::new(),
            idle: Vec::new(),
            reached: Vec::new(),
            unreached: Vec::new(),
            stopped: Vec::new(),
            dead_ends: Vec::new(),
            symbolic: Vec::new(),
            learned: Vec::new(),
            too_few: Vec::new(),
            too_weak: Vec::new(),
            lints: Vec::new(),
            paired: Vec::new(),
        }
    }

    fn file(id: &str, own: bool) -> Proof<'static> {
        let path = PathBuf::from(format!("proofs/R/{}.lean", id.trim_start_matches("R.")));
        Proof {
            id: id.to_string(),
            path: path.clone(),
            own,
            files: Vec::new(),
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
            same: None,
            left_out: 0,
            unseeded: Vec::new(),
            refused: None,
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
    fn a_function_without_answers_asks_for_them_and_fails_the_run() {
        let mut session = session(&[]);
        session.evaluated.push(wrap());
        let report = render(&session, &[], &Comparison::default(), None, &[], None);
        assert!(
            report.starts_with("· R.wrap  compare: run ring.py wrap on [[7,-3]], then pass --answers <file> holding {\"R.wrap\": [answers]}"),
            "{report}"
        );
        assert!(!passed(&session, &Comparison::default()));
    }

    #[test]
    fn each_trace_is_listed_in_order_with_its_departure() {
        let session = session(&[]);
        let check = TraceCheck {
            allowed: vec![0, 2],
            partial: Vec::new(),
            unrecorded: Vec::new(),
            unsettled: Vec::new(),
            departed: vec![Departure {
                trace: 1,
                step: 3,
                action: json!("inc"),
                searched: false,
                spec: json!({ "count": 4 }),
                recorded: json!({ "count": 5 }),
            }],
        };
        let report = render(
            &session,
            &[],
            &Comparison::default(),
            Some(&check),
            &[],
            None,
        );
        assert_eq!(
            report,
            "✓ trace 0  allowed by the spec\n\
             ✗ trace 1  departs at step 3, \"inc\": spec {\"count\":4}, trace {\"count\":5}\n\
             ✓ trace 2  allowed by the spec\n\
             0 of 0 properties hold, 2 of 3 traces allowed"
        );
    }

    #[test]
    fn a_trace_names_the_actions_formal_chose_and_the_ones_it_could_not() {
        let check = TraceCheck {
            allowed: vec![0],
            partial: vec![Partial {
                steps: 7,
                chosen: (0..7).map(|step| (step, json!("inc"))).collect(),
                ..Partial::default()
            }],
            departed: vec![Departure {
                trace: 1,
                step: 1,
                action: json!("reset"),
                searched: true,
                spec: json!(0),
                recorded: json!(4),
            }],
            unrecorded: vec![2],
            unsettled: vec![(3, 11)],
        };
        assert_eq!(
            traced_lines(&check).join("\n"),
            "✓ trace 0  allowed by the spec\n  one explanation: step 0 \"inc\", step 1 \"inc\", \
             step 2 \"inc\", step 3 \"inc\", step 4 \"inc\", and 2 more\n\
             ✗ trace 1  departs at step 1, and no choice for the steps without an action fits. \
             After \"reset\": spec 0, trace 4\n\
             ✗ trace 2  records no value of any state, so nothing was compared\n\
             ✗ trace 3  not settled: the log can mean too many things. formal took 100000 steps \
             of the spec by step 11. Record more of the state, or more actions"
        );
    }

    #[test]
    fn many_inputs_are_counted_rather_than_printed() {
        let mut session = session(&[]);
        let mut many = wrap();
        many.inputs = (0..1000).map(|n| json!([n, 3])).collect();
        session.evaluated.push(many);
        let report = render(&session, &[], &Comparison::default(), None, &[], None);
        assert!(report.len() < 400, "{report}");
        assert!(report.contains("1000 inputs"), "{report}");
    }

    #[test]
    fn inputs_written_to_a_file_are_named_by_that_file() {
        let mut session = session(&[]);
        session.evaluated.push(wrap());
        let report = render(
            &session,
            &[],
            &Comparison::default(),
            None,
            &[],
            Some(Path::new("inputs.json")),
        );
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
                &AppState::resolve(&env).expect("the configuration resolves"),
                &super::Paths {
                    spec: &spec,
                    proofs: dir.path(),
                    answers: None,
                    run: None,
                    inputs: None,
                    trace: None,
                    second: None,
                },
                approve::load(&spec).expect("the spec loads"),
            )
            .expect_err("Mathlib is not there");
            assert!(refusal.contains("formal setup --mathlib"), "{refusal}");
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
    fn a_property_without_a_file_takes_the_file_that_declares_its_theorem() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let shared = dir.path().join("invariant.lean");
        fs::write(
            &shared,
            "namespace R\ntheorem p.holds : p := trivial\ntheorem q.holds : q := trivial\nend R\n\
             -- theorem R.r.holds : R.r\n",
        )
        .expect("written");
        let own = dir.path().join("q.lean");
        fs::write(&own, "theorem R.q.holds : R.q := trivial\n").expect("written");
        let layout = ["p", "q", "r"]
            .map(|name| (format!("R.{name}"), dir.path().join(format!("{name}.lean"))));
        let mut beside = proofs_beside(&layout);
        let files = proof_files(&session(&["R.p", "R.q", "R.r"]), &layout, &mut beside);
        let found: Vec<(&Path, bool)> = files
            .iter()
            .map(|file| (file.path.as_path(), !file.files.is_empty()))
            .collect();
        assert_eq!(
            found,
            [
                (shared.as_path(), true),
                (own.as_path(), true),
                (dir.path().join("r.lean").as_path(), false)
            ]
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
        let mut beside = proofs_beside(&layout);
        let files = proof_files(&session, &layout, &mut beside);
        assert_eq!(files.len(), 1);
        assert_eq!(files[0].id, "R.p");
        assert!(files[0].own);
    }

    #[test]
    fn a_function_with_no_input_says_so_and_does_not_pass() {
        let mut session = session(&[]);
        session.evaluated.push(Evaluated {
            inputs: Vec::new(),
            answers: Vec::new(),
            ..wrap()
        });
        let comparison = Comparison::default();
        let report = render(&session, &[], &comparison, None, &[], None);
        assert!(
            report.starts_with(
                "✗ R.wrap  not compared with ring.py wrap: no input is left. Add one to \
                 R.wrap.inputs that R.wrap.valid accepts, if the spec defines it\n0 of"
            ),
            "{report}"
        );
        assert!(!passed(&session, &comparison));
    }

    #[test]
    fn types_with_few_drawn_values_are_named_under_the_function() {
        let mut session = session(&[]);
        session.evaluated.push(Evaluated {
            unseeded: vec!["R.Vec".to_string(), "R.Held".to_string()],
            ..wrap()
        });
        let report = render(&session, &[], &Comparison::default(), None, &[], None);
        assert!(
            report.contains(
                "\n  formal draws few values of R.Vec, R.Held: list in R.wrap.inputs the \
                 values that matter\n"
            ),
            "{report}"
        );
    }

    #[test]
    fn inputs_that_valid_refuses_are_counted_under_the_function() {
        for (example, said) in [
            (json!([500, 1]), "[500,1]".to_string()),
            (json!("é".repeat(300)), format!("\"{}…", "é".repeat(199))),
        ] {
            let mut session = session(&[]);
            session.evaluated.push(Evaluated {
                refused: Some(Refused {
                    count: 38,
                    drawn: 48,
                    example,
                }),
                ..wrap()
            });
            let report = render(&session, &[], &Comparison::default(), None, &[], None);
            assert!(
                report.contains(&format!(
                    "\n  R.wrap.valid leaves out 38 of 48 inputs, such as {said}: does the code refuse them?\n"
                )),
                "{report}"
            );
        }
    }

    #[test]
    fn numbers_of_valid_that_seed_no_input_are_counted_under_the_function() {
        let mut session = session(&[]);
        session.evaluated.push(Evaluated {
            left_out: 2,
            ..wrap()
        });
        let report = render(&session, &[], &Comparison::default(), None, &[], None);
        assert!(
            report.contains(
                "\n  formal read the first 16 of the 18 numbers of R.wrap.valid: list in \
                 R.wrap.inputs any other bound that matters\n"
            ),
            "{report}"
        );
    }

    #[test]
    fn a_difference_names_the_input_and_both_answers() {
        let mut session = session(&[]);
        session.evaluated.push(wrap());
        let comparison = Comparison {
            uncompared: Vec::new(),
            kept: Vec::new(),
            matched: Vec::new(),
            differed: vec![Difference {
                function: "R.wrap".to_string(),
                input: json!([7, -3]),
                spec: json!(1),
                code: json!(-2),
            }],
        };
        let report = render(&session, &[], &comparison, None, &[], None);
        assert!(
            report.starts_with("✗ R.wrap  differs from ring.py wrap at [7,-3]: spec 1, code -2"),
            "{report}"
        );
        assert!(!passed(&session, &comparison));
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

    #[test]
    fn a_matching_function_passes() {
        let mut session = session(&[]);
        session.evaluated.push(wrap());
        let comparison = Comparison {
            uncompared: Vec::new(),
            kept: Vec::new(),
            matched: vec!["R.wrap".to_string()],
            differed: Vec::new(),
        };
        assert_eq!(
            render(&session, &[], &comparison, None, &[], None),
            "✓ R.wrap  matches ring.py wrap\n0 of 0 properties hold, 1 of 1 functions match the code"
        );
        assert!(passed(&session, &comparison));
    }

    #[test]
    fn a_second_model_says_whether_lean_proves_it_equal_or_where_it_answers_apart() {
        let pair = Pair {
            first: "Small.small".to_string(),
            second: "Other.small".to_string(),
            id: "FormalSecond.small".to_string(),
        };
        let searched = |apart| SecondModel::Searched(Apart { apart, tried: 1029 });
        let at_60 = (json!(60), json!(false), json!(true));
        let lines = [
            second_line(&pair, &SecondModel::Proved, true),
            second_line(&pair, &searched(Vec::new()), true),
            second_line(&pair, &SecondModel::Unanswered, true),
            second_line(&pair, &searched(vec![at_60.clone()]), true),
            second_line(&pair, &searched(vec![at_60.clone(), at_60]), false),
        ];
        assert_eq!(
            lines,
            [
                "Other.small answers the same on every input: Lean proves it",
                "Other.small answers the same on 1029 inputs, and Lean does not prove it on all",
                "the search for an input where Other.small answers apart gave no answer",
                "Other.small answers true at 60, where this spec answers false (1 of 1029 inputs \
                 answer apart): the code answers false too, so Other.small is wrong there",
                "Other.small answers true at 60, where this spec answers false (2 of 1029 inputs \
                 answer apart): the code's answer says which one is wrong",
            ]
        );
    }

    #[test]
    fn a_match_kept_from_before_counts_and_says_so() {
        let mut session = session(&[]);
        session.evaluated = vec![wrap()];
        let comparison = Comparison {
            uncompared: Vec::new(),
            kept: vec!["R.wrap".to_string()],
            ..Comparison::default()
        };
        assert_eq!(
            render(&session, &[], &comparison, None, &[], None),
            "✓ R.wrap  matches ring.py wrap, as at the last match of the same spec and code\n0 of 0 properties hold, 1 of 1 functions match the code"
        );
        assert!(passed(&session, &comparison));
    }

    #[test]
    fn only_a_proof_lean_reached_shows_that_the_spec_is_usable() {
        assert!(reached_the_proof(&failure("R.p", "")));
        assert!(!reached_the_proof(&Outcome::rejected("R.p", "", "e", "")));
    }
}
