//! The command `formal check`.

mod answers;
mod functions;
mod proofs;
mod report;
mod second;
#[cfg(test)]
mod testing;
mod traces;

use std::{
    fs,
    path::{
        Path,
        PathBuf,
    },
    process::ExitCode,
};

use answers::{
    ask,
    compare,
    ran_outside,
    read_answers,
    read_traces,
    write_inputs,
};
use formal_core::{
    lean_spec::LeanSpec,
    lean_text::{
        blank_comments,
        imports,
    },
};
use formal_lean::{
    env::Env,
    logger,
    toolchain::Toolchain,
};
use formal_server::AppState;
use formal_service::{
    checker::{
        Checker,
        Outcome,
    },
    session::{
        CompareError,
        Comparison,
        Session,
        TraceError,
        accepted_key,
        check_traces,
        dead_ends,
        refusal,
        rejection,
    },
};
use proofs::{
    proof_files,
    proofs_beside,
    reopen_changed,
    submit,
    texts_of,
};
use report::render;
use second::{
    equal,
    second_of,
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
    let mut warnings = String::new();
    let unconfined = state.runner.unconfined().map(str::to_string);
    for warning in unconfined.into_iter().chain(state.runner.undecided()) {
        warnings.push_str("\n! ");
        warnings.push_str(&warning);
    }
    match checked {
        Ok((report, true)) => {
            println!("{report}{warnings}");
            ExitCode::SUCCESS
        }
        Ok((report, false)) => {
            println!("{report}{warnings}");
            ExitCode::from(FAILED)
        }
        Err(refusal) => {
            eprintln!("formal: {refusal}{warnings}");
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
        .map_or_default(|spec| dead_ends(&state.runner, &state.cache, spec, &outcomes));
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

fn passed(session: &Session, comparison: &Comparison) -> bool {
    let compared = session.evaluated.iter().all(|function| {
        comparison.matched.contains(&function.function)
            || comparison.kept.contains(&function.function)
    });
    session.complete() && compared
}

#[cfg(test)]
mod tests {
    use super::{
        testing::failure,
        *,
    };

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
    fn only_a_proof_lean_reached_shows_that_the_spec_is_usable() {
        assert!(reached_the_proof(&failure("R.p", "")));
        assert!(!reached_the_proof(&Outcome::rejected("R.p", "", "e", "")));
    }
}
