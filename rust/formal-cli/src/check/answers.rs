//! The code's answers and the traces, from a file or from a command.

use std::{
    fs,
    path::Path,
};

use formal_core::lean_spec::{
    Evaluated,
    LeanSpec,
};
use formal_lean::run::{
    CodeError,
    Runner,
};
use formal_server::AppState;
use formal_service::session::{
    CompareError,
    Comparison,
    Session,
    Step,
};
use serde_json::Value;

use super::{
    Command,
    Paths,
};

pub(super) fn read_answers(path: &Path) -> Result<Vec<(String, Vec<Value>)>, String> {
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

pub(super) fn read_traces(path: &Path) -> Result<Vec<Vec<Step>>, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    serde_json::from_str(&text).map_err(|e| {
        format!(
            "{}: {e}: expected [[{{\"action\": ..., \"state\": ...}}]]",
            path.display()
        )
    })
}

pub(super) fn compare(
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

pub(super) fn ran_outside(runner: &Runner, run: Option<Command<'_>>) -> String {
    run.filter(|run| !confined(runner, *run))
        .map_or_default(|run| {
            format!(
                "\n! `{}` ran outside the sandbox, with your files and the network.",
                run.command
            )
        })
}

pub(super) fn ask(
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
    let unfinished = session.lean_spec.as_ref();
    let unfinished = unfinished.map_or_default(LeanSpec::unfinished);
    if let Some(held) = unfinished.first() {
        return Err(format!(
            "`{command}` did not run, because {} is {}",
            held.subject, held.said
        ));
    }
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

pub(super) fn write_inputs(session: &Session, file: &Path) -> Result<(), String> {
    fs::write(file, inputs_of(session)).map_err(|e| format!("{}: {e}", file.display()))
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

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
}
