use std::{
    fs,
    path::Path,
    process::ExitCode,
};

use formal_lean::{
    env::Env,
    logger,
};
use formal_server::AppState;
use formal_service::draft::{
    Draft,
    draft,
};

use crate::{
    FAILED,
    REFUSED,
    approve,
};

const SHOWN_FOR_EACH: usize = 3;

pub(crate) fn run(env: &Env, spec: &Path, file: &Path) -> ExitCode {
    logger::silence();
    let answered = approve::load(spec).and_then(|loaded| {
        let proof = fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
        let state = AppState::resolve(env).map_err(|e| e.to_string())?;
        let found = draft(&state.runner, state.table, &loaded, &proof)
            .map_err(|refused| format!("{}: {refused}", file.display()))?;
        let unconfined = state
            .runner
            .unconfined()
            .map(|reason| format!("\n! {reason}"))
            .unwrap_or_default();
        Ok((found, unconfined))
    });
    match answered {
        Ok((found, unconfined)) => {
            println!("{}{unconfined}", render(&found, spec, file));
            if found.broken.is_empty() && found.open.is_empty() {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(FAILED)
            }
        }
        Err(refusal) => {
            eprintln!("formal: {refusal}");
            ExitCode::from(REFUSED)
        }
    }
}

fn render(found: &Draft, spec: &Path, file: &Path) -> String {
    let mut lines = Vec::new();
    let mut hints: Vec<&str> = Vec::new();
    let mut names: Vec<Option<&str>> = Vec::new();
    for broken in &found.broken {
        let name = broken.name.as_deref();
        let earlier = names.iter().filter(|other| **other == name).count();
        names.push(name);
        if earlier >= SHOWN_FOR_EACH {
            continue;
        }
        let place = match (broken.line, broken.col) {
            (Some(line), Some(col)) => format!("{}:{line}:{col}", file.display()),
            _ => file.display().to_string(),
        };
        lines.push(match name {
            Some(name) => format!("✗ {name}  {place}"),
            None => format!("✗ {place}"),
        });
        lines.extend(broken.error.lines().map(|line| format!("    {line}")));
        if !broken.hint.is_empty() && !hints.contains(&broken.hint.as_str()) {
            hints.push(&broken.hint);
            lines.push(format!("  hint: {}", broken.hint.replace('\n', "\n    ")));
        }
        let all = found
            .broken
            .iter()
            .filter(|other| other.name.as_deref() == name)
            .count();
        if earlier + 1 == SHOWN_FOR_EACH && all > SHOWN_FOR_EACH {
            lines.push(format!("  and {} more errors here", all - SHOWN_FOR_EACH));
        }
    }
    lines.extend(
        found
            .open
            .iter()
            .map(|(name, line)| format!("· {name}  {}:{line} uses sorry", file.display())),
    );
    names.sort_unstable();
    names.dedup();
    let theorems = found.theorems;
    lines.push(if names.is_empty() && found.open.is_empty() {
        format!(
            "Lean accepts the draft of {theorems} theorems. Only `formal check {}` verifies a property.",
            spec.display()
        )
    } else {
        format!(
            "{} of {theorems} theorems to fix, {} open",
            names.len(),
            found.open.len()
        )
    });
    lines.join("\n")
}

#[cfg(test)]
mod tests {
    use formal_service::draft::Broken;

    use super::*;

    fn broken(name: &str, line: u32, error: &str) -> Broken {
        Broken {
            name: Some(name.to_string()),
            line: Some(line),
            col: Some(2),
            error: error.to_string(),
            hint: "swap".to_string(),
        }
    }

    fn shown(found: &Draft) -> String {
        render(found, Path::new("S.lean"), Path::new("a.lean"))
    }

    #[test]
    fn each_theorem_is_named_and_a_hint_comes_once() {
        let found = Draft {
            theorems: 5,
            broken: vec![broken("S.a", 3, "one\ntwo"), broken("S.b", 9, "three")],
            open: vec![("S.c".to_string(), 12)],
        };
        assert_eq!(
            shown(&found),
            "✗ S.a  a.lean:3:2\n    one\n    two\n  hint: swap\n✗ S.b  a.lean:9:2\n    three\n\
             · S.c  a.lean:12 uses sorry\n2 of 5 theorems to fix, 1 open"
        );
    }

    #[test]
    fn a_theorem_with_many_errors_shows_the_first_ones_and_counts_the_rest() {
        let found = Draft {
            theorems: 1,
            broken: (1..=5)
                .map(|line| broken("S.a", line, &format!("e{line}")))
                .collect(),
            open: Vec::new(),
        };
        let shown = shown(&found);
        assert!(
            shown.contains("    e3\n  and 2 more errors here\n1 of 1"),
            "{shown}"
        );
        assert!(!shown.contains("e4"), "{shown}");
    }

    #[test]
    fn a_draft_without_an_error_says_that_it_verifies_nothing() {
        let found = Draft {
            theorems: 4,
            ..Draft::default()
        };
        assert_eq!(
            shown(&found),
            "Lean accepts the draft of 4 theorems. Only `formal check S.lean` verifies a property."
        );
    }
}
