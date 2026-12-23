use std::{
    collections::BTreeSet,
    fs,
    path::Path,
    process::ExitCode,
};

use formal_core::lean_text::blank_comments;
use formal_lean::{
    env::Env,
    logger,
};
use formal_server::AppState;
use formal_service::{
    draft::{
        Draft,
        Undrafted,
        draft,
    },
    session::rejection,
};

use crate::{
    DIFFERS,
    FAILED,
    REFUSED,
    approve,
};

const SHOWN_FOR_EACH: usize = 3;

pub(crate) fn run(env: &Env, spec: &Path, file: &Path) -> ExitCode {
    logger::silence();
    match drafted(env, spec, file) {
        Ok(Ok((report, clean))) => {
            println!("{report}");
            if clean {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(FAILED)
            }
        }
        Ok(Err(drift)) => {
            println!("{drift}");
            ExitCode::from(DIFFERS)
        }
        Err(refusal) => {
            eprintln!("formal: {refusal}");
            ExitCode::from(REFUSED)
        }
    }
}

fn drafted(env: &Env, spec: &Path, file: &Path) -> Result<Result<(String, bool), String>, String> {
    let loaded = match approve::load_approved(spec)? {
        Ok(loaded) => loaded,
        Err(drift) => return Ok(Err(drift)),
    };
    let proof = fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let state = AppState::resolve(env).map_err(|e| e.to_string())?;
    let found = match draft(&state.runner, state.table, &loaded, &proof) {
        Ok(found) => found,
        Err(Undrafted::Unanswered(why)) => return Err(format!("{}: {why}", file.display())),
        Err(Undrafted::Spec(error)) => {
            let text = fs::read_to_string(&loaded.files[0])
                .map_err(|e| format!("{}: {e}", spec.display()))?;
            return Err(rejection(
                &error,
                &loaded.source,
                &blank_comments(&text),
                spec,
            ));
        }
    };
    let unconfined = state
        .runner
        .unconfined()
        .map(|reason| format!("\n! {reason}"))
        .unwrap_or_default();
    Ok(Ok((
        render(&found, spec, file) + &unconfined,
        found.broken.is_empty() && found.open.is_empty(),
    )))
}

fn render(found: &Draft, spec: &Path, file: &Path) -> String {
    let mut lines = Vec::new();
    let mut hints: Vec<&str> = Vec::new();
    let mut names: Vec<Option<&str>> = Vec::new();
    for broken in &found.broken {
        let name = broken.name.as_deref();
        let earlier = names.iter().filter(|other| **other == name).count();
        names.push(name);
        if name.is_some() && earlier >= SHOWN_FOR_EACH {
            continue;
        }
        let place = match (broken.line, broken.col) {
            (Some(line), Some(col)) => format!("{}:{line}:{col}", file.display()),
            _ => file.display().to_string(),
        };
        lines.push(format!("✗ {}{place}", named(name)));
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
        if name.is_some() && earlier + 1 == SHOWN_FOR_EACH && all > SHOWN_FOR_EACH {
            lines.push(format!("  and {} more errors here", all - SHOWN_FOR_EACH));
        }
    }
    lines.extend(found.open.iter().map(|open| {
        let why = if open.axiom {
            "is an axiom"
        } else {
            "uses sorry"
        };
        format!(
            "· {}{}:{} {why}",
            named(open.name.as_deref()),
            file.display(),
            open.line
        )
    }));
    let unnamed = names.iter().filter(|name| name.is_none()).count();
    let distinct = names.iter().flatten().collect::<BTreeSet<_>>().len();
    let rejected = distinct + unnamed;
    lines.push(if rejected == 0 && found.open.is_empty() {
        format!(
            "Lean accepts the draft. Only `formal check {}` verifies a property.",
            spec.display()
        )
    } else {
        let noun = if rejected == 1 {
            "declaration"
        } else {
            "declarations"
        };
        format!("{rejected} {noun} to fix, {} open", found.open.len())
    });
    lines.join("\n")
}

fn named(name: Option<&str>) -> String {
    name.map(|name| format!("{name}  ")).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use formal_service::draft::{
        Broken,
        Open,
    };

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
            broken: vec![broken("S.a", 3, "one\ntwo"), broken("S.b", 9, "three")],
            open: vec![Open {
                name: Some("S.c".to_string()),
                line: 12,
                axiom: false,
            }],
        };
        assert_eq!(
            shown(&found),
            "✗ S.a  a.lean:3:2\n    one\n    two\n  hint: swap\n✗ S.b  a.lean:9:2\n    three\n\
             · S.c  a.lean:12 uses sorry\n2 declarations to fix, 1 open"
        );
    }

    #[test]
    fn a_theorem_with_many_errors_shows_the_first_ones_and_counts_the_rest() {
        let found = Draft {
            broken: (1..=5)
                .map(|line| broken("S.a", line, &format!("e{line}")))
                .collect(),
            open: Vec::new(),
        };
        let shown = shown(&found);
        assert!(
            shown.contains("    e3\n  and 2 more errors here\n1 declaration to fix"),
            "{shown}"
        );
        assert!(!shown.contains("e4"), "{shown}");
    }

    #[test]
    fn a_draft_without_an_error_says_that_it_verifies_nothing() {
        assert_eq!(
            shown(&Draft::default()),
            "Lean accepts the draft. Only `formal check S.lean` verifies a property."
        );
    }
}
