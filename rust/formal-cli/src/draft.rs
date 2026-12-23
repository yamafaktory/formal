use std::{
    collections::BTreeMap,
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
    let found = draft(&state.runner, state.table, &loaded, &proof);
    let unconfined = state
        .runner
        .unconfined()
        .map(|reason| format!("\n! {reason}"))
        .unwrap_or_default();
    let found = match found {
        Ok(found) => found,
        Err(Undrafted::Unanswered(why)) => {
            return Err(format!("{}: {why}{unconfined}", file.display()));
        }
        Err(Undrafted::Spec(error)) => {
            let text = fs::read_to_string(&loaded.files[0])
                .map_err(|e| format!("{}: {e}", spec.display()))?;
            let refused = rejection(&error, &loaded.source, &blank_comments(&text), spec);
            return Err(refused + &unconfined);
        }
    };
    Ok(Ok((
        render(&found, spec, file) + &unconfined,
        found.broken.is_empty() && found.open.is_empty() && !found.cut,
    )))
}

fn render(found: &Draft, spec: &Path, file: &Path) -> String {
    let mut lines = Vec::new();
    let mut hints: Vec<&str> = Vec::new();
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    let mut unnamed = 0;
    for broken in &found.broken {
        let name = broken.name.as_deref();
        if let Some(name) = name {
            let count = counts.entry(name).or_default();
            *count += 1;
            if *count > SHOWN_FOR_EACH {
                continue;
            }
        } else {
            unnamed += 1;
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
    }
    lines.extend(
        counts
            .iter()
            .filter(|(_, count)| **count > SHOWN_FOR_EACH)
            .map(|(name, count)| format!("✗ {name}  {} more errors", count - SHOWN_FOR_EACH)),
    );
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
    if found.cut {
        lines.push(
            "Lean did not read the file to its end, so nothing above has a name. Look for \
             an import that fails, here or in the spec, or for a comment, a string or a block \
             that is not closed."
                .to_string(),
        );
    } else if found.broken.is_empty() && found.open.is_empty() {
        lines.push(format!(
            "Lean accepts the draft. Only `formal check {}` verifies a property.",
            spec.display()
        ));
    } else {
        let plural = |count: usize, noun: &str| {
            let end = if count == 1 { "" } else { "s" };
            format!("{count} {noun}{end}")
        };
        let outside = if unnamed == 0 {
            String::new()
        } else {
            format!(", {} without a name", plural(unnamed, "error"))
        };
        lines.push(format!(
            "{} to fix{outside}, {} open",
            plural(counts.len(), "declaration"),
            found.open.len()
        ));
    }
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
            cut: false,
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
            cut: false,
        };
        let shown = shown(&found);
        assert!(
            shown.contains("    e3\n✗ S.a  2 more errors\n1 declaration to fix"),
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
