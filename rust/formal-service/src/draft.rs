//! An unfinished proof file: what Lean says about each declaration in it, from one run.

use formal_core::{
    hints::Table,
    lean_spec::{
        Declared,
        LeanSpec,
    },
    lean_text::blank_comments,
};
use formal_lean::{
    audit::leaves_an_in_open,
    run::TIMED_OUT,
    verifier::{
        LeanError,
        Pos,
        check_syntax,
    },
};

use crate::checker::Verifier;

/// One thing that Lean rejects in the file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Broken {
    /// The declaration it is in, when it is in one that has a name.
    pub name: Option<String>,
    /// Its line in the file.
    pub line: Option<u32>,
    /// Its column.
    pub col: Option<u32>,
    /// What Lean says.
    pub error: String,
    /// What to do about it.
    pub hint: String,
}

/// Something the file takes for granted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Open {
    /// The declaration, when it has a name.
    pub name: Option<String>,
    /// Its line in the file.
    pub line: u32,
    /// Whether it is an axiom, rather than a proof that uses `sorry`.
    pub axiom: bool,
}

/// What one Lean run says about an unfinished proof file. It verifies nothing.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Draft {
    /// What Lean rejects, in the order Lean gave it.
    pub broken: Vec<Broken>,
    /// What the file takes for granted, in the order of the file.
    pub open: Vec<Open>,
    /// Whether Lean stopped before the end of the file, at a missing import for example. Then
    /// nothing has a name.
    pub cut: bool,
}

/// Why there is nothing to say about the file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Undrafted {
    /// formal does not check such a file, or Lean gave no answer.
    Unanswered(String),
    /// Lean rejects the spec, at a line of its source.
    Spec(LeanError),
}

/// Check `proof` after `spec` in one Lean run, without the second check and without formal's own
/// tactics.
///
/// # Errors
///
/// [`Undrafted`] when formal refuses the file, when Lean gives no answer and when Lean rejects the
/// spec.
pub fn draft<V: Verifier>(
    verifier: &V,
    table: &Table,
    spec: &LeanSpec,
    proof: &str,
) -> Result<Draft, Undrafted> {
    let (ok, refused) = check_syntax(proof);
    if !ok {
        return Err(Undrafted::Unanswered(refused));
    }
    let blank = blank_comments(proof);
    if names_warn_sorry(&blank) || names_warn_sorry(&blank_comments(&spec.source)) {
        return Err(Undrafted::Unanswered(
            "a draft and its spec cannot name the option `warn.sorry`, because Lean's warning says \
             what is still open"
                .to_string(),
        ));
    }
    if leaves_an_in_open(&blank) {
        return Err(Undrafted::Unanswered(
            "the file ends in `... in`, which waits for one more command".to_string(),
        ));
    }
    let composed = spec.draft(&blank);
    let result = verifier.draft(&composed.lean_code);
    let silent = result.errors.is_empty() && !result.success;
    if silent || result.errors.iter().any(|error| error.data == TIMED_OUT) {
        return Err(Undrafted::Unanswered(result.output));
    }
    let in_spec = result.errors.iter().find_map(|error| {
        let (line, column) = error.position();
        let line = composed.spec_line(line?)?;
        Some(LeanError {
            pos: Some(Pos {
                line: Some(line),
                column,
            }),
            ..error.clone()
        })
    });
    if let Some(error) = in_spec {
        return Err(Undrafted::Spec(error));
    }
    let declared = composed.declared(&result.printed().join("\n"));
    let result = result.map_lines(|line| composed.proof_line(line));
    Ok(read(declared.as_deref(), &result.errors, table))
}

fn read(declared: Option<&[Declared]>, errors: &[LeanError], table: &Table) -> Draft {
    let cut = declared.is_none();
    let declared = declared.unwrap_or_default();
    let owner = |error: &LeanError| {
        let (line, column) = error.position();
        let place = (line?, column.unwrap_or_default());
        declared
            .iter()
            .rfind(|found| (found.first..=found.last).contains(&place))
    };
    let (holes, rejected): (Vec<&LeanError>, Vec<&LeanError>) =
        errors.iter().partition(|error| uses_sorry(error));
    let broken: Vec<Broken> = rejected
        .into_iter()
        .map(|error| {
            let (line, col) = error.position();
            Broken {
                name: owner(error).map(|found| found.name.clone()),
                line,
                col,
                error: error.data.clone(),
                hint: table.hint_for(&error.data),
            }
        })
        .collect();
    let holes: Vec<(u32, Option<&Declared>)> = holes
        .into_iter()
        .filter_map(|error| Some((error.position().0?, owner(error))))
        .collect();
    let mut open: Vec<Open> = declared
        .iter()
        .filter(|found| found.axiom || holes.iter().any(|(_, owner)| *owner == Some(*found)))
        .filter(|found| {
            broken
                .iter()
                .all(|broken| broken.name.as_ref() != Some(&found.name))
        })
        .map(|found| Open {
            name: Some(found.name.clone()),
            line: found.first.0,
            axiom: found.axiom,
        })
        .collect();
    open.extend(
        holes
            .into_iter()
            .filter(|(_, owner)| owner.is_none())
            .map(|(line, _)| Open {
                name: None,
                line,
                axiom: false,
            }),
    );
    open.sort_by_key(|open| open.line);
    Draft { broken, open, cut }
}

fn names_warn_sorry(blank: &str) -> bool {
    blank.replace(['«', '»'], "").contains("warn.sorry")
}

fn uses_sorry(error: &LeanError) -> bool {
    error.data.starts_with("declaration uses") && error.data.contains("sorry")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn declared(name: &str, first: (u32, u32), last: (u32, u32)) -> Declared {
        Declared {
            name: name.to_string(),
            first,
            last,
            axiom: false,
        }
    }

    fn error(line: u32, data: &str) -> LeanError {
        LeanError {
            data: data.to_string(),
            line: Some(line),
            col: Some(0),
            ..LeanError::default()
        }
    }

    #[test]
    fn an_error_belongs_to_the_declaration_whose_lines_hold_it() {
        let table = Table::shipped().expect("the table ships");
        let found = read(
            Some(&[
                declared("a", (1, 0), (4, 9)),
                declared("b", (6, 0), (9, 9)),
                declared("d", (30, 0), (39, 9)),
                declared("d.inner", (33, 0), (34, 9)),
                declared("c", (20, 0), (21, 9)),
            ]),
            &[
                error(3, "mismatch"),
                error(12, "outside"),
                error(33, "inside"),
                error(6, "declaration uses `sorry`"),
                error(15, "declaration uses `sorry`"),
            ],
            table,
        );
        let broken: Vec<(Option<&str>, Option<u32>)> = found
            .broken
            .iter()
            .map(|broken| (broken.name.as_deref(), broken.line))
            .collect();
        assert_eq!(
            broken,
            [
                (Some("a"), Some(3)),
                (None, Some(12)),
                (Some("d.inner"), Some(33))
            ]
        );
        let open: Vec<(Option<&str>, u32)> = found
            .open
            .iter()
            .map(|open| (open.name.as_deref(), open.line))
            .collect();
        assert_eq!(open, [(Some("b"), 6), (None, 15)]);
    }
    #[test]
    fn an_error_on_a_shared_line_belongs_to_the_declaration_that_holds_its_column() {
        let table = Table::shipped().expect("the table ships");
        let at = |col: u32, data: &str| LeanError {
            col: Some(col),
            ..error(1, data)
        };
        let errors = [at(8, "declaration uses `sorry`"), at(40, "mismatch")];
        let lines = [
            declared("a", (1, 0), (1, 26)),
            declared("b", (1, 27), (1, 51)),
        ];
        let found = read(Some(&lines), &errors, table);
        assert_eq!(found.open[0].name.as_deref(), Some("a"));
        assert_eq!(found.broken[0].name.as_deref(), Some("b"));
        assert!(!found.cut);

        let cut = read(None, &errors, table);
        assert_eq!(cut.broken[0].name, None);
        assert!(cut.cut);
    }
}
