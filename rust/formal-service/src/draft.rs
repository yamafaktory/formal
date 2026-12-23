//! An unfinished proof file: what Lean says about each theorem in it, from one run.

use formal_core::{
    hints::Table,
    lean_spec::{
        LeanSpec,
        declaration_lines,
        declared_theorems,
    },
};
use formal_lean::verifier::{
    LeanError,
    check_syntax,
};

use crate::checker::Verifier;

/// One thing that Lean rejects in the file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Broken {
    /// The declaration it is in, when it is in one.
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

/// What one Lean run says about an unfinished proof file. It verifies nothing.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Draft {
    /// How many theorems the file declares.
    pub theorems: usize,
    /// What Lean rejects, in the order of the file.
    pub broken: Vec<Broken>,
    /// The declarations that use `sorry` themselves, with their lines.
    pub open: Vec<(String, u32)>,
}

/// Check `proof` after `spec` in one Lean run, without the second check and without formal's own
/// tactics.
///
/// # Errors
///
/// Why Lean gave no answer, or why formal does not check the file.
pub fn draft<V: Verifier>(
    verifier: &V,
    table: &Table,
    spec: &LeanSpec,
    proof: &str,
) -> Result<Draft, String> {
    let (ok, refused) = check_syntax(proof);
    if !ok {
        return Err(refused);
    }
    let composed = spec.draft(proof);
    let result = verifier
        .draft(&composed.lean_code)
        .map_lines(|line| composed.proof_line(line));
    if result.errors.is_empty() && !result.success {
        return Err(result.output);
    }
    let declared = declaration_lines(proof);
    let owner = |line: Option<u32>| {
        declared
            .iter()
            .rev()
            .find(|(_, start)| line.is_some_and(|line| *start <= line))
    };
    let mut found = Draft {
        theorems: declared_theorems(proof).len(),
        ..Draft::default()
    };
    for error in &result.errors {
        let (line, col) = error.position();
        let name = owner(line).map(|(name, _)| name.clone());
        match (uses_sorry(error), name, line) {
            (true, Some(name), Some(line)) => found.open.push((name, line)),
            (_, name, line) => found.broken.push(Broken {
                name,
                line,
                col,
                error: error.data.clone(),
                hint: table.hint_for(&error.data),
            }),
        }
    }
    Ok(found)
}

fn uses_sorry(error: &LeanError) -> bool {
    error.data.starts_with("declaration uses") && error.data.contains("sorry")
}
