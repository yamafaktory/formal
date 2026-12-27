//! Several proofs in one file, and the way back from a position in that file to each proof.

use formal_core::{
    lean_text::is_module_name,
    pystr,
};

use super::result::{
    Exported,
    LeanError,
    LeanResult,
};

/// One proof inside a batched Lean file, and where it ended up.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct BatchEntry {
    /// What the caller knows this proof as.
    pub key: String,
    /// The proof as submitted.
    pub lean_code: String,
    /// The first line of its body in the assembled file.
    pub first_line: u32,
    /// The last line of its body in the assembled file.
    pub last_line: u32,
    /// Where each body line came from in the submitted proof.
    ///
    /// Imports are hoisted out of the batch, so the nth body line is rarely the
    /// nth line the caller wrote, and a position it cannot locate in its own file
    /// is worse than none.
    pub source_lines: Vec<u32>,
}

impl BatchEntry {
    /// A proof to be checked alongside others.
    #[must_use]
    pub fn new(key: impl Into<String>, lean_code: impl Into<String>) -> Self {
        Self {
            key: key.into(),
            lean_code: lean_code.into(),
            ..Self::default()
        }
    }

    fn covers(&self, line: u32) -> bool {
        self.first_line <= line && line <= self.last_line
    }
}

/// Split off the imports, remembering where each surviving line started.
fn split_imports(lean_code: &str) -> (Vec<&str>, Vec<&str>, Vec<u32>) {
    let mut imports = Vec::new();
    let mut body = Vec::new();
    let mut source_lines = Vec::new();
    for (number, line) in pystr::splitlines(lean_code).into_iter().enumerate() {
        let module = line.trim_start().strip_prefix("import ");
        if module.is_some_and(|module| module.split_whitespace().next().is_some_and(is_module_name))
        {
            imports.push(line);
        } else {
            body.push(line);
            source_lines.push(u32::try_from(number + 1).unwrap_or(u32::MAX));
        }
    }
    (imports, body, source_lines)
}

/// Assemble one Lean file from several independent proofs.
///
/// Imports are hoisted because Lean only accepts them at the top of a file, and
/// each proof is namespaced so identically named definitions cannot collide. Each
/// entry is told where its body landed.
pub fn build_batch(entries: &mut [BatchEntry]) -> String {
    let mut seen_imports: Vec<String> = Vec::new();
    let mut bodies: Vec<Vec<String>> = Vec::new();
    for entry in &mut *entries {
        let (imports, body, source_lines) = split_imports(&entry.lean_code);
        entry.source_lines = source_lines;
        for line in imports {
            let line = line.trim().to_string();
            if !seen_imports.contains(&line) {
                seen_imports.push(line);
            }
        }
        bodies.push(body.into_iter().map(ToString::to_string).collect());
    }

    let mut lines = seen_imports;
    if lines.is_empty() {
        lines.push("import Mathlib".to_string());
    }
    lines.push(String::new());

    for (index, entry) in entries.iter_mut().enumerate() {
        lines.push(format!("namespace Batch{index}"));
        entry.first_line = u32::try_from(lines.len() + 1).unwrap_or(u32::MAX);
        lines.extend(bodies[index].iter().cloned());
        entry.last_line = u32::try_from(lines.len()).unwrap_or(u32::MAX);
        lines.push(format!("end Batch{index}"));
        lines.push(String::new());
    }
    lines.join("\n")
}

/// Move a position from the concatenated batch back into the submitted proof.
fn rebase(error: &LeanError, entry: &BatchEntry, index: usize) -> LeanError {
    let unqualified = LeanError {
        data: error.data.replace(&format!("`Batch{index}."), "`"),
        ..error.clone()
    };
    let Some(line) = error.position().0 else {
        return unqualified;
    };
    let Some(offset) = line.checked_sub(entry.first_line) else {
        return unqualified;
    };
    entry.source_lines.get(offset as usize).map_or_else(
        || unqualified.clone(),
        |source| unqualified.rebased_to(*source),
    )
}

/// Check several proofs in a single Lean invocation, paying one Mathlib import.
///
/// Returns per-key results, or nothing when the batch itself could not be run —
/// the caller then falls back to verifying each proof on its own.
///
/// `run` is what actually invokes Lean, which is what lets this be tested without
/// one; in the service it is the runner.
pub fn verify_batch<F>(entries: &mut [BatchEntry], run: F) -> Option<Vec<(String, LeanResult)>>
where
    F: FnOnce(&str) -> LeanResult,
{
    if entries.is_empty() {
        return Some(Vec::new());
    }

    let result = run(&build_batch(entries));

    // An error outside every namespace (a bad hoisted import, say) invalidates the
    // whole batch rather than any one proof.
    for error in &result.errors {
        let line = error.position().0.unwrap_or(0);
        if !entries.iter().any(|entry| entry.covers(line)) {
            return None;
        }
    }
    if !result.success && result.errors.is_empty() {
        return None;
    }

    Some(
        entries
            .iter()
            .enumerate()
            .map(|(index, entry)| {
                let errors: Vec<LeanError> = result
                    .errors
                    .iter()
                    .filter(|error| entry.covers(error.position().0.unwrap_or(0)))
                    .map(|error| rebase(error, entry, index))
                    .collect();
                let result = LeanResult {
                    success: errors.is_empty(),
                    output: if errors.is_empty() {
                        String::new()
                    } else {
                        result.output.clone()
                    },
                    errors,
                    exported: result.exported.clone().map(|exported| Exported {
                        within: Some(format!("Batch{index}")),
                        ..exported
                    }),
                    proved: None,
                    undecided: false,
                };
                (entry.key.clone(), result)
            })
            .collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::{
        super::result::Pos,
        *,
    };

    mod batching {
        use super::*;

        fn entries() -> Vec<BatchEntry> {
            vec![
                BatchEntry::new("a", "import Mathlib\n\ntheorem a : True := trivial\n"),
                BatchEntry::new("b", "theorem b : False := sorry\n"),
            ]
        }

        #[test]
        fn imports_are_hoisted_and_deduplicated() {
            let mut entries = vec![
                BatchEntry::new("a", "import Mathlib\n\ntheorem a : True := trivial\n"),
                BatchEntry::new(
                    "b",
                    "import Mathlib\nimport Mathlib.Tactic\n\ntheorem b : True := trivial\n",
                ),
            ];
            let source = build_batch(&mut entries);
            let lines: Vec<&str> = source.lines().collect();
            assert_eq!(lines[..2], ["import Mathlib", "import Mathlib.Tactic"]);
            assert_eq!(source.matches("import Mathlib\n").count(), 1);
        }

        #[test]
        fn imports_only_appear_at_the_top() {
            let mut entries = vec![BatchEntry::new(
                "a",
                "import Mathlib\n\ntheorem a : True := trivial\n",
            )];
            let source = build_batch(&mut entries);
            let body: Vec<&str> = source.lines().skip(2).collect();
            assert!(!body.join("\n").contains("import "));
        }

        #[test]
        fn each_entry_is_namespaced() {
            let mut entries = entries();
            let source = build_batch(&mut entries);
            for index in 0..2 {
                assert!(source.contains(&format!("namespace Batch{index}")));
                assert!(source.contains(&format!("end Batch{index}")));
            }
        }

        #[test]
        fn the_line_range_points_at_each_body() {
            let mut entries = entries();
            let source = build_batch(&mut entries);
            let lines: Vec<&str> = source.lines().collect();
            for (entry, needle) in entries.iter().zip(["theorem a", "theorem b"]) {
                let span = &lines[entry.first_line as usize - 1..entry.last_line as usize];
                assert!(
                    span.iter().any(|line| line.contains(needle)),
                    "{needle} in {span:?}"
                );
            }
        }

        #[test]
        fn an_import_is_supplied_when_none_was_given() {
            let mut entries = vec![BatchEntry::new("a", "theorem a : True := trivial\n")];
            assert!(build_batch(&mut entries).starts_with("import Mathlib"));
        }

        #[test]
        fn body_lines_remember_where_they_came_from() {
            let (imports, body, source_lines) =
                split_imports("import Mathlib\n\ntheorem t : True := by\n  trivial");
            assert_eq!(imports, ["import Mathlib"]);
            assert_eq!(body, ["", "theorem t : True := by", "  trivial"]);
            assert_eq!(source_lines, [2, 3, 4]);
        }

        #[test]
        fn an_import_lower_down_still_shifts_the_rest() {
            let code = "theorem a : True := by trivial\nimport Foo\ntheorem b : True := by trivial";
            let (_, body, source_lines) = split_imports(code);
            assert_eq!(body.len(), 2);
            assert_eq!(source_lines, [1, 3]);
        }
    }

    mod rebasing {
        use super::*;

        fn entry() -> BatchEntry {
            let mut entries = vec![BatchEntry::new(
                "k",
                "import Mathlib\n\ntheorem t : True := by\n  trivial",
            )];
            build_batch(&mut entries);
            entries.remove(0)
        }

        fn at(line: u32, column: u32) -> LeanError {
            LeanError {
                pos: Some(Pos {
                    line: Some(line),
                    column: Some(column),
                }),
                ..LeanError::default()
            }
        }

        #[test]
        fn a_batch_position_becomes_a_position_in_the_submitted_proof() {
            let entry = entry();
            let rebased = rebase(&at(entry.first_line + 1, 3), &entry, 0);
            assert_eq!(rebased.position(), (Some(entry.source_lines[1]), Some(3)));
        }

        #[test]
        fn a_position_outside_the_entry_is_left_alone() {
            let entry = entry();
            let original = at(9999, 1);
            assert_eq!(rebase(&original, &entry, 0), original);
        }

        #[test]
        fn a_position_before_the_entry_is_left_alone() {
            let entry = entry();
            let original = at(1, 1);
            assert_eq!(rebase(&original, &entry, 0), original);
        }

        #[test]
        fn the_batch_namespace_is_taken_off_a_name_the_error_quotes() {
            let entry = entry();
            let error = LeanError {
                data: "`Batch2.p0` rests on `Batch2.cheat`".to_string(),
                ..at(entry.first_line, 0)
            };
            assert_eq!(rebase(&error, &entry, 2).data, "`p0` rests on `cheat`");
            assert_eq!(rebase(&error, &entry, 1).data, error.data);
        }

        #[test]
        fn a_positionless_error_is_left_alone() {
            let entry = entry();
            let original = LeanError {
                data: "boom".to_string(),
                ..LeanError::default()
            };
            assert_eq!(rebase(&original, &entry, 0), original);
        }
    }

    mod batched_verification {
        use super::*;

        fn entries() -> Vec<BatchEntry> {
            vec![
                BatchEntry::new("a", "import Mathlib\n\ntheorem a : True := trivial\n"),
                BatchEntry::new("b", "theorem b : False := sorry\n"),
            ]
        }

        fn keyed(results: Option<Vec<(String, LeanResult)>>) -> Vec<(String, bool)> {
            results
                .expect("the batch ran")
                .into_iter()
                .map(|(key, result)| (key, result.success))
                .collect()
        }

        #[test]
        fn no_entries_is_an_empty_result() {
            let ran = verify_batch(&mut [], |_| unreachable!("nothing to run"));
            assert_eq!(ran, Some(Vec::new()));
        }

        #[test]
        fn errors_are_attributed_by_line() {
            let mut entries = entries();
            build_batch(&mut entries);
            let failing_line = entries[1].first_line;
            let results = verify_batch(&mut entries, |_| LeanResult {
                success: false,
                output: "boom".to_string(),
                errors: vec![LeanError {
                    severity: "error".to_string(),
                    data: "unsolved goals".to_string(),
                    pos: Some(Pos {
                        line: Some(failing_line),
                        column: None,
                    }),
                    ..LeanError::default()
                }],
                ..LeanResult::default()
            });
            assert_eq!(
                keyed(results),
                [("a".to_string(), true), ("b".to_string(), false)]
            );
        }

        #[test]
        fn each_entry_is_checked_again_within_its_own_namespace() {
            let results = verify_batch(&mut entries(), |_| LeanResult {
                success: true,
                exported: Some(Exported::new("export")),
                ..LeanResult::default()
            })
            .expect("the batch is attributed");
            let within: Vec<Option<&str>> = results
                .iter()
                .map(|(_, result)| result.exported.as_ref().and_then(|e| e.within.as_deref()))
                .collect();
            assert_eq!(within, [Some("Batch0"), Some("Batch1")]);
        }

        #[test]
        fn everything_succeeds_when_lean_reports_nothing() {
            let results = verify_batch(&mut entries(), |_| LeanResult {
                success: true,
                ..LeanResult::default()
            });
            assert_eq!(
                keyed(results),
                [("a".to_string(), true), ("b".to_string(), true)]
            );
        }

        #[test]
        fn an_error_outside_every_namespace_falls_back() {
            let results = verify_batch(&mut entries(), |_| LeanResult {
                success: false,
                output: "unknown package".to_string(),
                errors: vec![LeanError {
                    data: "unknown package".to_string(),
                    pos: Some(Pos {
                        line: Some(1),
                        column: None,
                    }),
                    ..LeanError::default()
                }],
                ..LeanResult::default()
            });
            assert_eq!(results, None);
        }

        #[test]
        fn a_failure_without_errors_falls_back() {
            let results = verify_batch(&mut entries(), |_| LeanResult {
                success: false,
                output: "timed out".to_string(),
                errors: Vec::new(),
                ..LeanResult::default()
            });
            assert_eq!(results, None);
        }

        #[test]
        fn a_passing_entry_carries_no_output_of_its_neighbours_failure() {
            let mut entries = entries();
            build_batch(&mut entries);
            let failing_line = entries[1].first_line;
            let results = verify_batch(&mut entries, |_| LeanResult {
                success: false,
                output: "boom".to_string(),
                errors: vec![LeanError {
                    data: "unsolved goals".to_string(),
                    pos: Some(Pos {
                        line: Some(failing_line),
                        column: None,
                    }),
                    ..LeanError::default()
                }],
                ..LeanResult::default()
            })
            .expect("the batch ran");
            assert_eq!(results[0].1.output, "");
            assert_eq!(results[1].1.output, "boom");
        }
    }
}
