//! What Lean said about a file, and the hint for its first error.

use formal_core::hints::Table;
use serde::Deserialize;

/// Where in a file Lean says something is wrong.
#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq)]
pub struct Pos {
    /// One-based line.
    #[serde(default)]
    pub line: Option<u32>,
    /// Zero-based column.
    #[serde(default)]
    pub column: Option<u32>,
}

/// One diagnostic from `lean --json`.
///
/// Python carried the raw dictionary so that unknown keys survived a rebase.
/// Nothing downstream ever read one: what leaves the service is the message, the
/// line and the column, so those are what this holds.
#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq)]
pub struct LeanError {
    /// `error`, `warning`, `information`.
    #[serde(default)]
    pub severity: String,
    /// What Lean said.
    #[serde(default)]
    pub data: String,
    /// Where it said it.
    #[serde(default)]
    pub pos: Option<Pos>,
    /// The older flat spelling of the line.
    #[serde(default)]
    pub line: Option<u32>,
    /// The older flat spelling of the column.
    #[serde(default)]
    pub col: Option<u32>,
}

impl LeanError {
    /// Lean reports a position under `pos`; older shapes used flat keys.
    ///
    /// The checker read the flat keys only, so every failure came back
    /// positionless — and with a batch, that is bisecting blind.
    #[must_use]
    pub fn position(&self) -> (Option<u32>, Option<u32>) {
        let pos = self.pos.clone().unwrap_or_default();
        (pos.line.or(self.line), pos.column.or(self.col))
    }

    pub(super) fn rebased_to(&self, line: u32) -> Self {
        Self {
            pos: Some(Pos {
                line: Some(line),
                column: self.pos.as_ref().and_then(|pos| pos.column).or(self.col),
            }),
            line: None,
            ..self.clone()
        }
    }
}

/// What a check said its file declares, kept for a second Lean to judge.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Exported {
    pub(crate) text: std::sync::Arc<str>,
    pub(crate) header: String,
    pub(crate) within: Option<String>,
}

impl Exported {
    pub(crate) fn new(text: &str) -> Self {
        Self {
            text: text.into(),
            ..Self::default()
        }
    }
}

/// A theorem the second check confirmed, with its statement as the kernel holds it.
#[derive(Clone, Debug, Default, Eq, PartialEq, Deserialize, serde::Serialize)]
pub struct Proved {
    /// Its full name.
    pub name: String,
    /// Its statement, as Lean prints it.
    pub statement: String,
    /// The constants of the proof that the statement names. A statement pins what it says only
    /// when this is empty: otherwise it also rests on those definitions, as the proof gives them.
    pub uses: Vec<String>,
}

/// The verdict on one Lean invocation.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct LeanResult {
    /// Whether Lean accepted it.
    pub success: bool,
    /// Everything Lean printed.
    pub output: String,
    /// The diagnostics worth acting on.
    pub errors: Vec<LeanError>,
    /// What the file declares, as the check reported it.
    pub exported: Option<Exported>,
    /// The theorems the second check confirmed, when no spec says what the proof is for.
    pub proved: Option<Vec<Proved>>,
    /// Whether Doppio was asked about the proof and gave no verdict.
    pub undecided: bool,
}

fn moved(line: &str, map: impl Fn(u32) -> Option<u32>) -> Option<String> {
    let mut message: serde_json::Value = serde_json::from_str(line).ok()?;
    let fields = message.as_object_mut()?;
    for key in ["pos", "endPos"] {
        if let Some(position) = fields
            .get_mut(key)
            .and_then(serde_json::Value::as_object_mut)
        {
            let line = position
                .get("line")
                .and_then(serde_json::Value::as_u64)
                .and_then(|line| u32::try_from(line).ok())
                .and_then(&map);
            position.insert("line".to_string(), line.into());
        }
    }
    Some(message.to_string())
}

impl LeanResult {
    /// The same verdict with each line moved by `map`, and a column kept only with its line.
    #[must_use]
    pub fn map_lines(mut self, map: impl Fn(u32) -> Option<u32>) -> Self {
        for error in &mut self.errors {
            let (line, column) = error.position();
            let line = line.and_then(&map);
            error.pos = Some(Pos {
                line,
                column: column.filter(|_| line.is_some()),
            });
            error.line = None;
            error.col = None;
        }
        self.output = self
            .output
            .lines()
            .map(|line| moved(line, &map).unwrap_or_else(|| line.to_string()))
            .collect::<Vec<_>>()
            .join("\n");
        self
    }

    /// Every message Lean gave on the checked file, in order.
    #[must_use]
    pub fn messages(&self) -> Vec<LeanError> {
        self.output
            .lines()
            .filter_map(|line| serde_json::from_str::<LeanError>(line).ok())
            .collect()
    }

    /// Each message Lean gave on a line of the checked file, with that line.
    #[must_use]
    pub fn said(&self) -> Vec<(u32, String)> {
        self.messages()
            .into_iter()
            .filter_map(|message| Some((message.position().0?, message.data)))
            .collect()
    }

    /// What the checked file printed, one entry per information message.
    #[must_use]
    pub fn printed(&self) -> Vec<String> {
        self.messages()
            .into_iter()
            .filter(|message| message.severity == "information")
            .map(|message| message.data)
            .collect()
    }

    /// The diagnostic to answer, which is always the first.
    #[must_use]
    pub fn first_error(&self) -> Option<&LeanError> {
        self.errors.first()
    }

    /// The advice for the first diagnostic, or nothing when there is none.
    #[must_use]
    pub fn hint_for_error(&self, table: &Table) -> String {
        self.first_error()
            .map_or_else(String::new, |error| table.hint_for(&error.data))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn table() -> &'static Table {
        Table::shipped().expect("the shipped table is valid")
    }

    #[test]
    fn moving_the_lines_moves_every_message_lean_gave() {
        let result = LeanResult {
            output: [
                r#"{"severity":"information","data":"found","pos":{"line":5,"column":2},"endPos":{"line":6,"column":0}}"#,
                "not json",
            ]
            .join("\n"),
            ..LeanResult::default()
        }
        .map_lines(|line| line.checked_sub(1));
        let messages = result.messages();
        assert_eq!(messages[0].position(), (Some(4), Some(2)));
        assert_eq!(messages[0].data, "found");
        assert!(result.output.ends_with("\nnot json"), "{}", result.output);
    }

    #[test]
    fn only_information_messages_are_printed() {
        let result = LeanResult {
            output: [
                r#"{"severity":"information","data":"one\n"}"#,
                r#"{"severity":"warning","data":"unused"}"#,
                "not json",
                r#"{"severity":"information","data":"two"}"#,
            ]
            .join("\n"),
            ..LeanResult::default()
        };
        assert_eq!(result.printed(), ["one\n", "two"]);
    }

    fn failure(data: &str) -> LeanResult {
        LeanResult {
            success: false,
            output: data.to_string(),
            errors: vec![LeanError {
                severity: "error".to_string(),
                data: data.to_string(),
                line: Some(1),
                col: Some(0),
                pos: None,
            }],
            ..LeanResult::default()
        }
    }

    mod hint_for_error {
        use super::*;

        #[test]
        fn no_errors_is_no_advice() {
            assert_eq!(LeanResult::default().hint_for_error(table()), "");
        }

        #[test]
        fn a_failing_tactic_is_named() {
            let hint = failure("Tactic `rfl` failed: The left-hand side\n  l.reverse\nis not")
                .hint_for_error(table());
            assert!(hint.contains("`rfl`"), "{hint}");
            assert!(hint.contains("definitionally equal"), "{hint}");
        }

        #[test]
        fn only_the_first_error_is_answered() {
            let mut result = failure("no goals");
            result.errors.push(LeanError {
                data: "maximum recursion depth has been reached".to_string(),
                ..LeanError::default()
            });
            assert_eq!(result.hint_for_error(table()), table().hint_for("no goals"));
        }

        #[test]
        fn anything_unrecognised_still_gets_an_answer() {
            assert_ne!(
                failure("some completely unknown error xyz").hint_for_error(table()),
                ""
            );
        }
    }

    mod position {
        use super::*;

        #[test]
        fn the_position_lean_actually_sends_wins_over_the_flat_one() {
            let error = LeanError {
                pos: Some(Pos {
                    line: Some(12),
                    column: Some(4),
                }),
                line: Some(7),
                col: Some(1),
                ..LeanError::default()
            };
            assert_eq!(error.position(), (Some(12), Some(4)));
        }

        #[test]
        fn the_flat_keys_are_still_read_when_there_is_no_pos() {
            let error = LeanError {
                line: Some(7),
                col: Some(1),
                ..LeanError::default()
            };
            assert_eq!(error.position(), (Some(7), Some(1)));
        }

        #[test]
        fn an_absent_position_is_nothing() {
            assert_eq!(LeanError::default().position(), (None, None));
        }
    }
}
