//! Lean's messages as a verdict on the proof, and the reasons why Lean was never asked.

use std::{
    path::PathBuf,
    time::Duration,
};

use thiserror::Error;

use super::process::Captured;
use crate::{
    sandbox::NotConfined,
    verifier::{
        LeanError,
        LeanResult,
    },
};

/// Read what `lean --json` printed into a verdict.
///
/// A line that is not a JSON object is output and nothing more — Lean prints
/// plenty of those, and Python read one as a diagnostic and raised.
#[must_use]
pub fn parse_output(captured: &Captured) -> LeanResult {
    let lines: Vec<&str> = captured.stdout.lines().collect();
    let messages: Vec<LeanError> = lines
        .iter()
        .filter_map(|line| serde_json::from_str::<LeanError>(line).ok())
        .collect();

    let mut errors: Vec<LeanError> = messages
        .iter()
        .filter(|message| message.severity == "error")
        .cloned()
        .collect();

    // A sorry is a warning to Lean and a failure here: the proof has a hole in it.
    // Appended after the errors, so the first error stays the first thing Lean said.
    errors.extend(
        messages
            .iter()
            .filter(|message| message.severity == "warning" && message.data.contains("sorry"))
            .map(|message| LeanError {
                severity: "error".to_string(),
                ..message.clone()
            }),
    );

    let mut output = lines.join("\n");
    if !captured.stderr.is_empty() {
        output.push('\n');
        output.push_str(&captured.stderr);
    }
    LeanResult {
        success: captured.code == Some(0) && errors.is_empty(),
        output,
        errors,
        exported: None,
        proved: None,
        undecided: false,
    }
}

/// Lean was never asked, so there is no verdict on the proof.
///
/// Distinct from a proof Lean rejected, which is a [`LeanResult`] that did not
/// succeed. Every one of these becomes such a result carrying no diagnostics,
/// which is what tells a batch it cannot attribute anything and a caller that
/// nothing was established either way.
#[derive(Debug, Error)]
pub enum RunError {
    /// The directory scratch files go in could not be made.
    #[error("Could not prepare {dir}: {source}")]
    Unprepared {
        /// The directory in question.
        dir: PathBuf,
        /// What the filesystem said.
        source: std::io::Error,
    },

    /// The proof could not be written down for Lean to read.
    #[error("Could not write a scratch file in {dir}: {source}")]
    Unwritable {
        /// The directory in question.
        dir: PathBuf,
        /// What the filesystem said.
        source: std::io::Error,
    },

    /// Confinement was asked for by name and is not available.
    ///
    /// Running anyway would elaborate caller-authored Lean unconfined, which is
    /// the one thing the mode exists to refuse.
    #[error(transparent)]
    Unconfined(#[from] NotConfined),

    /// Lean itself could not be started.
    #[error("Could not run Lean: {0}")]
    Unstartable(#[from] std::io::Error),

    /// The axiom audit could not be compiled, so no verdict could be trusted.
    #[error("formal could not prepare its axiom audit, so it checks nothing: {0}")]
    NoAudit(String),
}

/// The error of a run that Lean did not finish in time.
pub const TIMED_OUT: &str = "timeout";

pub(super) fn timed_out(after: Duration) -> LeanResult {
    LeanResult {
        success: false,
        output: format!("Lean verification timed out after {}s", after.as_secs()),
        errors: vec![LeanError {
            severity: "error".to_string(),
            data: TIMED_OUT.to_string(),
            line: Some(0),
            col: Some(0),
            pos: None,
        }],
        exported: None,
        proved: None,
        undecided: false,
    }
}

pub(super) fn failed(output: impl Into<String>) -> LeanResult {
    LeanResult {
        success: false,
        output: output.into(),
        errors: Vec::new(),
        exported: None,
        proved: None,
        undecided: false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    mod reading {
        use super::*;

        fn message(severity: &str, data: &str, line: u32) -> String {
            serde_json::json!({
                "severity": severity,
                "data": data,
                "pos": { "line": line, "column": 0 },
            })
            .to_string()
        }

        fn captured(code: i32, stdout: &str) -> Captured {
            Captured {
                code: Some(code),
                stdout: stdout.to_string(),
                stderr: String::new(),
                timed_out: false,
            }
        }

        #[test]
        fn a_clean_run_succeeds() {
            let result = parse_output(&captured(0, ""));
            assert!(result.success);
            assert_eq!(result.errors, []);
        }

        #[test]
        fn an_error_is_a_failure_and_keeps_its_position() {
            let result = parse_output(&captured(1, &message("error", "unsolved goals", 12)));
            assert!(!result.success);
            assert_eq!(result.errors.len(), 1);
            assert_eq!(result.errors[0].position(), (Some(12), Some(0)));
        }

        #[test]
        fn a_sorry_lean_reports_as_an_error_fails_and_keeps_its_error() {
            let stdout = r#"{"caption":"","data":"declaration uses `sorry`","endPos":{"column":14,"line":4},"fileName":"Verify/SorryProbe.lean","isSilent":false,"keepFullRange":false,"kind":"hasSorry","pos":{"column":8,"line":4},"severity":"error"}"#;
            let result = parse_output(&captured(1, stdout));
            assert!(!result.success);
            assert_eq!(result.errors.len(), 1);
            assert_eq!(result.errors[0].data, "declaration uses `sorry`");
        }

        #[test]
        fn a_sorry_warning_is_promoted_so_a_hole_is_not_a_pass() {
            let result = parse_output(&captured(
                0,
                &message("warning", "declaration uses sorry", 4),
            ));
            assert!(!result.success);
            assert_eq!(result.errors.len(), 1);
            assert_eq!(result.errors[0].severity, "error");
        }

        #[test]
        fn a_promoted_warning_comes_after_the_real_errors() {
            let stdout = format!(
                "{}\n{}",
                message("warning", "declaration uses sorry", 9),
                message("error", "unsolved goals", 2)
            );
            let result = parse_output(&captured(1, &stdout));
            assert_eq!(result.errors[0].data, "unsolved goals");
            assert_eq!(result.errors[1].data, "declaration uses sorry");
        }

        #[test]
        fn a_line_that_is_not_json_is_output_and_nothing_more() {
            let stdout = format!("some prose Lean printed\n{}", message("error", "boom", 1));
            let result = parse_output(&captured(1, &stdout));
            assert_eq!(result.errors.len(), 1);
            assert!(result.output.starts_with("some prose Lean printed\n"));
        }

        #[test]
        fn a_message_holding_a_unicode_line_separator_stays_one_message() {
            for separator in ['\u{85}', '\u{2028}', '\u{2029}'] {
                let data = format!("before{separator}after");
                let result = parse_output(&captured(1, &message("error", &data, 3)));
                assert_eq!(result.errors.len(), 1, "{separator:?}");
                assert_eq!(result.errors[0].data, data, "{separator:?}");
            }
        }

        #[test]
        fn a_json_line_that_is_not_an_object_is_not_a_diagnostic() {
            let result = parse_output(&captured(0, "5\n[1, 2]\n\"a string\""));
            assert_eq!(result.errors, []);
            assert!(result.success);
        }

        #[test]
        fn a_nonzero_exit_with_nothing_to_report_is_still_a_failure() {
            assert!(!parse_output(&captured(1, "")).success);
        }

        #[test]
        fn stderr_is_appended_to_the_output() {
            let result = parse_output(&Captured {
                code: Some(1),
                stdout: "one".to_string(),
                stderr: "two".to_string(),
                timed_out: false,
            });
            assert_eq!(result.output, "one\ntwo");
        }
    }
}
