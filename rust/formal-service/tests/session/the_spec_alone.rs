//! What Lean says about the spec before any proof.

use std::path::Path;

use formal_lean::{
    audit::UNAUDITED,
    verifier::{
        LeanError,
        LeanResult,
    },
};
use formal_service::session::refusal;

fn said(data: &str, line: u32, output: &str) -> LeanResult {
    LeanResult {
        success: false,
        output: output.to_string(),
        errors: vec![LeanError {
            severity: "error".to_string(),
            data: data.to_string(),
            line: Some(line),
            col: Some(4),
            pos: None,
        }],
        ..LeanResult::default()
    }
}

fn told(alone: &LeanResult, source: &str, text: &str) -> Option<String> {
    refusal(alone, source, text, Path::new("S.lean"))
}

#[test]
fn a_spec_lean_accepts_is_usable() {
    let alone = LeanResult {
        success: true,
        ..LeanResult::default()
    };
    assert_eq!(told(&alone, "a\n", "a\n"), None);
}

#[test]
fn an_error_is_placed_in_the_file_that_holds_it() {
    let alone = said("boom\n\nnote", 2, "");
    assert_eq!(
        told(&alone, "a\nb\n", "a\nb\n").as_deref(),
        Some("Lean rejected the spec: S.lean:2:4\nboom")
    );
}

#[test]
fn an_error_in_what_formal_adds_to_a_machine_has_no_line() {
    let refusal = told(&said("boom", 9, ""), "a\nb\nrun", "a\nb\n");
    assert_eq!(
        refusal.as_deref(),
        Some("Lean rejected the spec: S.lean\nboom")
    );
}

#[test]
fn an_error_in_a_spec_with_imports_is_not_blamed_on_one_file() {
    let refusal = told(&said("boom", 1, ""), "other\na\n", "import Spec.X\na\n");
    assert_eq!(
        refusal.as_deref(),
        Some("Lean rejected the spec: S.lean or a spec it imports\nboom")
    );
}

#[test]
fn a_keyword_used_as_a_name_comes_with_its_hint() {
    let error = "unexpected token 'at'; expected command";
    let refusal = told(&said(error, 2, ""), "a\nb\n", "a\nb\n");
    assert_eq!(
        refusal.as_deref(),
        Some(
            "Lean rejected the spec: S.lean:2:4\nunexpected token 'at'; expected command\n\
                 hint: The token in the error is a Lean keyword. A keyword such as `at`, `from`, \
                 `have`, `show`, `by`, `fun`, `end`, `in`, `do`, `with` or `where` cannot name a \
                 field, a parameter or a constructor argument. When you chose it as a name, rename it."
        )
    );
}

#[test]
fn a_crash_is_not_a_rejection() {
    for alone in [
        said(UNAUDITED, 1, "bwrap: no permission"),
        said("timeout", 0, "Lean verification timed out after 40s"),
        LeanResult {
            output: "Could not run Lean".to_string(),
            ..LeanResult::default()
        },
    ] {
        let refusal = told(&alone, "a\n", "a\n").expect("it is refused");
        assert_eq!(
            refusal,
            format!("could not run Lean on the spec: {}", alone.output)
        );
    }
}
