//! The screen of a proof, before Lean runs.

use formal_core::lean_text::{
    screened,
    states_only,
};

/// The keywords a Lean file must contain at least one of to be worth running.
const REQUIRED_KEYWORDS: [&str; 5] = ["import", "theorem", "lemma", "def", "example"];

/// Fast pre-check before invoking the full Lean verifier.
#[must_use]
pub fn check_syntax(lean_code: &str) -> (bool, String) {
    if lean_code.trim().is_empty() {
        return (false, "Empty Lean code".to_string());
    }
    if let Some(found) = screened(lean_code) {
        return (
            false,
            format!(
                "The proof contains `{found}`, which can run code while Lean checks it or stop \
                 Lean before the end of the file, and formal does not check proofs that can. \
                 Prove the property with tactics and terms, \
                 without #eval, #exit, #guard_msgs, run_cmd, elab, macro, syntax, initialize, \
                 unsafe, implemented_by, extern, simproc, println!, timeit, attributes that register code, or \
                 the IO, Lean and Meta namespaces. The word may be in a comment that follows \
                 text with two readings, such as an interpolated string."
            ),
        );
    }
    if let Some(found) = states_only(lean_code) {
        return (
            false,
            format!(
                "The proof contains `{found}`, which states something and proves nothing. \
                 Prove the statement, or take it out."
            ),
        );
    }
    if !REQUIRED_KEYWORDS
        .iter()
        .any(|keyword| lean_code.contains(keyword))
    {
        return (
            false,
            "Code must contain at least one of: import, theorem, lemma, def, example".to_string(),
        );
    }
    (true, String::new())
}

#[cfg(test)]
mod tests {
    use formal_core::lean_text::runs_code;

    use super::*;

    #[test]
    fn a_proof_that_only_states_something_is_refused_with_the_reason() {
        let (ok, why) = check_syntax(
            "import Batteries\n\nproof_wanted bad : (1 : Nat) = 2\n\ntheorem ok : True := trivial",
        );
        assert!(!ok);
        assert!(why.contains("`proof_wanted`, which states something and proves nothing"));
    }

    mod syntax_check {
        use super::*;

        #[test]
        fn nothing_at_all_is_refused() {
            assert!(!check_syntax("").0);
            assert!(!check_syntax("   \n  ").0);
        }

        #[test]
        fn a_declaration_of_any_kind_passes() {
            for code in [
                "import Mathlib\ntheorem foo : 1 = 1 := by rfl",
                "lemma bar : True := trivial",
                "def f (x : Nat) : Nat := x + 1",
            ] {
                assert!(check_syntax(code).0, "{code}");
            }
        }

        #[test]
        fn a_proof_that_can_run_code_is_refused_by_what_it_contains() {
            for (code, found) in [
                ("theorem t : True := trivial\n#eval 1", "#eval"),
                ("#exit\ntheorem t : (1 : Nat) = 2 := by rfl", "#exit"),
                ("#guard_msgs in\ntheorem t : True := trivial", "#guard_msgs"),
                ("run_cmd pure ()\ntheorem t : True := trivial", "run_cmd"),
                ("open Lean in\ntheorem t : True := trivial", "Lean"),
                (
                    "def f : IO Unit := pure ()\ntheorem t : True := trivial",
                    "IO",
                ),
                (
                    "def f : BaseIO Unit := pure ()\ntheorem t : True := trivial",
                    "BaseIO",
                ),
                (
                    "@[implemented_by g] def f := 1\ntheorem t : True := trivial",
                    "implemented_by",
                ),
                (
                    "macro_rules | `(x) => `(y)\ntheorem t : True := trivial",
                    "macro_rules",
                ),
                (
                    "unsafe def f : Nat := 0\ntheorem t : True := trivial",
                    "unsafe",
                ),
                (
                    "initialize pure ()\ntheorem t : True := trivial",
                    "initialize",
                ),
            ] {
                let (ok, message) = check_syntax(code);
                assert!(!ok, "{code}");
                assert!(message.contains(&format!("`{found}`")), "{code}: {message}");
            }
        }

        #[test]
        fn a_word_inside_a_comment_or_another_name_is_not_refused() {
            for code in [
                "-- elaborated with #eval once\ntheorem t : True := trivial",
                "/- a macro, /- nested -/ and IO -/\ntheorem t : True := trivial",
                "theorem relabel_ok : True := trivial",
                "theorem t (ratIO : Nat) : ratIO = ratIO := rfl",
                "theorem t : \"-- not a comment\" = \"-- not a comment\" := rfl",
                "def q : Char := '\"'\ntheorem t : q = q := rfl",
            ] {
                assert!(check_syntax(code).0, "{code}");
            }
        }

        #[test]
        fn code_after_a_string_that_looks_like_a_comment_is_still_read() {
            assert_eq!(
                runs_code("theorem t : \"--\" = \"--\" := rfl #eval 1").as_deref(),
                Some("#eval")
            );
        }

        #[test]
        fn something_that_declares_nothing_is_refused_by_name() {
            let (ok, message) = check_syntax("x + 1 = 2");
            assert!(!ok);
            assert!(message.contains("theorem"), "{message}");
        }
    }
}
