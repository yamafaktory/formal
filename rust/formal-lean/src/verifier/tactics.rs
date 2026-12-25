//! The proofs formal writes in place of one that failed, and the tactic Lean suggests.

use std::sync::OnceLock;

use formal_core::{
    lean_text,
    pystr,
};
use regex::Regex;

/// Tried before asking anyone to write a proof, each marked with whether it needs Mathlib.
///
/// Ordered fastest-first: `rfl` (instant), `omega` (linear Nat/Int), `norm_num`
/// (numeric), `linarith`/`ring` (rational and real arithmetic — the usual
/// modelling of floats), `decide` (finite decidable), `simp`, `simp_all` (which
/// also rewrites with the hypotheses) and `grind`, then `positivity` and
/// `nlinarith`, the slowest.
///
/// Each alternative is followed by `done`: `first` commits to whichever branch
/// succeeds, and `norm_num` and `simp` succeed by making progress without closing
/// the goal, which would shadow every later alternative.
///
/// A Mathlib tactic in a file without Mathlib is a parse error, which fails the
/// whole chain, so a file without Mathlib gets only the others.
const AUTO_TACTIC_STEPS: [(&str, bool); 11] = [
    ("rfl", false),
    ("omega", false),
    ("norm_num", true),
    ("linarith", true),
    ("ring", true),
    ("decide", false),
    ("simp", false),
    ("simp_all", false),
    ("grind", false),
    ("positivity", true),
    ("nlinarith", true),
];

/// The tactic chain, as it is written into a proof, for a file with or without Mathlib.
#[must_use]
pub fn auto_tactics(mathlib: bool) -> &'static str {
    static CORE: OnceLock<String> = OnceLock::new();
    static MATHLIB: OnceLock<String> = OnceLock::new();
    let cell = if mathlib { &MATHLIB } else { &CORE };
    cell.get_or_init(|| {
        let alternatives: Vec<String> = AUTO_TACTIC_STEPS
            .iter()
            .filter(|(_, needs_mathlib)| mathlib || !needs_mathlib)
            .map(|(step, _)| format!("({step}; done)"))
            .collect();
        format!("first | {}", alternatives.join(" | "))
    })
}

/// Whether `lean_code` imports all of Mathlib, or all of its tactics.
#[must_use]
pub fn imports_mathlib(lean_code: &str) -> bool {
    lean_text::imports(lean_code)
        .iter()
        .any(|import| import.module == "Mathlib" || import.module == "Mathlib.Tactic")
}

fn declaration_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| {
        Regex::new(r"(?m)^\s*(theorem|lemma|def|example|instance|abbrev)\b")
            .expect("the pattern is a literal")
    })
}

/// Swap a caller-written proof for `tactic`, or nothing if that would mean guessing.
///
/// Only a single proof is rewritten, and only when nothing follows it — anything
/// else would require knowing where one declaration ends and the next begins.
#[must_use]
pub fn replace_proof(lean_code: &str, tactic: &str) -> Option<String> {
    if lean_code.matches(":= by").count() != 1 {
        return None;
    }
    let (head, tail) = lean_code.split_once(":= by")?;
    if declaration_pattern().is_match(tail) {
        return None;
    }
    Some(format!("{head}:= by {tactic}\n"))
}

/// Worth trying before asking for another proof: the chain closes `rfl`,
/// arithmetic and `simp` goals.
#[must_use]
pub fn as_auto_tactic_attempt(lean_code: &str) -> Option<String> {
    replace_proof(lean_code, auto_tactics(imports_mathlib(lean_code)))
}

/// `exact?` searches Mathlib for a term closing the goal, and names what it finds.
///
/// Where the tactic chain guesses from a fixed list, this retrieves — which is the
/// failure that dominates in practice: not a wrong tactic, but not knowing which
/// lemma exists.
#[must_use]
pub fn as_premise_search(lean_code: &str) -> Option<String> {
    replace_proof(lean_code, "exact?")
}

fn suggestion_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| {
        Regex::new(r"Try this:\s*(?:\[[^\]]*\]\s*)?(.+)").expect("the pattern is a literal")
    })
}

/// Pull the tactic out of Lean's `Try this:` suggestion.
#[must_use]
pub fn suggested_tactic(output: &str) -> Option<String> {
    for line in output.lines() {
        let data = serde_json::from_str::<serde_json::Value>(line)
            .ok()
            .and_then(|parsed| {
                parsed
                    .get("data")
                    .and_then(|d| d.as_str())
                    .map(ToString::to_string)
            })
            .unwrap_or_else(|| line.to_string());
        let Some(found) = suggestion_pattern().captures(&data) else {
            continue;
        };
        // `trim_matches` takes a set of characters, not a suffix — trimming "\n"
        // that way would eat a trailing n from `exact Nat.le_refl n`.
        let tactic = pystr::splitlines(&found[1])
            .first()
            .map_or_default(|first| first.trim().trim_matches('"').trim().to_string());
        if !tactic.is_empty() {
            return Some(tactic);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    mod rewriting {
        use super::*;

        #[test]
        fn a_single_proof_body_is_replaced() {
            let code =
                "import Mathlib\n\ntheorem t (a b : Rat) (h : a <= b) : a <= b := by\n  exact h\n";
            let result = as_auto_tactic_attempt(code).expect("one proof and nothing after it");
            assert!(result.starts_with(
                "import Mathlib\n\ntheorem t (a b : Rat) (h : a <= b) : a <= b := by first |"
            ));
            assert!(!result.contains("exact h"));
        }

        #[test]
        fn the_definitions_above_the_theorem_are_kept() {
            let code = "import Mathlib\n\ndef clamp (x : Rat) : Rat := x\n\ntheorem t : True := by\n  trivial\n";
            let result = as_auto_tactic_attempt(code).expect("one proof");
            assert!(result.contains("def clamp (x : Rat) : Rat := x"));
        }

        #[test]
        fn two_proofs_are_refused() {
            assert_eq!(
                as_auto_tactic_attempt(
                    "theorem a : True := by trivial\n\ntheorem b : True := by trivial\n"
                ),
                None
            );
        }

        #[test]
        fn a_declaration_after_the_proof_is_refused() {
            assert_eq!(
                as_auto_tactic_attempt(
                    "theorem t : True := by\n  trivial\n\ndef after : Nat := 1\n"
                ),
                None
            );
        }

        #[test]
        fn no_proof_at_all_is_refused() {
            assert_eq!(
                as_auto_tactic_attempt("import Mathlib\n\ndef f : Nat := 1\n"),
                None
            );
        }

        #[test]
        fn a_file_with_mathlib_gets_its_tactics() {
            let result =
                as_auto_tactic_attempt("import Mathlib\n\ntheorem t : True := by trivial\n")
                    .expect("one proof");
            assert!(result.contains("(linarith; done)"), "{result}");
            assert!(result.contains("(nlinarith; done)"), "{result}");
            assert!(result.contains("(grind; done)"), "{result}");
        }

        #[test]
        fn a_file_without_mathlib_gets_no_mathlib_tactic() {
            let result =
                as_auto_tactic_attempt("theorem t : True := by trivial\n").expect("one proof");
            assert!(result.contains("(omega; done)"), "{result}");
            assert!(result.contains("(grind; done)"), "{result}");
            for (step, needs_mathlib) in AUTO_TACTIC_STEPS {
                if needs_mathlib {
                    assert!(!result.contains(&format!("({step}; done)")), "{result}");
                }
            }
        }

        #[test]
        fn only_all_of_mathlib_or_all_of_its_tactics_counts_as_mathlib() {
            assert!(imports_mathlib(
                "import Mathlib\ntheorem t : True := trivial"
            ));
            assert!(imports_mathlib("/- c -/\nimport Mathlib.Tactic\n"));
            assert!(!imports_mathlib("import Mathlib.Tactic.Linarith\n"));
            assert!(!imports_mathlib(
                "-- import Mathlib\ntheorem t : True := trivial"
            ));
        }

        #[test]
        fn premise_search_replaces_the_proof_with_a_search() {
            let code = "import Mathlib\n\ntheorem t (a b : List Char) : a <+: (a ++ b) := by\n  exact rfl\n";
            let result = as_premise_search(code).expect("one proof");
            assert!(result.trim_end().ends_with(":= by exact?"), "{result}");
        }

        #[test]
        fn replace_proof_accepts_any_tactic() {
            let result = replace_proof("theorem t : True := by\n  sorry\n", "exact trivial")
                .expect("one proof");
            assert!(
                result.trim_end().ends_with(":= by exact trivial"),
                "{result}"
            );
        }
    }

    mod suggestions {
        use super::*;

        fn line(data: &str) -> String {
            serde_json::json!({ "severity": "information", "data": data }).to_string()
        }

        #[test]
        fn the_bracketed_form_lean_emits_is_parsed() {
            let out = line("Try this:\n [apply] exact List.prefix_append a b");
            assert_eq!(
                suggested_tactic(&out).as_deref(),
                Some("exact List.prefix_append a b")
            );
        }

        #[test]
        fn a_plain_suggestion_is_parsed() {
            assert_eq!(
                suggested_tactic(&line("Try this: exact Nat.le_refl n")).as_deref(),
                Some("exact Nat.le_refl n")
            );
        }

        #[test]
        fn a_line_that_is_not_json_is_read_as_itself() {
            assert_eq!(
                suggested_tactic("Try this: exact foo").as_deref(),
                Some("exact foo")
            );
        }

        #[test]
        fn nothing_suggested_is_nothing_returned() {
            assert_eq!(suggested_tactic(&line("unsolved goals ⊢ False")), None);
            assert_eq!(suggested_tactic(""), None);
        }

        #[test]
        fn the_first_suggestion_wins() {
            let out = format!(
                "{}\n{}",
                line("Try this: exact first"),
                line("Try this: exact second")
            );
            assert_eq!(suggested_tactic(&out).as_deref(), Some("exact first"));
        }

        #[test]
        fn a_unicode_line_separator_before_a_suggestion_keeps_the_message_whole() {
            let out = line("the goal\u{2028}Try this: exact h");
            assert_eq!(suggested_tactic(&out).as_deref(), Some("exact h"));
        }

        #[test]
        fn only_the_first_line_of_a_suggestion_is_taken() {
            let out = line("Try this:\n [apply] exact foo bar\nsome trailing noise");
            assert_eq!(suggested_tactic(&out).as_deref(), Some("exact foo bar"));
        }
    }
}
