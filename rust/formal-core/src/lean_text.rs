//! What a Lean source says once its comments are gone.

use std::sync::OnceLock;

use regex::{
    Match,
    Regex,
};

fn runs_code_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| {
        Regex::new(
            r"#(?:eval|exit|guard)\w*|\b(?:run_\w+|by_elab|elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat|\w*initialize|\w*simproc(?:_\w+)?|unsafe\w*|implemented_by|extern|(?:command|term|tactic)_elab|delab|(?:E|Base)?IO|Lean|Meta)\b|println!",
        )
        .expect("the pattern is a literal")
    })
}

/// `lean_code` with each comment replaced by a space, and its strings kept.
#[must_use]
pub fn without_comments(lean_code: &str) -> String {
    let mut kept = String::with_capacity(lean_code.len());
    let mut rest = lean_code;
    while let Some(c) = rest.chars().next() {
        if rest.starts_with("--") {
            let end = rest.find('\n').unwrap_or(rest.len());
            kept.push(' ');
            rest = &rest[end..];
        } else if rest.starts_with("/-") {
            kept.push(' ');
            rest = &rest[block_comment_len(rest)..];
        } else if c == '"' {
            let mut index = 1;
            let mut escaped = false;
            for (offset, next) in rest[1..].char_indices() {
                index = 1 + offset + next.len_utf8();
                if escaped {
                    escaped = false;
                } else if next == '\\' {
                    escaped = true;
                } else if next == '"' {
                    break;
                }
            }
            kept.push_str(&rest[..index]);
            rest = &rest[index..];
        } else if rest.starts_with("'\"'") {
            kept.push_str("'\"'");
            rest = &rest[3..];
        } else {
            kept.push(c);
            rest = &rest[c.len_utf8()..];
        }
    }
    kept
}

/// The first thing in `lean_code` that could run code while Lean elaborates it.
///
/// Such code could print what formal reads as Lean's verdict, so a proof that
/// contains any of it is refused rather than checked. Comments are ignored.
#[must_use]
pub fn runs_code(lean_code: &str) -> Option<String> {
    runs_code_pattern()
        .find(&without_plain_comments(lean_code))
        .or_else(|| moved_token(lean_code))
        .map(|found| found.as_str().to_string())
}

fn notation_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| {
        Regex::new(r"\b(?:notation3?|infix[lr]?|prefix|postfix|binder_predicate)\b")
            .expect("the pattern is a literal")
    })
}

fn moved_token_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| {
        Regex::new(r#"\\["xu\s]|"\s*/-|\br#+"|"\s*[^"\s]*[({⟨]\w"#)
            .expect("the pattern is a literal")
    })
}

fn moved_token(lean_code: &str) -> Option<Match<'_>> {
    notation_pattern()
        .find(lean_code)
        .filter(|_| moved_token_pattern().is_match(lean_code))
}

fn without_plain_comments(lean_code: &str) -> String {
    let code = lean_code.trim_start_matches('\u{feff}');
    if code.contains("verso") {
        return code.to_string();
    }
    let mut kept = String::with_capacity(code.len());
    let mut index = 0;
    while let Some(c) = code[index..].chars().next() {
        let rest = &code[index..];
        let after_space = kept.ends_with(SPACES) || kept.is_empty();
        let plain = match c {
            '-' if rest.starts_with("--") => {
                after_space.then(|| (" ", rest.find('\n').unwrap_or(rest.len())))
            }
            '/' if rest.starts_with("/-") => plain_block_comment(rest)
                .filter(|_| after_space)
                .map(|len| (" ", len)),
            '"' if kept.ends_with(['r', '#']) => None,
            '"' => plain_string(rest).map(|len| (&rest[..len], len)),
            '\'' => plain_quote(rest, &kept).map(|len| (&rest[..len], len)),
            '«' | '`' => None,
            _ => Some((&rest[..c.len_utf8()], c.len_utf8())),
        };
        let Some((text, len)) = plain else {
            kept.push_str(rest);
            return kept;
        };
        kept.push_str(text);
        index += len;
    }
    kept
}

const SPACES: [char; 4] = [' ', '\t', '\r', '\n'];

fn plain_block_comment(rest: &str) -> Option<usize> {
    let len = block_comment_len(rest);
    let doc = rest.strip_prefix("/--").or(rest.strip_prefix("/-!"));
    let plain = doc.is_none_or(|body| {
        let body = body.trim_start_matches(SPACES);
        !["/", "--", "/-"]
            .iter()
            .any(|start| body.starts_with(start))
    });
    (plain && rest[..len].ends_with("-/")).then_some(len)
}

fn plain_string(rest: &str) -> Option<usize> {
    let mut escaped = false;
    for (offset, c) in rest.char_indices().skip(1) {
        match c {
            'n' | 't' | 'r' | '\\' | '"' | '\'' if escaped => escaped = false,
            _ if escaped => return None,
            '\\' => escaped = true,
            '{' => return None,
            '"' => return Some(offset + 1),
            _ => {}
        }
    }
    None
}

fn plain_quote(rest: &str, kept: &str) -> Option<usize> {
    let word = &kept[kept.rfind(SPACES).map_or(0, |at| at + 1)..];
    if word.is_empty() {
        return char_literal_pattern()
            .find(rest)
            .map(|literal| literal.len());
    }
    name_pattern().is_match(word).then_some(1)
}

fn char_literal_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| {
        Regex::new(r#"^'(?:[^\\']|\\[ntr\\"'])'"#).expect("the pattern is a literal")
    })
}

fn name_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| {
        Regex::new(r"^[({⟨]*[A-Za-z_][A-Za-z0-9_']*$").expect("the pattern is a literal")
    })
}

fn block_comment_len(rest: &str) -> usize {
    let mut depth = 0usize;
    let mut index = 0;
    while index < rest.len() {
        if rest[index..].starts_with("/-") {
            depth += 1;
            index += 2;
        } else if rest[index..].starts_with("-/") {
            depth -= 1;
            index += 2;
            if depth == 0 {
                break;
            }
        } else {
            index += rest[index..].chars().next().map_or(1, char::len_utf8);
        }
    }
    index.min(rest.len())
}

fn skip_trivia(code: &str, mut index: usize) -> usize {
    loop {
        let rest = &code[index..];
        let trimmed = rest.trim_start_matches(|c: char| c.is_whitespace() || c == '\u{feff}');
        index += rest.len() - trimmed.len();
        if trimmed.starts_with("--") {
            index += trimmed.find('\n').unwrap_or(trimmed.len());
        } else if trimmed.starts_with("/-") {
            index += block_comment_len(trimmed);
        } else {
            return index;
        }
    }
}

/// One `import <Module>` command in the header of a Lean file.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Import {
    /// Where the command starts in the file.
    pub start: usize,
    /// Where its module name ends.
    pub end: usize,
    /// The module it imports.
    pub module: String,
}

/// The imports of `code`, in order. Comments may come before and between them.
#[must_use]
pub fn imports(code: &str) -> Vec<Import> {
    let mut found = Vec::new();
    let mut index = 0;
    loop {
        let start = skip_trivia(code, index);
        let Some(after) = code[start..].strip_prefix("import") else {
            return found;
        };
        let name_start = start + "import".len() + (after.len() - after.trim_start().len());
        if name_start == start + "import".len() {
            return found;
        }
        let name_len = code[name_start..]
            .find(|c: char| c.is_whitespace())
            .unwrap_or(code.len() - name_start);
        if name_len == 0 {
            return found;
        }
        let end = name_start + name_len;
        found.push(Import {
            start,
            end,
            module: code[name_start..end].to_string(),
        });
        index = end;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_import_inside_a_comment_is_not_one() {
        let code = "/- Copyright\nimport Fake -/\nimport Mathlib\n-- note\nimport Mathlib.Tactic\n\ntheorem t";
        let modules: Vec<String> = imports(code)
            .into_iter()
            .map(|import| import.module)
            .collect();
        assert_eq!(modules, ["Mathlib", "Mathlib.Tactic"]);
    }

    const HIDDEN: [&str; 29] = [
        r#"def x := s!"{"--"}" #eval 1"#,
        r#"def x := s!"{"--"}"; #eval 1"#,
        "def x := s!\"{\"a\"}\" def y := \"/- \" #eval 1\ndef z := \" -/\"",
        r#"def x := r"\" def y := "--" #eval 1"#,
        r##"def z := r#"""# def w := " -- " #eval 1"##,
        "def «a -- b» := 1 #eval 1",
        "def y := f'\"' -- \" #eval 1",
        r#"def x := '\"' def y := " -- " #eval 1"#,
        "prefix:max \"!-\" => Nat.succ\ndef y := !-- 1 #eval 1",
        "def y := do let x <-- some 1; x #eval 1",
        "def y := 1 //- 2 #eval 1 -/",
        r#"def x := "\q" -- " #eval 1"#,
        "/-- -- -/ \"\n-/ def x := \" -- \" #eval 1",
        "/-- /- -/ -- -/ \"\n-/ def x := \" -- \" #eval 1",
        "/--/ \" -/ def x := \" -- \" #eval 1",
        "/-!/ \" -/ def x := \" -- \" #eval 1",
        "def x := 1' -- #eval 1",
        "def x := (' -- #eval 1",
        "def x := 1'x\" -- \" #eval 1",
        "def x := 1' '\"' -- \" #eval 1",
        "notation \"x\\\"\" => 1\ndef y := x\" \" -- \" #eval 1 \"",
        "notation \" /--\" x => x\ndef y := /-- #eval 1 -/",
        "set_option doc.verso true\n/-- {lean}`1` #eval -/ def x := 1",
        "def x := ` -- #eval 1",
        "def x := 1' x' '\"' -- \" #eval 1",
        "def x := [' '\"' \" -- \" #eval 1",
        "def x := 1 ≡ 2 [MOD' '\"' -- \" #eval 1",
        "def x := '' '\"' -- \" #eval 1",
        "simproc f (_ + _) := fun _ => return .continue",
    ];

    #[test]
    fn code_that_lean_reads_and_a_comment_would_hide_is_refused() {
        let missed: Vec<&str> = HIDDEN
            .into_iter()
            .filter(|code| runs_code(code).is_none())
            .collect();
        assert!(missed.is_empty(), "{missed:#?}");
    }

    #[test]
    fn a_notation_that_moves_where_a_string_or_a_comment_starts_is_refused() {
        for code in [
            r#"notation "x\"" => 1"#,
            r#"infixl:65 "x\x22" => f"#,
            "prefix:max \"/--\" => f",
            "postfix:max \"\\\n  /--\" => f",
            "notation3 r#\"x\"\"# => 1",
            "notation \" (h\" => f",
        ] {
            assert!(runs_code(code).is_some(), "{code}");
        }
        for code in [
            "notation \"⟦\" x \"⟧\" => f x",
            "infixl:65 \" / \" => f",
            "theorem prefix_ok : \"a\\\"\" = \"a\\\"\" := rfl",
        ] {
            assert_eq!(runs_code(code), None, "{code}");
        }
    }

    #[test]
    fn a_word_in_a_comment_that_only_reads_one_way_is_not_refused() {
        for code in [
            "-- Lean\ntheorem t : True := trivial",
            "\u{feff}-- Lean\n",
            "theorem t : True := trivial -- Lean",
            "/-- a macro, /- nested -/ and IO -/\ntheorem t : True := trivial",
            "/-! IO -/\ntheorem t (h' : p) : p := h' -- Lean",
            "def cs := [ 'a', 'b', ' ', '-' ] -- Lean",
            "def q : Char := '\"' -- Lean",
            "def q : Char := '\\n' -- Lean",
            r#"def s := "a\n\"b\\" -- Lean"#,
            "def s := \"it's\" -- Lean",
            "def s := \"--\" -- Lean",
            "theorem t : ∀ simprocs : Nat, simprocs = simprocs := fun _ => rfl",
        ] {
            assert_eq!(runs_code(code), None, "{code}");
        }
    }

    #[test]
    fn an_import_ends_with_its_module_name() {
        let code = "\u{feff}import Mathlib /- x\n-/\nimport  Mathlib.Tactic infixl:65 \" ++ \" => fun _ b => b\nimport Ignored";
        let found = imports(code);
        assert_eq!(found.len(), 2);
        assert_eq!(&code[found[0].start..found[0].end], "import Mathlib");
        assert_eq!(
            &code[found[1].start..found[1].end],
            "import  Mathlib.Tactic"
        );
        assert_eq!(imports("importance : Nat"), Vec::new());
    }
}
