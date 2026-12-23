//! What a Lean source says once its comments are gone.

use std::sync::OnceLock;

use regex::Regex;

const COMMANDS: &str = "eval|exit|guard|lint|html|widget|sample|test|formal_mutate|formal_separate|formal_try|formal_fold";

const WORDS: &str = r"run_\w+|by_elab|elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat|\w*initialize|\w*simproc(?:_\w+)?|unsafe\w*|implemented_by|extern|(?:command|term|tactic)_elab|delab|(?:E|Base)?IO|Lean|Elab|Qq|ProofWidgets|env_linter|timeit|type_of%|eval%|println!|dbg_trace\w*|include_str";

fn runs_code_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| {
        let start = r"(?:\b|[^\x00-\x7f]|(?:^|[^\w'])[0-9]\w*?)";
        let end = r"(?:\b|[^\x00-\x7f])";
        let attribute = r#"(?:@\[|\battribute\s*\[)(?:"[^"]*"|\[[^\[\]]*\]|[^\[\]"])*?\b(?:(?:builtin_)?init|tactic|command_parser|term_parser|tactic_parser)\b"#;
        Regex::new(&format!(
            r"#(?:{COMMANDS})\w*|Mathlib\.«?Meta\b|\bMeta\.(?:NormNum|Positivity)\b|\b(?:open|namespace)\s+(?:[\w.]+[ \t]+)*Meta\b|{start}(?:{WORDS}){end}|{attribute}"
        ))
        .expect("the pattern is a literal")
    })
}

/// What each match of [`runs_code_pattern`] contains. It has no word boundary, because the regex
/// engine leaves its fast path for one in a text with a letter outside ASCII.
fn suspect_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| {
        Regex::new(&format!(r"#(?:{COMMANDS})|Meta|{WORDS}|@\[|attribute"))
            .expect("the pattern is a literal")
    })
}

fn running(text: &str) -> Option<regex::Match<'_>> {
    suspect_pattern()
        .is_match(text)
        .then(|| runs_code_pattern().find(text))
        .flatten()
}

/// `lean_code` with each comment replaced by a space, and its strings kept.
#[must_use]
pub fn without_comments(lean_code: &str) -> String {
    rewritten(lean_code, false)
}

pub(crate) fn without_strings(code: &str) -> String {
    rewritten(code, true)
}

fn rewritten(lean_code: &str, mask_strings: bool) -> String {
    let mask = |text: &str| -> String {
        text.chars()
            .map(|c| {
                if c == '\n' {
                    "\n".to_string()
                } else {
                    " ".repeat(c.len_utf8())
                }
            })
            .collect()
    };
    let mut kept = String::with_capacity(lean_code.len());
    let mut rest = lean_code;
    let mut after_name = false;
    while let Some(c) = rest.chars().next() {
        let raw = (mask_strings && !after_name)
            .then(|| raw_string_len(rest))
            .flatten();
        if rest.starts_with("--") {
            let end = rest.find('\n').unwrap_or(rest.len());
            kept.push(' ');
            rest = &rest[end..];
        } else if rest.starts_with("/-") {
            kept.push(' ');
            rest = &rest[closed_comment_len(rest).unwrap_or(rest.len())..];
        } else if let Some(index) = raw {
            kept.push_str(&mask(&rest[..index]));
            rest = &rest[index..];
        } else if c == '"' {
            let index = string_len(rest).unwrap_or(rest.len());
            if mask_strings {
                kept.push_str(&mask(&rest[..index]));
            } else {
                kept.push_str(&rest[..index]);
            }
            rest = &rest[index..];
        } else if rest.starts_with("'\"'") {
            kept.push_str("'\"'");
            rest = &rest[3..];
        } else if rest.starts_with("'\\\"'") {
            kept.push_str("'\\\"'");
            rest = &rest[4..];
        } else {
            kept.push(c);
            rest = &rest[c.len_utf8()..];
        }
        after_name = kept
            .chars()
            .next_back()
            .is_some_and(|last| last.is_alphanumeric() || last == '_' || last == '\'');
    }
    kept
}

fn raw_string_len(rest: &str) -> Option<usize> {
    let after = rest.strip_prefix('r')?;
    let hashes = after.len() - after.trim_start_matches('#').len();
    let body = after[hashes..].strip_prefix('"')?;
    let close = format!("\"{}", "#".repeat(hashes));
    let end = body.find(&close)?;
    Some(1 + hashes + 1 + end + close.len())
}

/// The first thing in `lean_code` that could run code while Lean elaborates it.
///
/// Such code could print what formal reads as Lean's verdict, so a proof that
/// contains any of it is refused rather than checked. Comments are ignored.
#[must_use]
pub fn runs_code(lean_code: &str) -> Option<String> {
    running(&blank_comments(lean_code)).map(|found| found.as_str().to_string())
}

fn wanted_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| {
        Regex::new("(?:theorem|proof|def|instance)_wanted").expect("the pattern is a literal")
    })
}

/// The first command in `lean_code` that states something and leaves its proof to someone else,
/// such as `proof_wanted` from Batteries. Lean reports no error for it.
#[must_use]
pub fn states_only(lean_code: &str) -> Option<String> {
    let code = blank_comments(lean_code);
    wanted_pattern()
        .find_iter(&code)
        .find(|found| !inside_a_name(&code, found.start(), found.end()))
        .map(|found| found.as_str().to_string())
}

/// Whether the text from `start` to `end` is a part of a longer name. A number ends where a letter
/// that it cannot hold starts, so text right after one is not.
fn inside_a_name(code: &str, start: usize, end: usize) -> bool {
    let goes_on = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '\'';
    let before = &code[..start];
    let before = before.strip_suffix('.').unwrap_or(before);
    let part = &before[before.trim_end_matches(goes_on).len()..];
    part.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        || code[end..].starts_with(goes_on)
}

fn own_command_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN
        .get_or_init(|| Regex::new(r"#formal_\w*|formal_maybe").expect("the pattern is a literal"))
}

/// What formal refuses in a proof or a spec: anything that [`runs_code`], and any command of
/// formal's own, which could keep Lean from reporting the command after it.
///
/// `formal_maybe` is the name that `#formal_maybe` had before 3.8.2. A proof that an older formal
/// kept in the cache can still hold it.
#[must_use]
pub fn screened(lean_code: &str) -> Option<String> {
    runs_code(lean_code).or_else(|| {
        own_command_pattern()
            .find(&blank_comments(lean_code))
            .map(|found| found.as_str().to_string())
    })
}

pub(crate) fn names_code(text: &str) -> bool {
    running(text).is_some()
}

/// `lean_code` with each comment blanked in place, up to the first text that can be read two ways.
#[must_use]
pub fn blank_comments(lean_code: &str) -> String {
    scanned(lean_code, false).kept
}

/// What a cache key digests of `lean_code`: its plain comments blanked, then its trailing spaces
/// and its blank lines dropped, except inside a string or a doc comment and after
/// the first text that can be read two ways. A space is the one blank Lean ignores anywhere, and
/// a carriage return only before a line feed: Lean refuses a tab and a lone carriage return.
#[must_use]
pub fn key_text(lean_code: &str) -> String {
    let Scanned {
        kept,
        strings,
        verbatim,
    } = scanned(lean_code, true);
    let in_string =
        |from: usize, to: usize| strings.iter().any(|&(start, end)| start < to && from < end);
    let mut lines = Vec::new();
    let mut start = 0;
    for line in kept.split_inclusive('\n') {
        let end = start + line.len();
        let body = line.strip_suffix('\n').unwrap_or(line);
        let ended = line.ends_with('\n');
        let trimmed = body
            .strip_suffix('\r')
            .filter(|_| ended)
            .unwrap_or(body)
            .trim_end_matches(' ');
        let sure = end <= verbatim && !in_string(start + trimmed.len(), end);
        if !sure {
            lines.push(body);
        } else if !trimmed.is_empty() {
            lines.push(trimmed);
        }
        start = end;
    }
    lines.join("\n")
}

struct Scanned {
    kept: String,
    strings: Vec<(usize, usize)>,
    verbatim: usize,
}

fn scanned(lean_code: &str, keep_docs: bool) -> Scanned {
    let code = lean_code;
    let mut kept = String::with_capacity(code.len());
    let mut strings = Vec::new();
    let mut index = 0;
    while let Some(c) = code[index..].chars().next() {
        let rest = &code[index..];
        let after_space = kept.is_empty() || kept.ends_with(SPACES) || kept == "\u{feff}";
        let (len, comment) = match c {
            '-' if rest.starts_with("--") => (
                after_space.then(|| rest.find('\n').unwrap_or(rest.len())),
                true,
            ),
            '/' if rest.starts_with("/-") => {
                (plain_block_comment(rest).filter(|_| after_space), true)
            }
            '"' if kept.ends_with(['r', '#']) => (None, false),
            '"' => (
                plain_string(rest, kept.trim_end().ends_with(['!', ']'])),
                false,
            ),
            '\'' => (plain_quote(rest, &kept, after_space), false),
            '«' | '`' => (None, false),
            _ => (Some(c.len_utf8()), false),
        };
        let Some(len) = len else {
            let verbatim = kept.len();
            kept.push_str(rest);
            return Scanned {
                kept,
                strings,
                verbatim,
            };
        };
        let doc = comment && keep_docs && (rest.starts_with("/--") || rest.starts_with("/-!"));
        if c == '"' || doc {
            strings.push((kept.len(), kept.len() + len));
        }
        if comment && !doc {
            kept.extend(
                rest[..len]
                    .chars()
                    .map(|c| if c == '\n' || c == '\r' { c } else { ' ' }),
            );
        } else {
            kept.push_str(&rest[..len]);
        }
        index += len;
    }
    let verbatim = kept.len();
    Scanned {
        kept,
        strings,
        verbatim,
    }
}

/// Whether `lean_code` ends inside a comment or a string.
#[must_use]
pub fn ends_open(lean_code: &str) -> bool {
    let mut rest = lean_code;
    while let Some(c) = rest.chars().next() {
        let len = if rest.starts_with("--") {
            rest.find('\n').unwrap_or(rest.len())
        } else if rest.starts_with("/-") {
            match closed_comment_len(rest) {
                Some(len) => len,
                None => return true,
            }
        } else if c == '"' {
            match string_len(rest) {
                Some(len) => len,
                None => return true,
            }
        } else if rest.starts_with("'\"'") {
            3
        } else if rest.starts_with("'\\\"'") {
            4
        } else {
            c.len_utf8()
        };
        rest = &rest[len..];
    }
    false
}

fn string_len(rest: &str) -> Option<usize> {
    let mut escaped = false;
    for (offset, c) in rest.char_indices().skip(1) {
        match c {
            _ if escaped => escaped = false,
            '\\' => escaped = true,
            '"' => return Some(offset + 1),
            _ => {}
        }
    }
    None
}

const SPACES: [char; 4] = [' ', '\t', '\r', '\n'];

fn plain_block_comment(rest: &str) -> Option<usize> {
    let len = closed_comment_len(rest)?;
    let doc = rest.strip_prefix("/--").or(rest.strip_prefix("/-!"));
    let plain = doc.is_none_or(|body| {
        let body = body.trim_start_matches(SPACES);
        !["/", "--", "/-"]
            .iter()
            .any(|start| body.starts_with(start))
    });
    plain.then_some(len)
}

fn plain_string(rest: &str, filled: bool) -> Option<usize> {
    let mut escaped = false;
    for (offset, c) in rest.char_indices().skip(1) {
        match c {
            'n' | 't' | 'r' | '\\' | '"' | '\'' if escaped => escaped = false,
            _ if escaped => return None,
            '\\' => escaped = true,
            '{' if filled => return None,
            '"' => return Some(offset + 1),
            _ => {}
        }
    }
    None
}

fn plain_quote(rest: &str, kept: &str, after_space: bool) -> Option<usize> {
    if after_space || kept.ends_with(['(', '[', ',', '⟨']) {
        return char_literal_pattern()
            .find(rest)
            .map(|literal| literal.len());
    }
    let next = rest[1..].chars().next();
    let in_name = kept.ends_with(|c: char| c.is_alphanumeric() || "_'!?".contains(c));
    (in_name && !matches!(next, Some('"' | '\\'))).then_some(1)
}

fn char_literal_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| {
        Regex::new(r#"^'(?:[^\\']|\\[ntr\\"'])'"#).expect("the pattern is a literal")
    })
}

fn closed_comment_len(rest: &str) -> Option<usize> {
    let mut depth = 1usize;
    let mut index = 2 + rest[2..].chars().next().map_or(0, char::len_utf8);
    while index < rest.len() {
        if rest[index..].starts_with("/-") {
            depth += 1;
            index += 2;
        } else if rest[index..].starts_with("-/") {
            depth -= 1;
            index += 2;
            if depth == 0 {
                return Some(index);
            }
        } else {
            index += rest[index..].chars().next().map_or(1, char::len_utf8);
        }
    }
    None
}

fn skip_trivia(code: &str, mut index: usize) -> usize {
    loop {
        let rest = &code[index..];
        let trimmed = rest.trim_start_matches(|c: char| c.is_whitespace() || c == '\u{feff}');
        index += rest.len() - trimmed.len();
        if trimmed.starts_with("--") {
            index += trimmed.find('\n').unwrap_or(trimmed.len());
        } else if trimmed.starts_with("/-") {
            index += closed_comment_len(trimmed).unwrap_or(trimmed.len());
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

fn module_name_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| {
        Regex::new(r"^[\p{L}_][\p{L}\p{N}_'!?]*(?:\.[\p{L}_][\p{L}\p{N}_'!?]*)*$")
            .expect("the pattern is a literal")
    })
}

/// Whether `name` is a module name and nothing else.
#[must_use]
pub fn is_module_name(name: &str) -> bool {
    module_name_pattern().is_match(name)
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
        let end = name_start + name_len;
        if !is_module_name(&code[name_start..end]) {
            return found;
        }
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

    fn lean_files(dir: &std::path::Path, found: &mut Vec<std::path::PathBuf>) {
        for entry in std::fs::read_dir(dir).expect("a readable directory") {
            let path = entry.expect("a readable entry").path();
            if path.is_dir() {
                lean_files(&path, found);
            } else if path.extension().is_some_and(|end| end == "lean") {
                found.push(path);
            }
        }
    }

    #[test]
    fn the_first_test_of_the_screen_lets_no_match_through() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut files = Vec::new();
        for dir in ["spec", "proofs", "tests/fixtures", "rust"] {
            lean_files(&root.join(dir), &mut files);
        }
        let texts = files
            .iter()
            .map(|path| std::fs::read_to_string(path).expect("readable"));
        let mut caught = 0;
        for text in texts {
            for line in text.lines().chain([text.as_str()]) {
                let found = runs_code_pattern().find(line).map(|found| found.range());
                caught += usize::from(found.is_some());
                assert_eq!(running(line).map(|found| found.range()), found, "{line}");
            }
        }
        assert!(caught > 100, "{caught}");
        for code in [
            "open Lean Meta",
            "Mathlib.«Meta»",
            "Meta.NormNum",
            "1run_cmd",
            "∀elab",
            "my_initialize",
            "BaseIO",
            "@[simp, builtin_init]",
            "attribute [local tactic] t",
        ] {
            assert!(runs_code_pattern().is_match(code), "{code}");
            assert!(running(code).is_some(), "{code}");
        }
    }

    #[test]
    fn a_key_text_drops_comments_trailing_spaces_and_blank_lines_outside_strings() {
        let code = "-- a note\ndef a := 1   \n\n  \n/- a block\n   comment -/\ndef b := 2 -- why\r\n \r\ndef c := 3\n";
        assert_eq!(key_text(code), "def a := 1\ndef b := 2\ndef c := 3");
        let doc = "/-- code: f -/\ndef f := 1\n";
        assert_eq!(key_text(doc), doc.trim_end());
        assert_ne!(key_text(doc), key_text(&doc.replace("/--", "/- ")));
        let indented = "theorem t : True := by\n  trivial\n";
        assert_eq!(key_text(indented), "theorem t : True := by\n  trivial");
    }

    #[test]
    fn a_doc_comment_runs_past_a_slash_right_after_it_opens_as_lean_reads_it() {
        let code = "/--/ def a := 1 -/\ndef b := 2\n";
        assert!(!without_comments(code).contains("def a"));
        assert!(without_comments(code).contains("def b"));
        assert!(ends_open("def b := 2\n/--/\n"));
    }

    #[test]
    fn a_key_text_keeps_the_blanks_lean_refuses() {
        for code in [
            "def a := 1\t\n",
            "def a := 1\n\t\n",
            "def a := 1\r  \n",
            "def a := 1\r",
        ] {
            assert_ne!(key_text(code), key_text("def a := 1\n"), "{code:?}");
        }
    }

    #[test]
    fn a_key_text_keeps_a_string_after_a_comment_with_wide_characters() {
        let wide = |inner: &str| key_text(&format!("/- →→→→→→ -/\ndef s := \"{inner}\"\n"));
        assert_ne!(wide("a\n\nb"), wide("a\nb"));
    }

    #[test]
    fn a_key_text_keeps_every_space_inside_a_string() {
        let code = "def s := \"a  \n\n  b \"  \ndef t := 1\n";
        assert_eq!(key_text(code), "def s := \"a  \n\n  b \"\ndef t := 1");
        let raw = "def r := r#\"x\n\n\"#\n\n-- after\n";
        assert_eq!(
            key_text(raw),
            "def r := r#\"x\n\n\"#\n\n-- after\n".trim_end_matches('\n')
        );
        let other = "def u := 1\u{a0}\n";
        assert_eq!(key_text(other), "def u := 1\u{a0}");
    }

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
            .filter(|code| runs_code(code).is_none() && blank_comments(code).contains("#eval"))
            .collect();
        assert!(missed.is_empty(), "{missed:#?}");
    }

    #[test]
    fn a_command_that_states_without_a_proof_is_named() {
        for command in [
            "theorem_wanted",
            "proof_wanted",
            "def_wanted",
            "instance_wanted",
        ] {
            for before in ["", "def x : Nat := 3"] {
                let code = format!("{before}{command} bad : (1 : Nat) = 2");
                assert_eq!(states_only(&code).as_deref(), Some(command), "{code}");
            }
            assert_eq!(states_only(&format!("-- {command}\n")), None);
        }
        for code in [
            "theorem is_wanted : True := trivial",
            "have : r.instance_wanted = false := h",
            "theorem my_proof_wanted_lemma : True := trivial",
            "theorem proof_wanted' : True := trivial",
        ] {
            assert_eq!(states_only(code), None, "{code}");
        }
        for before in ["a.1", "a.1.", "0x1f", "\u{2b0}", "'a'", "x y\u{b2}", ")"] {
            let code = format!("def x := {before}proof_wanted bad : (1 : Nat) = 2");
            assert_eq!(
                states_only(&code).as_deref(),
                Some("proof_wanted"),
                "{code}"
            );
        }
    }

    #[test]
    fn each_command_of_formal_is_refused_in_a_proof() {
        for command in [
            "#formal_maybe example : (1 : Nat) = 2 := by decide",
            "#formal_history \"m\" S step A init",
            "#formal_direct a b example : (1 : Nat) = 2 := by decide",
            "#formal_unsampled a example : (1 : Nat) = 2 := by decide",
            "#formal_missing deriving instance Repr for T",
            "#formal_searchable",
            "#formal_holds \"P.a\"",
        ] {
            let code = format!("import FormalLearn\n\n{command}\n\ntheorem ok : True := trivial");
            let named = command.split(' ').next();
            assert_eq!(screened(&code).as_deref(), named, "{code}");
            assert_eq!(
                screened(&format!("-- {command}\ntheorem ok : True := trivial")),
                None
            );
        }
        assert_eq!(screened("theorem t : p := by formal_ground"), None);
    }

    #[test]
    fn a_command_of_formal_right_after_another_token_is_refused_in_a_proof() {
        for before in ["3", "0b1", "s\u{1d9c}", "\u{2b0}", "x", ")"] {
            let code =
                format!("def x := {before}#formal_maybe example : (1 : Nat) = 2 := by decide");
            assert_eq!(screened(&code).as_deref(), Some("#formal_maybe"), "{code}");
            let older = code.replace('#', "");
            assert_eq!(screened(&older).as_deref(), Some("formal_maybe"), "{older}");
        }
    }

    #[test]
    fn the_command_that_runs_the_mutants_is_refused_in_a_proof() {
        let code = "import FormalMutate\n\ndef f (n : Nat) : Nat := n\ndef f.inputs := [1]\n#formal_mutate f";
        assert_eq!(runs_code(code).as_deref(), Some("#formal_mutate"));
        let code = "import FormalMutate\n\ndef f (n : Nat) : Nat := n\ndef f.formal_drawn := [1]\n#formal_separate f (fun _ => [2])";
        assert_eq!(runs_code(code).as_deref(), Some("#formal_separate"));
        assert_eq!(
            runs_code("#formal_fold run init step").as_deref(),
            Some("#formal_fold")
        );
    }

    #[test]
    fn the_command_that_drops_messages_is_refused_in_a_proof() {
        let code = "import FormalTrace\n\n#formal_try example : (1 : Nat) = 2 := by native_decide";
        assert_eq!(runs_code(code).as_deref(), Some("#formal_try"));
    }

    #[test]
    fn a_word_after_a_digit_or_a_letter_that_is_not_in_a_lean_name_is_refused() {
        for code in [
            "def x := 1run_cmd f",
            "def x := 0x1elab f",
            "érun_cmd f",
            "def x := y²IO",
        ] {
            assert!(runs_code(code).is_some(), "{code}");
        }
        for code in [
            "theorem x1elaborate : True := trivial",
            "def ratIO := 1",
            "def x2elab := 1",
        ] {
            assert_eq!(runs_code(code), None, "{code}");
        }
    }

    #[test]
    fn an_attribute_that_registers_code_is_refused_and_the_same_word_elsewhere_is_not() {
        for code in [
            "@[init] def boot := f",
            "@[simp, builtin_init] def boot := f",
            "@[deprecated \"]\", init] def boot := f",
            "@[simps [a], tactic Foo] def boot := f",
            "attribute [local tactic Foo] boot",
        ] {
            assert!(runs_code(code).is_some(), "{code}");
        }
        for code in [
            "@[simp] def init : State := s",
            "def all := [init, step init .inc]",
            "@[simp] theorem init_ok : init = s := rfl",
        ] {
            assert_eq!(runs_code(code), None, "{code}");
        }
    }

    #[test]
    fn a_blanked_comment_keeps_each_position() {
        let code = "a -- é x\n/- one\n/- two -/ -/ b /-- doc -/ c";
        let blank = blank_comments(code);
        assert_eq!(blank, "a       \n      \n             b            c");
        assert_eq!(blank.chars().count(), code.chars().count());
        assert_eq!(blank_comments(&blank), blank);
        for code in HIDDEN {
            assert_eq!(blank_comments(&blank_comments(code)), blank_comments(code));
        }
    }

    #[test]
    fn a_block_comment_ends_where_lean_ends_it() {
        assert_eq!(blank_comments("/-/- -/ x\n-/"), "        x\n-/");
        assert_eq!(blank_comments("/-/ -/ x"), "       x");
    }

    #[test]
    fn a_text_that_ends_in_a_comment_or_a_string_ends_open() {
        for code in [
            "x /- y",
            "x /-/",
            "/- /- -/",
            "def s := \"a",
            "def s := \"a\\\"",
        ] {
            assert!(ends_open(code), "{code}");
        }
        for code in [
            "x -- /- y",
            "/- /- -/ -/",
            "\"a\\\"\" '\"' '\\\"'",
            "\"/-\"",
        ] {
            assert!(!ends_open(code), "{code}");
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
            "def σ' := f (s.x') [h'] -- Lean",
            "theorem t : Nat.succ x₁' = y := by simp [a'] -- IO",
            "def q : Char := '\"' -- Lean",
            "def q : Char := '\\n' -- Lean",
            r#"def s := "a\n\"b\\" -- Lean"#,
            "def s := \"it's\" -- Lean",
            "def s := \"--\" -- Lean",
            "def cs := ['a', '\"'] -- Lean",
            "def s := \"{\\\"a\\\": 1}\" -- IO",
            "namespace Upload\nstructure Meta where\n  size : Nat\ndef Meta.ok := T.Meta",
            "theorem t : ∀ simprocs : Nat, simprocs = simprocs := fun _ => rfl",
        ] {
            assert_eq!(runs_code(code), None, "{code}");
        }
    }

    #[test]
    fn a_long_word_of_quotes_is_read_in_one_pass() {
        let long = "\"a'\"".repeat(100_000);
        let started = std::time::Instant::now();
        assert_eq!(blank_comments(&long), long);
        assert!(started.elapsed() < std::time::Duration::from_secs(5));
    }

    #[test]
    fn mathlib_s_own_extension_points_are_refused() {
        for code in [
            "open Mathlib.Meta",
            "open Mathlib Meta NormNum",
            "def f := Mathlib.Meta.NormNum.x",
            "namespace Mathlib\nnamespace Meta",
            "open Mathlib.«Meta»",
            "open Mathlib\ndef f := Meta.NormNum.x",
        ] {
            assert!(runs_code(code).is_some(), "{code}");
        }
    }

    #[test]
    fn an_import_that_is_more_than_a_module_name_is_not_one() {
        for code in [
            "import Init/-\n-/",
            "import A--b",
            "import A\"b",
            "import «A»",
            "import A.",
        ] {
            assert_eq!(imports(code), Vec::new(), "{code}");
        }
        assert_eq!(imports("import A.B_c'\n").len(), 1);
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
