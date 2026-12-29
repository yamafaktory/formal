//! How formal reads the text of a spec: its scopes, its commands and its declarations.

use std::{
    collections::HashMap,
    path::Path,
    sync::OnceLock,
};

use regex::Regex;

use crate::{
    lean_text::{
        blank_comments,
        without_comments,
        without_strings,
    },
    pystr,
    specs::SpecError,
};

pub(super) fn names(source: &str, wanted: &[&str]) -> bool {
    source
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .any(|word| wanted.contains(&word))
}

pub(super) const IDENTIFIER: &str = r"[\p{L}_][\p{L}\p{N}_'!?]*";

pub(super) fn pattern(
    cell: &'static OnceLock<Regex>,
    source: impl FnOnce() -> String,
) -> &'static Regex {
    cell.get_or_init(|| Regex::new(&source()).expect("the pattern is built from literals"))
}

fn namespace_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"^\s*namespace\s+({IDENTIFIER}(?:\.{IDENTIFIER})*)\s*$")
    })
}

fn section_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(
            r"^\s*(?:@\[[^\]]*\]\s*)?(?:public\s+)?(?:noncomputable\s+)?section(?:\s+({IDENTIFIER}(?:\.{IDENTIFIER})*))?\s*$"
        )
    })
}

pub(super) struct Scopes {
    pub(super) namespaces: Vec<String>,
    pub(super) blocks: Vec<(String, usize, usize)>,
    pub(super) closing: Vec<String>,
}

pub(super) fn only_namespace(path: &Path, mut found: Vec<String>) -> Result<String, SpecError> {
    if found.len() > 1 {
        return Err(SpecError::Namespaces {
            path: path.to_path_buf(),
            found,
        });
    }
    found
        .pop()
        .ok_or_else(|| SpecError::NoNamespace(path.to_path_buf()))
}

pub(super) fn scopes(masked: &str) -> Scopes {
    let mut namespaces: Vec<String> = Vec::new();
    let mut blocks: Vec<(String, usize, usize)> = Vec::new();
    let mut open: Option<(String, usize)> = None;
    let mut scopes: Vec<String> = Vec::new();
    let mut offset = 0;
    for line in masked.split_inclusive('\n') {
        let line_code = line.trim_end();
        if let Some(found) = namespace_pattern().captures(line_code) {
            let namespace = found[1].to_string();
            if !namespaces.contains(&namespace) {
                namespaces.push(namespace.clone());
            }
            open = Some((namespace, offset));
            scopes.clear();
        } else if let Some(found) = section_pattern().captures(line_code) {
            scopes.push(closer(found.get(1)));
        } else if mutual_pattern().is_match(line_code) {
            scopes.push(closer(None));
        } else if let Some(found) = scope_end_pattern().captures(line_code) {
            if scopes.last() == Some(&closer(found.get(1))) {
                scopes.pop();
            } else if let Some((namespace, start)) = open
                .take_if(|(open, _)| Some(open.as_str()) == found.get(1).map(|name| name.as_str()))
            {
                blocks.push((namespace, start, offset));
            }
        }
        offset += line.len();
    }
    let mut closing: Vec<String> = Vec::new();
    if let Some((namespace, start)) = open {
        blocks.push((namespace.clone(), start, masked.len()));
        closing.extend(scopes.into_iter().rev());
        closing.push(format!("end {namespace}"));
    }
    Scopes {
        namespaces,
        blocks,
        closing,
    }
}

fn mutual_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || r"^\s*mutual\s*$".to_string())
}

fn closer(name: Option<regex::Match<'_>>) -> String {
    name.map_or_else(
        || "end".to_string(),
        |name| format!("end {}", name.as_str()),
    )
}

fn scope_end_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"^\s*end(?:\s+({IDENTIFIER}(?:\.{IDENTIFIER})*))?\s*$")
    })
}

pub(super) fn identifier_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || format!(r"^{IDENTIFIER}$"))
}

pub(super) fn prop_definition_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        r"\b(def|abbrev)\s+([^\s:]+)\s*:\s*Prop\s*:=".to_string()
    })
}

macro_rules! command_prefix {
    () => {
        r"(?:(?:open|set_option)\s+[^\n]*?\s+in\s+)*"
    };
}

const COMMAND_PREFIX: &str = command_prefix!();

pub(super) const COMMAND_START: &str = r"(?m)(?:^|\s)";

pub(super) const DEFINITION: &str = concat!(
    command_prefix!(),
    r"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial)\s+)*(?:def|abbrev)\s+"
);

pub(super) fn command_prefix_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || format!(r"\A[ \t]*{COMMAND_PREFIX}\z"))
}

const THEOREM: &str = concat!(
    command_prefix!(),
    r"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec)\s+)*(?:theorem|lemma)\s+"
);

fn theorem_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"{COMMAND_START}{THEOREM}({IDENTIFIER}(?:\.{IDENTIFIER})*)")
    })
}

pub(super) fn definition_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"{COMMAND_START}{DEFINITION}({IDENTIFIER}(?:\.{IDENTIFIER})*)")
    })
}

pub(super) fn doc_comment_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || r"(?s)/--(.*?)-/".to_string())
}

pub(super) fn documented_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"\A\s*{DEFINITION}({IDENTIFIER}(?:\.{IDENTIFIER})*)")
    })
}

pub(super) fn code_line_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        r"(?m)^[ \t]*(?:filled )?code:[ \t]*(\S[^\n]*?)[ \t]*$".to_string()
    })
}

/// Each function of a model that `formal model` left unknown: an `opaque` under a doc comment
/// that says `gap:`.
pub(super) fn gaps(text: &str) -> Vec<String> {
    static GAP: OnceLock<Regex> = OnceLock::new();
    static OPAQUE: OnceLock<Regex> = OnceLock::new();
    let gap = pattern(&GAP, || r"(?:^|\s)gap:[ \t]*\S".to_string());
    let opaque = pattern(&OPAQUE, || {
        format!(r"\A\s*opaque\s+({IDENTIFIER}(?:\.{IDENTIFIER})*)")
    });
    doc_comment_pattern()
        .captures_iter(text)
        .filter(|found| gap.is_match(&found[1]))
        .filter_map(|found| {
            let after = &text[found.get(0)?.end()..];
            Some(opaque.captures(after)?[1].to_string())
        })
        .collect()
}

pub(super) fn definitions<'a>(
    code: &'a str,
    blocks: &[(String, usize, usize)],
) -> HashMap<&'a str, bool> {
    definition_pattern()
        .captures_iter(code)
        .filter_map(|found| {
            Some((
                found.get(1)?.as_str(),
                in_block(blocks, found.get(0)?.start()),
            ))
        })
        .collect()
}

pub(super) fn deriving(
    types: &[String],
    derived: &[(String, String)],
    classes: &[&str],
    scope: &str,
    namespace: &str,
) -> Vec<String> {
    let known = |declared: &str, class: &str| {
        let name = class.rsplit('.').next().unwrap_or(class);
        derived
            .iter()
            .any(|(by, derived)| by == declared && derived == name)
    };
    types
        .iter()
        .flat_map(|declared| {
            classes
                .iter()
                .filter(|class| !known(declared, class))
                .map(move |class| {
                    format!("{scope}deriving instance {class} for {namespace}.{declared}")
                })
        })
        .collect()
}

pub(super) fn in_block(blocks: &[(String, usize, usize)], at: usize) -> bool {
    blocks
        .iter()
        .any(|(_, start, end)| *start <= at && at < *end)
}

pub(super) fn found_in_block(
    pattern: &Regex,
    code: &str,
    blocks: &[(String, usize, usize)],
) -> bool {
    pattern
        .find_iter(code)
        .any(|whole| in_block(blocks, whole.start()))
}

pub(super) fn captured_in_block(
    pattern: &Regex,
    code: &str,
    blocks: &[(String, usize, usize)],
) -> Vec<String> {
    pattern
        .captures_iter(code)
        .filter(|found| {
            found
                .get(0)
                .is_some_and(|whole| in_block(blocks, whole.start()))
        })
        .map(|found| found[1].to_string())
        .collect()
}

pub(super) fn bounds_a_quantifier(text: &str) -> bool {
    static ARROW: OnceLock<Regex> = OnceLock::new();
    static QUANTIFIER: OnceLock<Regex> = OnceLock::new();
    let arrow = pattern(&ARROW, || r"=>|<?->|<-|\|>|<\||<;>".to_string());
    let quantifier = pattern(&QUANTIFIER, || r"[∀∃]|\b(?:forall|exists)\b".to_string());
    quantifier.is_match(text) && arrow.replace_all(text, " ").contains(['<', '≤', '>', '≥'])
}

pub(super) fn definitions_of<'a>(masked: &'a str, namespace: &str) -> Vec<(String, &'a str)> {
    static DEFINES: OnceLock<Regex> = OnceLock::new();
    let defines = pattern(&DEFINES, || format!(r"^\s*{DEFINITION}"));
    qualified_at(masked, named_declaration_pattern())
        .into_iter()
        .filter_map(|(name, at)| {
            let name = name.strip_prefix(namespace)?.strip_prefix('.')?.to_string();
            let text = declaration(masked, at);
            defines.is_match(text).then_some((name, text))
        })
        .collect()
}

pub(super) fn naming(
    declared: &[(String, &str)],
    namespace: &str,
    roots: Vec<String>,
) -> Vec<String> {
    let own = roots.len();
    let mut reaching = roots;
    let mut read = 0;
    while let Some(name) = reaching.get(read) {
        let named = Regex::new(&format!(
            r"(?:^|[^\w.'])(?:(?:_root_\.)?{}\.)?{}(?:[^\w.':\s]|\s+[^:\s]|\s*$)",
            regex::escape(namespace),
            regex::escape(name)
        ))
        .expect("the pattern is built from identifiers");
        let found: Vec<String> = declared
            .iter()
            .filter(|(other, text)| !reaching.contains(other) && named.is_match(text))
            .map(|(other, _)| other.clone())
            .collect();
        reaching.extend(found);
        read += 1;
    }
    reaching.split_off(own)
}

pub(super) fn declaration(code: &str, from: usize) -> &str {
    let rest = &code[from..];
    let first = rest.find('\n').map_or(rest.len(), |index| index + 1);
    let body: usize = rest[first..]
        .split_inclusive('\n')
        .take_while(|line| !ends_declaration(line))
        .map(str::len)
        .sum();
    &rest[..first + body]
}

fn ends_declaration(line: &str) -> bool {
    let line = pystr::strip(line);
    line.starts_with('#') || declaration_start_pattern().is_match(line)
}

fn declaration_start_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        r"^(?:@\[|(?:private|protected|noncomputable|partial|def|abbrev|theorem|lemma|instance|example|structure|inductive|class|namespace|section|end|open|variable|deriving|set_option|attribute|axiom|opaque|universe|mutual|notation|macro|syntax|local|scoped)\b)".to_string()
    })
}

pub(super) fn arguments(text: &str) -> Option<Vec<&str>> {
    let mut found = Vec::new();
    let mut depth = 0usize;
    let mut start = None;
    for (at, c) in text.char_indices() {
        match c {
            '(' | '[' | '⟨' | '{' => {
                depth += 1;
                start.get_or_insert(at);
            }
            ')' | ']' | '⟩' | '}' => depth = depth.checked_sub(1)?,
            c if pystr::is_space(c) && depth == 0 => {
                if let Some(begin) = start.take() {
                    found.push(&text[begin..at]);
                }
            }
            _ => {
                start.get_or_insert(at);
            }
        }
    }
    if depth != 0 {
        return None;
    }
    if let Some(begin) = start {
        found.push(&text[begin..]);
    }
    Some(found)
}

pub(super) fn parenthesized(argument: &str) -> Option<&str> {
    let inner = argument.strip_prefix('(')?.strip_suffix(')')?;
    (arguments(inner).is_some()).then_some(pystr::strip(inner))
}

pub(super) fn own(word: &str, name: &str, namespace: &str) -> bool {
    word == name || word == format!("{namespace}.{name}")
}

pub(super) fn qualified_definitions(blank: &str) -> Vec<String> {
    qualified(blank, definition_pattern())
}

/// Each theorem and lemma `lean_code` declares, under the name Lean gives it: the namespaces it
/// sits in, or its own name after `_root_.`.
#[must_use]
pub fn declared_theorems(lean_code: &str) -> Vec<String> {
    qualified(&blank_comments(lean_code), theorem_pattern())
}

fn qualified(blank: &str, declaration: &Regex) -> Vec<String> {
    qualified_at(blank, declaration)
        .into_iter()
        .map(|(name, _)| name)
        .collect()
}

/// Each declaration `pattern` finds in `blank`, under the name Lean gives it, with the offset of
/// the line it starts on.
fn qualified_at(blank: &str, declaration: &Regex) -> Vec<(String, usize)> {
    let mut open: Vec<String> = Vec::new();
    let mut found = Vec::new();
    let body = blank.trim_start_matches('\u{feff}');
    let mut at = blank.len() - body.len();
    for line in without_strings(&without_comments(body)).split_inclusive('\n') {
        let start = at;
        at += line.len();
        let line = line.strip_suffix('\n').unwrap_or(line);
        let line = line.strip_suffix('\r').unwrap_or(line);
        if let Some(opened) = namespace_pattern().captures(line.trim_end()) {
            open.push(opened[1].to_string());
        } else if let Some(closed) = scope_end_pattern().captures(line.trim_end()) {
            if open.last().map(String::as_str) == closed.get(1).map(|name| name.as_str()) {
                open.pop();
            }
        } else {
            for declared in declaration.captures_iter(line) {
                let name = &declared[1];
                let name = name.strip_prefix("_root_.").map_or_else(
                    || {
                        open.iter()
                            .map(String::as_str)
                            .chain([name])
                            .collect::<Vec<_>>()
                            .join(".")
                    },
                    str::to_string,
                );
                found.push((name, start));
            }
        }
    }
    found
}

fn named_declaration_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(
            r"{COMMAND_START}(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(?:def|abbrev|theorem|lemma|structure|inductive|class|instance|axiom|opaque)\s+({IDENTIFIER}(?:\.{IDENTIFIER})*)"
        )
    })
}

/// Each named declaration in `text`, under the name Lean gives it, with the text it spans.
#[must_use]
pub fn named_declarations(text: &str) -> Vec<(String, &str)> {
    let blank = blank_comments(text);
    qualified_at(&blank, named_declaration_pattern())
        .into_iter()
        .map(|(name, at)| {
            let span = declaration(&blank, at).trim_end().len();
            (name, text.get(at..at + span).unwrap_or_default())
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::{
        super::testing::{
            COUNTER,
            DEMO,
            parse,
        },
        *,
    };

    #[test]
    fn a_definition_after_another_command_on_its_line_is_found() {
        let spec = parse(
            "namespace Closed\nsection Helpers def double (n : Nat) : Nat := n + n end Helpers\ndef label : String := \"a def fake\"\ndef double_even : Prop := ∀ n, double n % 2 = 0\nend Closed\n",
        )
        .expect("it parses");
        assert!(
            spec.definitions.contains(&"Closed.double".to_string()),
            "{:?}",
            spec.definitions
        );
        assert!(
            spec.definitions.iter().all(|name| !name.ends_with("fake")),
            "{:?}",
            spec.definitions
        );
        let refused = parse("namespace Closed\nsection H def p : Prop := True end H\nend Closed\n");
        assert!(
            matches!(refused, Err(SpecError::UnregisteredProperty { .. })),
            "{refused:?}"
        );
        let said = refused.err().map_or_default(|e| e.to_string());
        assert!(said.contains("at the start of a line"), "{said}");
    }

    #[test]
    fn a_proof_declares_its_theorems_under_the_names_lean_gives_them() {
        let proof = "namespace N\n\
            private theorem helper : 1 = 1 := rfl\n\
            theorem foo.{u} (α : Sort u) (a : α) : a = a := rfl\n\
            open Nat in lemma bar : 2 = 2 := rfl\n\
            theorem _root_.top : 3 = 3 := rfl\n\
            theorem a : 4 = 4 := rfl theorem b : 5 = 5 := rfl\n\
            def note : String := \"theorem fake : True\"\n\
            end N\n";
        assert_eq!(
            declared_theorems(proof),
            ["N.helper", "N.foo", "N.bar", "top", "N.a", "N.b"]
        );
    }

    #[test]
    fn a_definition_after_open_or_set_option_in_on_its_line_is_found() {
        for prefix in [
            "open Classical in noncomputable def step",
            "set_option linter.unusedVariables false in noncomputable def step",
            "open Nat in set_option linter.unusedVariables false in noncomputable def step",
        ] {
            let spec = parse(&COUNTER.replace("def step", prefix)).expect("it finds the machine");
            assert!(
                spec.properties
                    .contains(&"Counter.count_below_three.always".to_string()),
                "{prefix}: {:?}",
                spec.properties
            );
            assert!(
                spec.source.contains("noncomputable def _root_.Counter.run"),
                "{prefix}"
            );
        }
        let stated = parse(&DEMO.replace(
            "end Demo",
            "open Nat in def one_plus_one : Prop := 1 + 1 = 2\n\nend Demo",
        ))
        .expect("it registers the property");
        assert!(
            stated.properties.contains(&"Demo.one_plus_one".to_string()),
            "{:?}",
            stated.properties
        );
    }
}
