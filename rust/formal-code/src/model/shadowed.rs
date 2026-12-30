//! A loop or an `if let` whose variable has the name of another variable of the function, such as
//! `for dst in rows` in `fn f(dst: &mut [u8])`. The inner one gets a name of its own here, because
//! formal follows the changes of a variable by its name.

use std::{
    collections::HashSet,
    ops::Range,
};

use tree_sitter::{
    Node,
    Tree,
};

pub(super) fn children(node: Node<'_>) -> Vec<Node<'_>> {
    let mut cursor = node.walk();
    node.named_children(&mut cursor).collect()
}

/// A name of a variable, and the code that a pattern gives it to when that is not all of it.
type Bound<'s> = (&'s str, Range<usize>);

fn leaves<'s>(pattern: Node<'_>, source: &'s str, at: &Range<usize>, found: &mut Vec<Bound<'s>>) {
    let text = &source[pattern.byte_range()];
    let name = matches!(pattern.kind(), "identifier" | "shorthand_field_identifier");
    if name && text.starts_with(char::is_lowercase) {
        found.push((text, at.clone()));
    }
    for child in children(pattern) {
        leaves(child, source, at, found);
    }
}

/// The variables that `node` holds, each with the code that knows it.
fn bound<'s>(node: Node<'_>, source: &'s str, found: &mut Vec<Bound<'s>>) {
    if let Some(pattern) = node.child_by_field_name("pattern")
        && matches!(
            node.kind(),
            "let_declaration" | "parameter" | "for_expression" | "let_condition"
        )
    {
        leaves(pattern, source, &node.byte_range(), found);
    }
    for child in children(node) {
        if child.kind() != "function_item" {
            bound(child, source, found);
        }
    }
}

/// Puts `new` in the place of each variable `name` in `node`. There is no answer when the text
/// also uses the name in another way.
fn rename(
    node: Node<'_>,
    source: &str,
    (name, new): (&str, &str),
    found: &mut Changes,
) -> Option<()> {
    let text = &source[node.byte_range()];
    match node.kind() {
        "function_item" | "macro_definition" | "scoped_identifier" if text.contains(name) => {
            return None;
        }
        "string_literal" | "raw_string_literal" => {
            for end in ["}", ":"] {
                for (at, _) in text.match_indices(&format!("{{{name}{end}")) {
                    let from = node.start_byte() + at + 1;
                    if !text[..at].ends_with('{') {
                        found.push((from..from + name.len(), new.to_string()));
                    }
                }
            }
        }
        "identifier" if text == name => {
            let before = node.prev_sibling().map(|before| before.kind());
            let after = node.next_sibling().map(|after| after.kind());
            if before == Some("::") || after == Some("::") {
                return None;
            }
            let above = node.parent().map(|above| above.kind());
            if before != Some(".") {
                let whole = match above {
                    Some("shorthand_field_initializer") => format!("{name}: {new}"),
                    _ => new.to_string(),
                };
                found.push((node.byte_range(), whole));
            }
        }
        "shorthand_field_identifier" if text == name => {
            let above = node.parent()?;
            if above.named_child_count() != 1 || &source[above.byte_range()] != name {
                return None;
            }
            found.push((node.byte_range(), format!("{name}: {new}")));
        }
        _ => {}
    }
    for child in children(node) {
        rename(child, source, (name, new), found)?;
    }
    Some(())
}

type Changes = Vec<(Range<usize>, String)>;

/// The patterns that `node` gives values, and the code that knows their variables.
fn scope(node: Node<'_>) -> Option<(Vec<Node<'_>>, Node<'_>)> {
    let part = |name: &str| node.child_by_field_name(name);
    match node.kind() {
        "for_expression" => Some((vec![part("pattern")?], part("body")?)),
        "if_expression" => {
            let condition = part("condition").filter(|held| held.kind() == "let_condition")?;
            let pattern = condition.child_by_field_name("pattern")?;
            Some((vec![pattern], part("consequence")?))
        }
        _ => None,
    }
}

/// The changes so far, and each word of the text that looks like a name formal gives.
struct Names<'s> {
    source: &'s str,
    taken: Vec<&'s str>,
    found: Changes,
    changed: HashSet<Range<usize>>,
}

/// Gives the variables that `node` makes names of their own.
fn own_names(node: Node<'_>, around: &[Bound<'_>], kept: &mut Names<'_>) {
    let source = kept.source;
    let Some((patterns, body)) = scope(node) else {
        return;
    };
    let whole = node.byte_range();
    let outside = |range: &Range<usize>| range.end <= whole.start || range.start < whole.start;
    let mut names = Vec::new();
    for pattern in &patterns {
        leaves(*pattern, source, &whole, &mut names);
    }
    names.dedup();
    for (name, _) in names {
        if !around
            .iter()
            .any(|(held, range)| *held == name && outside(range))
        {
            continue;
        }
        let mut new = format!("{name}_in_{}", node.start_position().row + 1);
        while kept.taken.iter().any(|word| word.contains(&new)) {
            new.push('_');
        }
        let mut changes = Vec::new();
        let done = patterns
            .iter()
            .chain([&body])
            .try_for_each(|part| rename(*part, source, (name, &new), &mut changes).ok_or(()));
        let known = |range: &Range<usize>| kept.changed.contains(range);
        if done.is_ok() && !changes.iter().any(|(range, _)| known(range)) {
            let ranges = changes.iter().map(|(range, _)| range.clone());
            kept.changed.extend(ranges);
            kept.found.extend(changes);
        }
    }
}

fn gather<'s>(node: Node<'_>, around: &[Bound<'s>], names: &mut Names<'s>) {
    let source = names.source;
    let own = (node.kind() == "function_item").then(|| {
        let mut held = Vec::new();
        let text = &source[node.byte_range()];
        if text.contains("&mut ") || text.contains("_mut(") || text.contains("&'") {
            bound(node, source, &mut held);
        }
        held
    });
    let around = own.as_deref().unwrap_or(around);
    own_names(node, around, names);
    for child in children(node) {
        gather(child, around, names);
    }
}

/// The text where no inner variable hides another one.
pub(super) fn apart(tree: &Tree, source: &str) -> Option<String> {
    let words = source.split(|letter: char| !(letter.is_alphanumeric() || letter == '_'));
    let mut names = Names {
        source,
        taken: words.filter(|word| word.contains("_in_")).collect(),
        found: Vec::new(),
        changed: HashSet::new(),
    };
    gather(tree.root_node(), &[], &mut names);
    let mut found = names.found;
    found.sort_by_key(|(range, _)| range.start);
    let mut text = String::with_capacity(source.len());
    let mut at = 0;
    for (range, new) in &found {
        text += &source[at..range.start];
        text += new;
        at = range.end;
    }
    text += &source[at..];
    (!found.is_empty()).then_some(text)
}
