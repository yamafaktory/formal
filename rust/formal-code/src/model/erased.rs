//! What formal rewrites before it reads the code: it blanks what changes no answer, and turns a known
//! macro into a call of the same length.

use std::collections::HashSet;

use tree_sitter::{
    Node,
    Tree,
};

use super::{
    build::{
        Build,
        Kept,
        subject,
    },
    language::Language,
    macros::Expander,
    waiting::{
        awaited_block,
        joined,
    },
};

pub(super) const INNER: &str = "inner_attribute_item";

type Macros<'l> = Vec<(&'l str, &'l str)>;

fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|letter: char| !(letter.is_alphanumeric() || letter == '_'))
}

pub(super) fn usable<'l>(tree: &Tree, language: &'l Language, source: &str) -> Macros<'l> {
    if language.macros.is_empty() {
        return Vec::new();
    }
    let held: HashSet<&str> = words(source).collect();
    let mut own = HashSet::new();
    redefined(tree.root_node(), source, &mut own);
    let macros = language.macros.iter();
    macros
        .map(|(name, call)| (name.as_str(), call.as_str()))
        .filter(|(name, call)| {
            (*call == CHOICE || !held.contains(call)) && !own.contains(name.trim_end_matches('!'))
        })
        .collect()
}

pub(super) struct Near(Vec<(usize, usize)>);

impl Near {
    fn of(mut changed: Vec<(usize, usize)>) -> Self {
        changed.sort_unstable();
        let mut ranges: Vec<(usize, usize)> = Vec::new();
        for (start, end) in changed {
            match ranges.last_mut() {
                Some((_, last)) if start <= *last => *last = end.max(*last),
                _ => ranges.push((start, end)),
            }
        }
        Self(ranges)
    }

    fn holds(&self, node: Node<'_>) -> bool {
        let (start, end) = (node.start_byte(), node.end_byte());
        let at = self.0.partition_point(|(_, last)| *last < start);
        self.0.get(at).is_some_and(|(first, _)| *first <= end)
    }
}

fn is_near(near: Option<&Near>, node: Node<'_>) -> bool {
    near.is_none_or(|near| near.holds(node))
}

pub(super) fn erased<'b>(
    (tree, near): (&Tree, Option<&Near>),
    language: &Language,
    source: &str,
    macros: &[(&str, &str)],
    build: &dyn Fn(usize) -> Build<'b>,
    expander: &Expander<'_>,
) -> Option<(String, Near)> {
    let mut found = Vec::new();
    gather(tree.root_node(), near, language, source, &mut found);
    if language.modules.is_some() {
        conditions(tree.root_node(), near, source, build, &mut found);
    }
    let mut calls = Vec::new();
    if !macros.is_empty() || language.modules.is_some() {
        expanded(tree.root_node(), near, source, macros, expander, &mut calls);
    }
    calls.retain(|call: &Call| {
        let mut found = found.iter();
        !found.any(|(start, end)| *start <= call.start && call.end <= *end)
    });
    if found.is_empty() && calls.is_empty() {
        return None;
    }
    let mut bytes = source.as_bytes().to_vec();
    for (start, end) in &found {
        for byte in &mut bytes[*start..*end] {
            if *byte != b'\n' {
                *byte = b' ';
            }
        }
    }
    found.sort_unstable();
    let mut blanks = found.into_iter().peekable();
    let mut changed = Vec::new();
    let mut text = Vec::with_capacity(bytes.len());
    let mut at = 0;
    for call in calls {
        while let Some((start, end)) = blanks.next_if(|(start, _)| *start < call.start) {
            changed.push((
                text.len() + start - at.min(start),
                text.len() + end - at.min(end),
            ));
        }
        while blanks.next_if(|(start, _)| *start < call.end).is_some() {}
        text.extend(&bytes[at..call.start]);
        let start = text.len();
        text.extend(call.text.as_bytes());
        changed.push((start, text.len() + call.whole - call.end));
        at = call.end;
    }
    changed.extend(blanks.map(|(start, end)| {
        (
            text.len() + start - at.min(start),
            text.len() + end - at.min(end),
        )
    }));
    text.extend(&bytes[at..]);
    Some((String::from_utf8(text).ok()?, Near::of(changed)))
}

struct Call {
    start: usize,
    end: usize,
    whole: usize,
    text: String,
}

impl Call {
    fn of(start: usize, end: usize, text: String) -> Self {
        let whole = end;
        Self {
            start,
            end,
            whole,
            text,
        }
    }
}

const CHOICE: &str = "match";

fn chosen(text: &str) -> Option<String> {
    let inner = text.strip_prefix('(')?.strip_suffix(')')?;
    let mut depth = 0;
    let mut letters = inner.char_indices().peekable();
    while let Some((at, letter)) = letters.next() {
        match letter {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '"' | '\'' | '|' => return None,
            '/' if matches!(letters.peek(), Some((_, '/' | '*'))) => return None,
            ',' if depth == 0 => {
                let (value, pattern) = (&inner[..at], inner[at + 1..].trim_end());
                let lines = inner.len() - inner.trim_end().len();
                let after = "\n".repeat(inner[inner.len() - lines..].matches('\n').count());
                let pattern = pattern.strip_suffix(',').unwrap_or(pattern);
                return Some(format!(
                    "(match {value} {{{pattern} => true, _ => false{after}}})"
                ));
            }
            _ => {}
        }
    }
    None
}

fn redefined<'s>(node: Node<'_>, source: &'s str, found: &mut HashSet<&'s str>) {
    let mut cursor = node.walk();
    match node.kind() {
        "macro_definition" => {
            let name = node.child_by_field_name("name");
            found.extend(
                name.into_iter()
                    .flat_map(|name| words(&source[name.byte_range()])),
            );
        }
        "use_declaration" => found.extend(words(&source[node.byte_range()])),
        _ => {
            for child in node.named_children(&mut cursor) {
                redefined(child, source, found);
            }
        }
    }
}

fn unbracketed(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "bracketed_type" {
        return None;
    }
    let path = node.parent()?;
    let inner = node.named_child(0)?;
    if !path.kind().starts_with("scoped_") {
        return None;
    }
    let ty = match inner.kind() {
        "qualified_type" => inner.child_by_field_name("type")?,
        _ => inner,
    };
    let text = &source[ty.byte_range()];
    let lines = source[node.byte_range()].matches('\n').count();
    let after = "\n".repeat(lines - text.matches('\n').count());
    match ty.kind() {
        "type_identifier" | "primitive_type" | "scoped_type_identifier" => {
            Some(format!("{text}{after}"))
        }
        "generic_type" => {
            let given = ty.child_by_field_name("type_arguments")?;
            let name = &source[ty.start_byte()..given.start_byte()];
            let given = &source[given.byte_range()];
            Some(format!("{name}::{given}{after}"))
        }
        _ => None,
    }
}

fn open_range(call: Node<'_>) -> Option<(usize, usize)> {
    if call.kind() != "call_expression" {
        return None;
    }
    let closure = call.child_by_field_name("function")?;
    let body = closure.child_by_field_name("body")?;
    let misread = closure.kind() == "closure_expression" && body.kind() == "range_expression";
    misread.then(|| (body.start_byte(), call.end_byte()))
}

fn expanded(
    node: Node<'_>,
    near: Option<&Near>,
    source: &str,
    macros: &[(&str, &str)],
    expander: &Expander<'_>,
    found: &mut Vec<Call>,
) {
    if node.kind() == "macro_invocation" {
        let text = &source[node.byte_range()];
        let start = node.start_byte();
        if let Some(text) = expander.expanded(node, source) {
            let end = node.end_byte();
            found.push(Call::of(start, end, text));
            return;
        }
        if let Some(text) = joined(node, source) {
            let end = node.end_byte();
            found.push(Call::of(start, end, text));
            return;
        }
        for (name, call) in macros {
            let Some(rest) = text.strip_prefix(name) else {
                continue;
            };
            let wanted = if call.trim().is_empty() { '[' } else { '(' };
            if *call == CHOICE {
                found.extend(chosen(rest).map(|text| Call::of(start, node.end_byte(), text)));
            } else if rest.starts_with(wanted) {
                found.push(Call {
                    start,
                    end: start + call.len(),
                    whole: node.end_byte(),
                    text: (*call).to_string(),
                });
            }
        }
        return;
    }
    if let Some(text) = unbracketed(node, source).or_else(|| awaited_block(node, source)) {
        let (start, end) = (node.start_byte(), node.end_byte());
        found.push(Call::of(start, end, text));
        return;
    }
    if let Some((start, end)) = open_range(node) {
        let text = format!("{{{}}}", &source[start..end]);
        found.push(Call::of(start, end, text));
        return;
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if !is_near(near, child) {
            continue;
        }
        expanded(child, near, source, macros, expander, found);
    }
}

pub(super) fn conditioned<'b>(
    node: Node<'_>,
    source: &str,
    build: &dyn Fn(usize) -> Build<'b>,
) -> bool {
    if matches!(node.kind(), "attribute_item" | INNER) {
        let text = &source[node.byte_range()];
        let kept = build(node.start_position().row).keeps(text);
        return (text.contains("feature") || text.contains("target"))
            && matches!(kept, Some(Kept::All | Kept::None));
    }
    let mut cursor = node.walk();
    node.named_children(&mut cursor)
        .any(|child| conditioned(child, source, build))
}

fn conditions<'b>(
    node: Node<'_>,
    near: Option<&Near>,
    source: &str,
    build: &dyn Fn(usize) -> Build<'b>,
    found: &mut Vec<(usize, usize)>,
) {
    if matches!(node.kind(), "attribute_item" | INNER) {
        let kept = build(node.start_position().row).keeps(&source[node.byte_range()]);
        match kept {
            Some(Kept::All) => found.push((node.start_byte(), node.end_byte())),
            Some(Kept::None) if node.kind() != INNER => {
                if let Some(subject) = subject(node) {
                    let comma = subject.next_sibling().filter(|next| next.kind() == ",");
                    let end = comma.map_or(subject.end_byte(), |comma| comma.end_byte());
                    found.push((node.start_byte().min(subject.start_byte()), end));
                }
            }
            _ => {}
        }
        return;
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if !is_near(near, child) {
            continue;
        }
        conditions(child, near, source, build, found);
    }
}

fn chained(function: Node<'_>, source: &str) -> Option<[(usize, usize); 2]> {
    if function.kind() != "function_item" {
        return None;
    }
    let result = function.child_by_field_name("return_type")?;
    let words: Vec<&str> = source[result.byte_range()]
        .trim_start_matches('&')
        .split_whitespace()
        .filter(|word| !word.starts_with('\''))
        .collect();
    let body = function.child_by_field_name("body")?;
    let mut cursor = body.walk();
    let last = body.named_children(&mut cursor).last()?;
    let given = result.kind() == "reference_type" && words == ["mut", "Self"];
    if !given || last.kind() != "self" || returns(body) {
        return None;
    }
    let arrow = result.prev_sibling().filter(|arrow| arrow.kind() == "->")?;
    Some([
        (arrow.start_byte(), result.end_byte()),
        (last.start_byte(), last.end_byte()),
    ])
}

pub(super) fn returns(node: Node<'_>) -> bool {
    let mut cursor = node.walk();
    matches!(node.kind(), "return_expression" | "try_expression")
        || node.named_children(&mut cursor).any(returns)
}

fn gather(
    node: Node<'_>,
    near: Option<&Near>,
    language: &Language,
    source: &str,
    found: &mut Vec<(usize, usize)>,
) {
    let text = &source[node.byte_range()];
    let harmless = language.quiet.iter().any(|kind| kind == node.kind())
        && !text.contains("derive(")
        && language.harmless(node.kind(), text);
    if harmless || empty(node, language) {
        found.push((node.start_byte(), node.end_byte()));
        return;
    }
    found.extend(chained(node, source).into_iter().flatten());
    let mut cursor = node.walk();
    let children: Vec<Node<'_>> = node.children(&mut cursor).collect();
    for (at, child) in children.iter().enumerate() {
        if !is_near(near, *child) {
            continue;
        }
        gather(*child, near, language, source, found);
        if empty(*child, language) && child.is_named() {
            let next = children.get(at + 1).filter(|next| next.kind() == ",");
            found.extend(next.map(|next| (next.start_byte(), next.end_byte())));
            let after = children.get(at + 1).filter(|next| next.kind() == "+");
            let before = at.checked_sub(1).and_then(|at| children.get(at));
            let plus = after.or(before.filter(|held| held.kind() == "+"));
            found.extend(plus.map(|plus| (plus.start_byte(), plus.end_byte())));
        }
    }
}

fn empty(node: Node<'_>, language: &Language) -> bool {
    let holds = |kinds: &[String]| kinds.iter().any(|kind| kind == node.kind());
    if !node.is_named() {
        return false;
    }
    if holds(&language.erased) {
        return true;
    }
    if node.named_child_count() == 0 || !holds(&language.hollow) {
        return false;
    }
    let mut cursor = node.walk();
    node.named_children(&mut cursor)
        .all(|child| empty(child, language))
}
