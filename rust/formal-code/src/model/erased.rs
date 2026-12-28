//! What formal rewrites before it reads the code: it blanks what changes no answer, and turns a known
//! macro into a call of the same length.

use std::collections::HashSet;

use tree_sitter::{
    Node,
    Tree,
};

use super::language::Language;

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
        .filter(|(name, call)| !held.contains(call) && !own.contains(name.trim_end_matches('!')))
        .collect()
}

pub(super) fn erased(
    tree: &Tree,
    language: &Language,
    source: &str,
    macros: &[(&str, &str)],
) -> Option<String> {
    let mut found = Vec::new();
    gather(tree.root_node(), language, source, &mut found);
    let mut calls = Vec::new();
    if !macros.is_empty() {
        expanded(tree.root_node(), source, macros, &mut calls);
    }
    if found.is_empty() && calls.is_empty() {
        return None;
    }
    let mut bytes = source.as_bytes().to_vec();
    for (start, end) in found {
        for byte in &mut bytes[start..end] {
            if *byte != b'\n' {
                *byte = b' ';
            }
        }
    }
    for (start, call) in calls {
        bytes[start..start + call.len()].copy_from_slice(call.as_bytes());
    }
    String::from_utf8(bytes).ok()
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

fn expanded<'l>(
    node: Node<'_>,
    source: &str,
    macros: &[(&str, &'l str)],
    found: &mut Vec<(usize, &'l str)>,
) {
    if node.kind() == "macro_invocation" {
        let text = &source[node.byte_range()];
        let call = macros.iter().find(|(name, call)| {
            let wanted = if call.trim().is_empty() { '[' } else { '(' };
            let rest = text.strip_prefix(name);
            rest.is_some_and(|rest| rest.starts_with(wanted))
        });
        found.extend(call.map(|(_, call)| (node.start_byte(), *call)));
        return;
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        expanded(child, source, macros, found);
    }
}

fn gather(node: Node<'_>, language: &Language, source: &str, found: &mut Vec<(usize, usize)>) {
    let text = &source[node.byte_range()];
    let harmless = language.quiet.iter().any(|kind| kind == node.kind())
        && !text.contains("derive(")
        && language.harmless(node.kind(), text);
    if harmless || empty(node, language) {
        found.push((node.start_byte(), node.end_byte()));
        return;
    }
    let mut cursor = node.walk();
    let children: Vec<Node<'_>> = node.children(&mut cursor).collect();
    for (at, child) in children.iter().enumerate() {
        gather(*child, language, source, found);
        if empty(*child, language) && child.is_named() {
            let next = children.get(at + 1).filter(|next| next.kind() == ",");
            found.extend(next.map(|next| (next.start_byte(), next.end_byte())));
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
