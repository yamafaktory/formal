//! What a file says that changes no answer: formal blanks it before it reads the code.

use tree_sitter::{
    Node,
    Tree,
};

use super::language::Language;

pub(super) fn erased(tree: &Tree, language: &Language, source: &str) -> Option<String> {
    let mut found = Vec::new();
    gather(tree.root_node(), language, source, &mut found);
    if found.is_empty() {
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
    String::from_utf8(bytes).ok()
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
    if language.erased.iter().any(|kind| kind == node.kind()) {
        return true;
    }
    let mut cursor = node.walk();
    language.hollow.iter().any(|kind| kind == node.kind())
        && node.named_child_count() > 0
        && node
            .named_children(&mut cursor)
            .all(|child| empty(child, language))
}
