//! Two things that share a name, one of them in an inner block. The inner one gets a name of its
//! own, so that each use still means the nearest one.

use tree_sitter::Node;

const ITEMS: [&str; 6] = [
    "const_item",
    "enum_item",
    "function_item",
    "struct_item",
    "type_item",
    "union_item",
];

type Change = (usize, usize, String);

fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|letter: char| !letter.is_alphanumeric() && letter != '_')
}

/// Each use of `name` under `node`, or nothing when one of them can mean another thing.
fn uses(
    node: Node<'_>,
    source: &str,
    name: &str,
    item: Node<'_>,
    found: &mut Vec<(usize, usize)>,
) -> Option<()> {
    let is_name = node.child_count() == 0 && &source[node.byte_range()] == name;
    let above = node.parent()?;
    if is_name {
        let field = |field: &str| above.child_by_field_name(field) == Some(node);
        match above.kind() {
            "scoped_identifier" | "scoped_type_identifier" if field("name") => return Some(()),
            _ if above == item && field("name") => {}
            "token_tree" => {
                let before = node.prev_sibling().map_or("", |node| node.kind());
                let after = node.next_sibling().map_or("", |node| node.kind());
                if matches!(before, "." | "::") || after == ":" {
                    return None;
                }
            }
            kind if ITEMS.contains(&kind) && field("name") => return None,
            "let_declaration" | "parameter" | "for_expression" if field("pattern") => return None,
            _ => {}
        }
        let is_field = matches!(node.kind(), "field_identifier" | "label" | "lifetime");
        if !is_field {
            let known = matches!(node.kind(), "identifier" | "type_identifier");
            found.push(known.then_some((node.start_byte(), node.end_byte()))?);
        }
        return Some(());
    }
    if matches!(node.kind(), "string_literal" | "raw_string_literal") {
        let text = &source[node.byte_range()];
        let shown = text.contains(&format!("{{{name}")) && words(text).any(|word| word == name);
        return (!shown).then_some(());
    }
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        uses(child, source, name, item, found)?;
    }
    Some(())
}

fn blocks<'t>(node: Node<'t>, body: Node<'t>, found: &mut Vec<Node<'t>>) {
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if ITEMS.contains(&child.kind()) && node != body && node.kind() == "block" {
            found.push(child);
        }
        blocks(child, body, found);
    }
}

/// The function `node` with a name of its own for each thing that an inner block declares, when the
/// rest of the function has the same name.
pub(super) fn told_apart(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "function_item" {
        return None;
    }
    let body = node.child_by_field_name("body")?;
    let mut items = Vec::new();
    blocks(body, body, &mut items);
    let whole = &source[node.byte_range()];
    let start = node.start_byte();
    let mut changes: Vec<Change> = Vec::new();
    for item in items {
        let block = item.parent()?;
        let name = &source[item.child_by_field_name("name")?.byte_range()];
        let around = [
            &whole[..block.start_byte() - start],
            &whole[block.end_byte() - start..],
        ];
        if !around.into_iter().flat_map(words).any(|word| word == name) {
            continue;
        }
        let row = item.start_position().row - node.start_position().row;
        let own = format!("{name}_{row}_{}", item.start_position().column);
        let mut found = Vec::new();
        if words(whole).any(|word| word == own)
            || uses(block, source, name, item, &mut found).is_none()
        {
            continue;
        }
        changes.extend(found.into_iter().map(|(at, end)| (at, end, own.clone())));
    }
    if changes.is_empty() {
        return None;
    }
    changes.sort();
    let mut text = String::new();
    let mut at = start;
    for (from, to, new) in changes {
        text.push_str(&source[at..from]);
        text.push_str(&new);
        at = to;
    }
    Some(text + &source[at..node.end_byte()])
}
