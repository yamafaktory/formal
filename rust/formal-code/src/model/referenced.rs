//! An `impl` for a reference. `impl T for &mut X` with `fn f(self)` gives the same calls as
//! `impl T for X` with `fn f(&mut self)`, and there `Self` alone still names the reference.

use std::ops::Range;

use tree_sitter::Node;

type Edit = (Range<usize>, String);

fn of_kind<'t>(node: Node<'t>, kinds: &[&str]) -> Vec<Node<'t>> {
    let mut cursor = node.walk();
    node.children(&mut cursor)
        .filter(|child| kinds.contains(&child.kind()))
        .collect()
}

fn alone(node: Node<'_>, whole: &str, wanted: &str, found: &mut Vec<Edit>) {
    if node.kind() == "type_identifier" && &whole[node.byte_range()] == "Self" {
        found.push((node.byte_range(), wanted.to_string()));
        return;
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        let path = matches!(node.kind(), "scoped_type_identifier" | "scoped_identifier");
        if !path && child.kind() != "reference_type" {
            alone(child, whole, wanted, found);
        }
    }
}

pub(super) fn for_reference(node: Node<'_>, whole: &str) -> Vec<Edit> {
    let part = |name: &str| node.child_by_field_name(name);
    let (Some(ty), Some(body), Some(_)) = (part("type"), part("body"), part("trait")) else {
        return Vec::new();
    };
    let Some(inner) = ty.child_by_field_name("type") else {
        return Vec::new();
    };
    let named = ["type_identifier", "scoped_type_identifier", "generic_type"];
    if ty.kind() != "reference_type" || !named.contains(&inner.kind()) {
        return Vec::new();
    }
    let changes = !of_kind(ty, &["mutable_specifier"]).is_empty();
    let lead = if changes { "&mut " } else { "&" };
    let own = format!("{lead}{}", &whole[inner.byte_range()]);
    let mut found = vec![(ty.start_byte()..inner.start_byte(), String::new())];
    alone(body, whole, &own, &mut found);
    for function in of_kind(body, &["function_item"]) {
        let Some(parameters) = function.child_by_field_name("parameters") else {
            continue;
        };
        for receiver in of_kind(parameters, &["self_parameter"]) {
            if of_kind(receiver, &["&"]).is_empty() {
                found.push((receiver.byte_range(), format!("{lead}self")));
            }
        }
    }
    found
}
