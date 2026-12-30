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
    changes.extend(imports_apart(node, body, source));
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

fn imports<'t>(node: Node<'t>, body: Node<'t>, found: &mut Vec<Node<'t>>) {
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() == "use_declaration" && node != body && node.kind() == "block" {
            found.push(child);
        }
        imports(child, body, found);
    }
}

/// The name that each part of an import gives, with the place where a new name goes.
fn brought<'t>(node: Node<'t>, found: &mut Vec<(Node<'t>, bool)>) {
    match node.kind() {
        "identifier" => found.push((node, false)),
        "scoped_identifier" => {
            found.extend(node.child_by_field_name("name").map(|name| (name, false)));
        }
        "use_as_clause" => found.extend(node.child_by_field_name("alias").map(|name| (name, true))),
        "scoped_use_list" => {
            if let Some(list) = node.child_by_field_name("list") {
                brought(list, found);
            }
        }
        "use_list" => {
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                brought(child, found);
            }
        }
        _ => {}
    }
}

/// The changes that give each import of an inner block a name of its own, when the rest of the
/// function has the same name.
fn imports_apart(node: Node<'_>, body: Node<'_>, source: &str) -> Vec<Change> {
    let mut held = Vec::new();
    imports(body, body, &mut held);
    let whole = &source[node.byte_range()];
    let start = node.start_byte();
    let mut changes = Vec::new();
    for item in held {
        let (Some(block), Some(path)) = (item.parent(), item.child_by_field_name("argument"))
        else {
            continue;
        };
        let mut names = Vec::new();
        brought(path, &mut names);
        for (place, renamed) in names {
            let name = &source[place.byte_range()];
            let around = [
                &whole[..block.start_byte() - start],
                &whole[block.end_byte() - start..],
            ];
            let mut around = around.into_iter().flat_map(words);
            if name == "self" || name == "_" || !around.any(|word| word == name) {
                continue;
            }
            let row = item.start_position().row - node.start_position().row;
            let own = format!("{name}_{row}_{}", place.start_position().column);
            let mut found = Vec::new();
            if words(whole).any(|word| word == own)
                || uses(block, source, name, item, &mut found).is_none()
            {
                continue;
            }
            let given = if renamed {
                own.clone()
            } else {
                format!("{name} as {own}")
            };
            changes.push((place.start_byte(), place.end_byte(), given));
            let outside = |(at, _): &(usize, usize)| !item.byte_range().contains(at);
            let found = found.into_iter().filter(outside);
            changes.extend(found.map(|(at, end)| (at, end, own.clone())));
        }
    }
    changes
}

fn choices<'t>(node: Node<'t>, source: &str, name: &str, found: &mut Vec<Node<'t>>) {
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        let own = child.child_by_field_name("name");
        if child.kind() == "enum_item" && own.is_some_and(|own| &source[own.byte_range()] == name) {
            found.push(child);
        }
        if matches!(child.kind(), "mod_item" | "declaration_list") {
            choices(child, source, name, found);
        }
    }
}

fn named(node: Node<'_>, source: &str, names: &[&str], found: &mut Vec<(usize, usize)>) {
    let text = &source[node.byte_range()];
    if node.kind() == "identifier" && names.contains(&text) {
        let above = node.parent();
        let inner = above.is_some_and(|above| {
            above.kind() == "scoped_identifier" && above.child_by_field_name("name") == Some(node)
        });
        let after = node.prev_sibling().is_some_and(|held| held.kind() == "::");
        if !inner && !after {
            found.push((node.start_byte(), node.end_byte()));
        }
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        named(child, source, names, found);
    }
}

/// The function `node` where an inner block writes each case of an enum with its path, instead of
/// an import of all of them. The rest of the function can then use the same names.
pub(super) fn with_paths(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "function_item" {
        return None;
    }
    let body = node.child_by_field_name("body")?;
    let mut held = Vec::new();
    imports(body, body, &mut held);
    for item in &held {
        let block = item.parent()?;
        let last = held
            .iter()
            .all(|other| other == item || !block.byte_range().contains(&other.start_byte()));
        let path = &source[item.child_by_field_name("argument")?.byte_range()];
        let Some(path) = path.strip_suffix("::*").filter(|_| last) else {
            continue;
        };
        let owner = path.rsplit("::").next().unwrap_or(path);
        let mut found = Vec::new();
        let root = std::iter::successors(Some(node), Node::parent).last()?;
        choices(root, source, owner, &mut found);
        let [choice] = found.as_slice() else {
            continue;
        };
        let cases = choice.child_by_field_name("body")?;
        let mut cursor = cases.walk();
        let names: Vec<&str> = cases
            .named_children(&mut cursor)
            .filter_map(|case| Some(&source[case.child_by_field_name("name")?.byte_range()]))
            .collect();
        let mut items = Vec::new();
        blocks(block, body, &mut items);
        let hidden = items.iter().any(|item| {
            let own = item.child_by_field_name("name");
            own.is_some_and(|own| names.contains(&&source[own.byte_range()]))
        });
        if hidden {
            continue;
        }
        let mut found = Vec::new();
        named(block, source, &names, &mut found);
        if found.iter().any(|(from, _)| *from < item.start_byte()) {
            continue;
        }
        let mut text = source[node.start_byte()..item.start_byte()].to_string();
        let mut at = item.end_byte();
        for (from, to) in found
            .into_iter()
            .filter(|held| *held > (item.end_byte(), 0))
        {
            text.push_str(&source[at..from]);
            text.push_str(path);
            text.push_str("::");
            text.push_str(&source[from..to]);
            at = to;
        }
        return Some(text + &source[at..node.end_byte()]);
    }
    None
}
