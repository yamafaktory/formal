//! A mutable slice that moves forward: `p = &mut p[n..]`. The slice is always the end of the first
//! one, so formal writes the first one and the place where the slice starts.

use tree_sitter::Node;

type Change = (usize, usize, String);

fn inside<'t>(node: Node<'t>, found: &mut Vec<Node<'t>>) {
    found.push(node);
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        inside(child, found);
    }
}

fn squeezed(text: &str) -> String {
    text.split_whitespace().collect()
}

fn is_mutable_slice(node: Node<'_>, source: &str) -> bool {
    let Some(ty) = node.child_by_field_name("type") else {
        return false;
    };
    let held = ty.child_by_field_name("type");
    ty.kind() == "reference_type"
        && held.is_some_and(|held| {
            held.kind() == "array_type" && held.child_by_field_name("length").is_none()
        })
        && {
            let mut cursor = ty.walk();
            let mut parts = ty.children(&mut cursor);
            parts.any(|part| &source[part.byte_range()] == "mut")
        }
}

/// Whether `node` stands in a pattern, where it is a new name.
fn is_new(node: Node<'_>) -> bool {
    let above = std::iter::successors(Some(node), Node::parent);
    above.take(8).any(|held| {
        held.kind() == "closure_parameters"
            || held.parent().is_some_and(|above| {
                above.child_by_field_name("pattern") == Some(held)
                    && matches!(
                        above.kind(),
                        "let_declaration"
                            | "parameter"
                            | "for_expression"
                            | "match_arm"
                            | "let_condition"
                    )
            })
    })
}

struct Moving<'s> {
    source: &'s str,
    name: &'s str,
    list: &'s str,
    place: String,
    opened: usize,
}

impl Moving<'_> {
    fn text(&self, node: Node<'_>) -> &str {
        &self.source[node.byte_range()]
    }

    fn rest(&self) -> String {
        format!("{}[{}..]", self.list, self.place)
    }

    /// The slice that `node` moves, and how far, when it is `p = &mut p[n..]`.
    fn step<'t>(&self, node: Node<'t>) -> Option<Node<'t>> {
        let right = node.child_by_field_name("right")?;
        let index = right.child_by_field_name("value")?;
        let range = index.named_child(1)?;
        let lent = right.kind() == "reference_expression"
            && squeezed(self.text(right)).starts_with("&mut")
            && index.kind() == "index_expression"
            && range.kind() == "range_expression"
            && range.named_child_count() == 1
            && self.text(range).ends_with("..");
        let base = squeezed(self.text(index.named_child(0)?));
        let taken = format!("mem::take(&mut{})", self.name);
        let own = ["", "std::", "core::"].map(|path| format!("{path}{taken}"));
        (lent && (base == self.name || own.contains(&base)))
            .then(|| range.named_child(0))
            .flatten()
    }

    /// Each change under `node`, or none when one use of the slice has no other way to write it.
    fn changes(&self, node: Node<'_>, found: &mut Vec<Change>) -> Option<bool> {
        let range = node.byte_range();
        if range.start == self.opened && node.kind() == "let_declaration" {
            return Some(false);
        }
        if node.kind() == "assignment_expression"
            && self.text(node.child_by_field_name("left")?) == self.name
        {
            let far = self.step(node)?;
            let mut within = Vec::new();
            self.changes(far, &mut within)?;
            let far = changed(self.source, far, &within);
            let rest = self.rest();
            let text = format!("{} += {rest}.len() - {rest}[{far}..].len()", self.place);
            found.push((range.start, range.end, text));
            return Some(true);
        }
        if node.kind() == "identifier" && self.text(node) == self.name {
            let above = node.parent()?;
            let lent = above.kind() == "arguments";
            let read = match above.kind() {
                "field_expression" => true,
                "index_expression" => above.named_child(0) == Some(node),
                _ => false,
            };
            let own = above.kind() == "unary_expression" && self.text(above).starts_with('*');
            let start = if own { above.start_byte() } else { range.start };
            let mut around = std::iter::successors(Some(above), Node::parent);
            let late = |held: Node<'_>| {
                matches!(
                    held.kind(),
                    "closure_expression" | "async_block" | "token_tree"
                )
            };
            if !(lent || read || own) || around.any(late) {
                return None;
            }
            let word = if lent { "&mut " } else { "" };
            found.push((start, range.end, format!("{word}{}", self.rest())));
            return Some(false);
        }
        let mut moves = false;
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            moves |= self.changes(child, found)?;
        }
        Some(moves)
    }
}

fn changed(source: &str, node: Node<'_>, changes: &[Change]) -> String {
    let mut text = String::new();
    let mut at = node.start_byte();
    for (start, end, new) in changes {
        text.push_str(&source[at..*start]);
        text.push_str(new);
        text.push_str(&"\n".repeat(source[*start..*end].matches('\n').count()));
        at = *end;
    }
    text + &source[at..node.end_byte()]
}

/// The function `node` with a place instead of each mutable slice that moves forward.
pub(super) fn standing(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "function_item" || !source[node.byte_range()].contains("= &mut ") {
        return None;
    }
    let body = node.child_by_field_name("body")?;
    let parameters = node.child_by_field_name("parameters")?;
    let mut cursor = parameters.walk();
    let slices: Vec<Node<'_>> = parameters
        .named_children(&mut cursor)
        .filter(|held| held.kind() == "parameter" && is_mutable_slice(*held, source))
        .collect();
    let text = |node: Node<'_>| &source[node.byte_range()];
    let named = |held: &Node<'_>| held.child_by_field_name("pattern").map(text);
    let mut nodes = Vec::new();
    inside(node, &mut nodes);
    let bound = |name: &str| {
        let held = nodes.iter().filter(|held| held.kind() == "identifier");
        held.filter(|held| text(**held) == name && is_new(**held))
            .count()
    };
    let starts = nodes.iter().filter_map(|held| {
        if held.kind() == "parameter" && slices.contains(held) {
            let mut cursor = held.walk();
            let word = held
                .named_children(&mut cursor)
                .find(|part| part.kind() == "mutable_specifier")?;
            let name = named(held)?;
            let opened = body.start_byte() + 1;
            let first = (word.start_byte(), word.end_byte() + 1, String::new());
            return Some((name, name, vec![first], opened));
        }
        let value = held.child_by_field_name("value")?;
        let list = text(value);
        let given = slices.iter().any(|slice| named(slice) == Some(list));
        (held.kind() == "let_declaration" && given && text(*held).starts_with("let mut "))
            .then(|| named(held))
            .flatten()
            .map(|name| (name, list, Vec::new(), held.start_byte()))
    });
    for (name, list, mut changes, opened) in starts {
        let place = format!("{name}_at");
        let plain = name
            .chars()
            .all(|letter| letter.is_alphanumeric() || letter == '_');
        if !plain
            || bound(name) != 1
            || bound(list) != 1
            || source[node.byte_range()].contains(&place)
        {
            continue;
        }
        let start = format!("let mut {place}: usize = 0;");
        let own = Moving {
            source,
            name,
            list,
            place,
            opened,
        };
        let mut found = Vec::new();
        let mut moves = Some(false);
        if name == list {
            found.push((opened, opened, format!(" {start}")));
        }
        let mut cursor = body.walk();
        for child in body.named_children(&mut cursor) {
            moves = moves.and_then(|held| Some(held | own.changes(child, &mut found)?));
        }
        if moves != Some(true) {
            continue;
        }
        if name != list {
            let held = nodes
                .iter()
                .find(|held| held.kind() == "let_declaration" && held.start_byte() == opened)?;
            found.push((opened, held.end_byte(), start));
        }
        changes.extend(found);
        changes.sort();
        return Some(changed(source, node, &changes));
    }
    None
}
