//! The macro `cfg_if!`, written as the branch that the build takes. The macro puts the text of one
//! branch in its place, as <https://docs.rs/cfg-if> describes.

use tree_sitter::Node;

use super::{
    build::Build,
    edits::{
        Call,
        Near,
    },
    erased::is_near,
};

const NAME: &str = "cfg_if";

fn is_choice(node: Node<'_>, source: &str) -> bool {
    let name = (node.kind() == "macro_invocation").then(|| node.child_by_field_name("macro"));
    let Some(name) = name.flatten() else {
        return false;
    };
    match &source[name.byte_range()] {
        "cfg_if::cfg_if" => !source.contains("mod cfg_if"),
        NAME => {
            let taken = ["use cfg_if::cfg_if;", "use cfg_if::*;"];
            let own = source.contains("macro_rules! cfg_if");
            !own && taken.iter().any(|text| source.contains(text))
        }
        _ => false,
    }
}

type Branch<'s> = (Option<&'s str>, (usize, usize));

/// Each condition with the braces that follow it. The last one has no condition.
fn branches<'s>(node: Node<'_>, source: &'s str) -> Option<Vec<Branch<'s>>> {
    let mut cursor = node.walk();
    let whole = node
        .named_children(&mut cursor)
        .find(|child| child.kind() == "token_tree")?;
    let mut cursor = whole.walk();
    let mut found = Vec::new();
    let mut condition = None;
    let mut ended = false;
    for part in whole.children(&mut cursor) {
        let text = &source[part.byte_range()];
        if part.kind() != "token_tree" {
            if !matches!(
                text,
                "if" | "else" | "#" | "{" | "}" | "(" | ")" | "[" | "]"
            ) {
                return None;
            }
            continue;
        }
        if let Some(inner) = text.strip_prefix('[') {
            let inner = inner.trim_start().strip_prefix("cfg")?.trim_start();
            let inner = inner.strip_prefix('(')?.strip_suffix(']')?.trim_end();
            condition = Some(inner.strip_suffix(')')?);
        } else if text.starts_with('{') && !ended {
            ended = condition.is_none();
            found.push((
                condition.take(),
                (part.start_byte() + 1, part.end_byte() - 1),
            ));
        } else {
            return None;
        }
    }
    Some(found)
}

fn taken(node: Node<'_>, source: &str, build: &Build<'_>) -> Option<(usize, usize)> {
    for (condition, body) in branches(node, source)? {
        if condition.is_none_or(|condition| build.holds(condition) == Some(true)) {
            return Some(body);
        }
        build.holds(condition?)?;
    }
    Some((node.end_byte(), node.end_byte()))
}

/// Whether the build decides a choice whose condition names a feature or a target.
pub(super) fn is_decided(node: Node<'_>, source: &str, build: &Build<'_>) -> bool {
    let text = &source[node.byte_range()];
    is_choice(node, source)
        && (text.contains("feature") || text.contains("target") || build.assumes())
        && taken(node, source, build).is_some()
}

pub(super) fn taken_branches<'b>(
    node: Node<'_>,
    near: Option<&Near>,
    source: &str,
    build: &dyn Fn(usize) -> Build<'b>,
    found: &mut Vec<Call>,
) {
    if is_choice(node, source) {
        let build = build(node.start_position().row);
        if let Some((start, end)) = taken(node, source, &build) {
            let lines =
                |from: usize, to: usize| "\n".repeat(source[from..to].matches('\n').count());
            let above = node.parent().map_or("source_file", |above| above.kind());
            let plain = [
                "source_file",
                "declaration_list",
                "block",
                "expression_statement",
            ];
            let (open, close) = if plain.contains(&above) {
                (" ", " ")
            } else {
                ("{", "}")
            };
            let text = format!(
                "{}{open}{}{close}{}",
                lines(node.start_byte(), start),
                &source[start..end],
                lines(end, node.end_byte()),
            );
            found.push(Call::of(node.start_byte(), node.end_byte(), text));
        }
        return;
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if is_near(near, child) {
            taken_branches(child, near, source, build, found);
        }
    }
}
