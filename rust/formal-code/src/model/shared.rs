//! Which names of a function can hold a reference that changes a value of the code.

use std::collections::HashSet;

use tree_sitter::{
    Node,
    Tree,
};

use super::syntax::Syntax;

const READS: [&str; 13] = [
    "as_bytes",
    "as_slice",
    "as_str",
    "chars",
    "clone",
    "cloned",
    "copied",
    "is_empty",
    "iter",
    "len",
    "to_owned",
    "to_string",
    "to_vec",
];

fn children(node: Node<'_>) -> Vec<Node<'_>> {
    let mut cursor = node.walk();
    node.named_children(&mut cursor).collect()
}

pub(super) fn trusted(tree: &Tree, whole: &str) -> Option<String> {
    let mut found = Vec::new();
    let mut left = vec![tree.root_node()];
    while let Some(node) = left.pop() {
        if node.kind() == "unsafe" {
            found.push((node.byte_range(), " ".repeat(node.byte_range().len())));
        }
        if node.kind() == "macro_invocation"
            && let Some(text) = left_early(node, whole)
        {
            found.push((node.byte_range(), text));
            continue;
        }
        let mut cursor = node.walk();
        left.extend(node.children(&mut cursor));
    }
    found.sort_by_key(|(range, _)| range.start);
    let mut text = whole.to_string();
    for (range, new) in found.iter().rev() {
        text.replace_range(range.clone(), new);
    }
    (!found.is_empty()).then_some(text)
}

fn left_early(node: Node<'_>, whole: &str) -> Option<String> {
    let path = &whole[node.child_by_field_name("macro")?.byte_range()];
    let name = path.rsplit("::").next().unwrap_or(path);
    if !["bail", "ensure"].contains(&name) || whole.contains(&format!("macro_rules! {name}")) {
        return None;
    }
    let tokens = children(node)
        .into_iter()
        .find(|child| child.kind() == "token_tree")?;
    let inner = tokens.start_byte() + 1..tokens.end_byte() - 1;
    if name == "bail" {
        return Some(format!("return Err(anyhow!({}))", &whole[inner]));
    }
    let mut cursor = tokens.walk();
    let comma = tokens
        .children(&mut cursor)
        .find(|child| child.kind() == ",");
    let end = comma.map_or(inner.end, |comma| comma.start_byte());
    let rest = comma.map_or("", |comma| &whole[comma.end_byte()..inner.end]);
    let test = &whole[inner.start..end];
    Some(format!("if !({test}) {{ return Err(anyhow!({rest})); }}"))
}

pub(super) struct Writers<'t>(HashSet<&'t str>);

impl<'t> Writers<'t> {
    pub(super) fn of(syntax: &Syntax<'t>, function: Node<'t>) -> Self {
        let mut held = Self(HashSet::new());
        loop {
            let known = held.0.len();
            held.gather(syntax, function);
            if held.0.len() == known {
                return held;
            }
        }
    }

    fn gather(&mut self, syntax: &Syntax<'t>, node: Node<'t>) {
        let part = |name: &str| node.child_by_field_name(name);
        let value = part("value");
        match (node.kind(), part("pattern")) {
            ("parameter", Some(pattern)) => {
                let ty = part("type").map_or("", |ty| syntax.text(ty));
                if ty.contains('&') && ty.contains("mut ") {
                    self.name(syntax, pattern);
                }
            }
            ("self_parameter", _) => {
                let text = syntax.text(node);
                if text.starts_with('&') && text.contains("mut ") {
                    self.0.insert("self");
                }
            }
            ("match_arm", Some(pattern)) => {
                let whole = node.parent().and_then(|arms| arms.parent());
                let whole = whole.and_then(|whole| whole.child_by_field_name("value"));
                if whole.is_some_and(|value| self.carries(syntax, value))
                    || syntax.text(pattern).contains("ref mut ")
                {
                    self.name(syntax, pattern);
                }
            }
            ("closure_expression", _) => {
                let call = node.parent().and_then(|arguments| arguments.parent());
                let function = call.and_then(|call| call.child_by_field_name("function"));
                let receiver = function.and_then(|name| name.child_by_field_name("value"));
                if let Some(parameters) = part("parameters")
                    && receiver.is_some_and(|receiver| self.carries(syntax, receiver))
                {
                    self.name(syntax, parameters);
                }
            }
            (_, Some(pattern)) => {
                if value.is_some_and(|value| self.carries(syntax, value))
                    || syntax.text(pattern).contains("ref mut ")
                {
                    self.name(syntax, pattern);
                }
            }
            ("assignment_expression", None) => {
                if let (Some(left), Some(right)) = (part("left"), part("right"))
                    && self.carries(syntax, right)
                {
                    self.name(syntax, left);
                }
            }
            _ => {}
        }
        for child in children(node) {
            self.gather(syntax, child);
        }
    }

    fn name(&mut self, syntax: &Syntax<'t>, node: Node<'t>) {
        if matches!(
            node.kind(),
            "identifier" | "shorthand_field_identifier" | "self"
        ) {
            self.0.insert(syntax.text(node));
        }
        for child in children(node) {
            self.name(syntax, child);
        }
    }

    pub(super) fn carries(&self, syntax: &Syntax<'t>, node: Node<'t>) -> bool {
        match node.kind() {
            "identifier" | "self" | "shorthand_field_identifier" => {
                self.0.contains(syntax.text(node))
            }
            "reference_expression" => syntax.text(node)[1..].trim_start().starts_with("mut "),
            "unary_expression" | "binary_expression" | "index_expression" => false,
            "field_expression" => node.child_by_field_name("value").is_some_and(|value| {
                value.kind() != "self"
                    && value.kind() != "identifier"
                    && self.carries(syntax, value)
            }),
            "call_expression" => {
                let function = node.child_by_field_name("function");
                let name = function.and_then(|name| name.child_by_field_name("field"));
                let name = name.map(|name| syntax.text(name));
                if name.is_some_and(|name| READS.contains(&name)) {
                    return false;
                }
                let receiver = function.and_then(|name| name.child_by_field_name("value"));
                let arguments = node.child_by_field_name("arguments");
                name.is_some_and(|name| name.ends_with("_mut"))
                    || receiver.is_some_and(|value| self.carries(syntax, value))
                    || arguments.is_some_and(|held| self.carries(syntax, held))
            }
            _ => children(node)
                .into_iter()
                .any(|child| self.carries(syntax, child)),
        }
    }
}

pub(super) fn never_stops(syntax: &Syntax<'_>, node: Node<'_>) -> bool {
    let quiet = match node.kind() {
        "closure_expression"
        | "closure_parameters"
        | "identifier"
        | "self"
        | "field_identifier"
        | "field_expression"
        | "reference_expression"
        | "parenthesized_expression"
        | "tuple_expression"
        | "tuple_pattern"
        | "reference_pattern"
        | "integer_literal"
        | "boolean_literal"
        | "string_literal"
        | "string_content"
        | "char_literal"
        | "arguments" => true,
        "unary_expression" => !syntax.text(node).starts_with('-'),
        "binary_expression" => node.child_by_field_name("operator").is_some_and(|mark| {
            ["==", "!=", "<", "<=", ">", ">=", "&&", "||"].contains(&mark.kind())
        }),
        "call_expression" => node
            .child_by_field_name("function")
            .and_then(|name| name.child_by_field_name("field"))
            .is_some_and(|name| READS.contains(&syntax.text(name))),
        _ => false,
    };
    quiet
        && children(node)
            .into_iter()
            .all(|child| never_stops(syntax, child))
}
