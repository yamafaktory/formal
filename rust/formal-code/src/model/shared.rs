//! Which names of a function can hold a reference that changes a value of the code.

use std::collections::HashSet;

use tree_sitter::Node;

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
            "unary_expression"
            | "binary_expression"
            | "index_expression"
            | "type_cast_expression" => false,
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
