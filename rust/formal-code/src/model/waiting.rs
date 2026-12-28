//! Futures that the code waits for at once: each one runs to its end where the code awaits it.

use tree_sitter::Node;

use super::{
    erased::returns,
    syntax::Syntax,
};

const PINS: [&str; 3] = ["Box::pin", "std::boxed::Box::pin", "std::pin::pin"];
const JOINS: [&str; 3] = ["tokio::join!", "futures::join!", "futures_util::join!"];

fn unwrapped(node: Node<'_>) -> Node<'_> {
    match (node.kind(), node.named_child(0)) {
        ("parenthesized_expression", Some(inner)) => unwrapped(inner),
        _ => node,
    }
}
pub(super) fn awaited_block(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "await_expression" {
        return None;
    }
    let future = unwrapped(node.named_child(0)?);
    if future.kind() != "async_block" {
        return None;
    }
    let mut cursor = future.walk();
    let body = future
        .named_children(&mut cursor)
        .find(|child| child.kind() == "block")?;
    let held = &source[body.byte_range()];
    let moves = source[future.start_byte()..body.start_byte()].contains("move");
    let before = source[node.start_byte()..body.start_byte()].matches('\n');
    let after = source[body.end_byte()..node.end_byte()].matches('\n');
    let (before, after) = ("\n".repeat(before.count()), "\n".repeat(after.count()));
    if !moves && !returns(body) {
        return Some(format!("({before}{held}{after})"));
    }
    let name = format!("future_{}", node.start_byte());
    let word = if moves { "move " } else { "" };
    Some(format!(
        "({{ let {name} = {before}{word}|| {held}; {name}(){after} }})"
    ))
}
pub(super) fn joined(node: Node<'_>, source: &str) -> Option<String> {
    let text = &source[node.byte_range()];
    let name = JOINS.iter().find(|name| text.starts_with(*name))?;
    let inner = text[name.len()..].trim();
    let inner = inner.strip_prefix('(')?.strip_suffix(')')?;
    let parts = super::macros::separated(inner)?;
    let parts: Vec<String> = parts
        .iter()
        .map(|part| format!("({part}).await, "))
        .collect();
    let lines = text.matches('\n').count();
    let written = parts.concat();
    let kept = written.matches('\n').count();
    Some(format!(
        "({written}{})",
        "\n".repeat(lines.checked_sub(kept)?)
    ))
}

const STRAIGHT: [&str; 11] = [
    "arguments",
    "await_expression",
    "call_expression",
    "expression_statement",
    "field_expression",
    "let_declaration",
    "parenthesized_expression",
    "return_expression",
    "try_expression",
    "tuple_expression",
    "reference_expression",
];

fn leaves(node: Node<'_>, end: usize) -> bool {
    let exits = matches!(
        node.kind(),
        "return_expression"
            | "try_expression"
            | "break_expression"
            | "continue_expression"
            | "macro_invocation"
    );
    let mut cursor = node.walk();
    exits && node.end_byte() <= end
        || node
            .named_children(&mut cursor)
            .any(|child| leaves(child, end))
}

impl<'t> Syntax<'t> {
    pub(super) fn is_later(&self, function: Node<'t>) -> bool {
        let mut cursor = function.walk();
        let words = function
            .children(&mut cursor)
            .find(|child| child.kind() == "function_modifiers");
        words.is_some_and(|words| {
            let mut words = self.text(words).split_whitespace();
            words.any(|word| word == "async")
        })
    }
    pub(super) fn started(&self, node: Node<'t>) -> Node<'t> {
        let node = unwrapped(node);
        let pinned = node
            .child_by_field_name("function")
            .is_some_and(|name| PINS.contains(&self.text(name)));
        let inner = node.child_by_field_name("arguments");
        match inner.filter(|held| pinned && held.named_child_count() == 1) {
            Some(held) => held
                .named_child(0)
                .map_or(node, |inner| self.started(inner)),
            None => node,
        }
    }

    pub(super) fn future(&self, name: Node<'t>) -> Option<Node<'t>> {
        let mut at = name;
        while let Some(parent) = at.parent() {
            if matches!(parent.kind(), "function_item" | "closure_expression") {
                return None;
            }
            let mut before = at.prev_named_sibling().filter(|_| parent.kind() == "block");
            while let Some(line) = before {
                if self.names(line, self.text(name)) {
                    return line.child_by_field_name("value");
                }
                before = line.prev_named_sibling();
            }
            at = parent;
        }
        None
    }

    fn names(&self, line: Node<'t>, name: &str) -> bool {
        line.kind() == "let_declaration"
            && line
                .child_by_field_name("pattern")
                .is_some_and(|pattern| self.mentions(pattern, name))
    }

    fn is_straight(&self, node: Node<'t>) -> bool {
        let mark = node.child_by_field_name("operator");
        STRAIGHT.contains(&node.kind())
            || node.kind() == "binary_expression"
                && mark.is_some_and(|mark| !matches!(self.text(mark), "&&" | "||"))
    }

    fn waits(&self, node: Node<'t>, name: &str) -> Option<Node<'t>> {
        let waited = node.kind() == "await_expression"
            && node
                .named_child(0)
                .is_some_and(|inner| self.text(inner) == name);
        if waited {
            return Some(node);
        }
        let mut children = Self::children(node).into_iter();
        children.find_map(|child| self.waits(child, name))
    }

    fn is_waited_later(&self, call: Node<'t>) -> bool {
        let line = call
            .parent()
            .filter(|line| line.kind() == "let_declaration");
        let pattern = line.and_then(|line| line.child_by_field_name("pattern"));
        let (Some(line), Some(pattern)) = (line, pattern) else {
            return false;
        };
        let calls = call
            .child_by_field_name("function")
            .is_some_and(|name| matches!(name.kind(), "identifier" | "scoped_identifier"));
        if pattern.kind() != "identifier" || !calls || self.text(call).contains("mut ") {
            return false;
        }
        let name = self.text(pattern);
        let mut next = line.next_named_sibling();
        while let Some(line) = next {
            if let Some(end) = self.waits(line, name) {
                let mut above = Some(end);
                while let Some(node) = above.filter(|node| *node != line) {
                    if !self.is_straight(node) {
                        return false;
                    }
                    above = node.parent();
                }
                return self.is_straight(line) && !leaves(line, end.start_byte());
            }
            if self.names(line, name) || leaves(line, usize::MAX) {
                return false;
            }
            next = line.next_named_sibling();
        }
        false
    }

    pub(super) fn is_awaited(&self, call: Node<'t>) -> bool {
        if self.is_waited_later(call) {
            return true;
        }
        let mut above = call.parent();
        while let Some(node) = above {
            if node.kind() == "await_expression" {
                let future = node.named_child(0);
                return future.is_some_and(|future| self.started(future) == call);
            }
            let passes = matches!(
                node.kind(),
                "parenthesized_expression" | "arguments" | "call_expression"
            );
            if !passes {
                return false;
            }
            above = node.parent();
        }
        false
    }
}
