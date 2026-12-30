//! What the names in a task stand for, and the macros that formal writes as plain code first.

use tree_sitter::{
    Node,
    Parser,
};

/// What a name of the function means in one task.
#[derive(Clone)]
pub(super) enum Held {
    /// A lock or an atomic, by its place in the list of shared values.
    Shared(usize),
    /// One end of a channel, and whether this task owns it.
    Sender(usize, bool),
    Receiver(usize, bool),
    /// The value behind a lock that this task holds.
    Guard(usize),
    /// A field of the state, with its type.
    Local(String, String),
    Handle(usize),
    Handles(Vec<usize>),
    Scope,
    /// The text of an input or of the count of a loop, with its type.
    Number(String, String),
    /// A name whose value another task owns now.
    Gone,
}

pub(super) fn children(node: Node<'_>) -> Vec<Node<'_>> {
    let mut cursor = node.walk();
    node.named_children(&mut cursor)
        .filter(|child| !child.is_extra() && child.kind() != "empty_statement")
        .collect()
}

pub(super) fn plain(mut node: Node<'_>) -> Node<'_> {
    while matches!(
        node.kind(),
        "parenthesized_expression" | "expression_statement"
    ) && let Some(inner) = node.named_child(0)
    {
        node = inner;
    }
    node
}

/// The code that `node` starts a task with.
pub(super) fn started<'t>(node: Node<'t>, text: &str) -> Option<Node<'t>> {
    let node = plain(node);
    let function = node.child_by_field_name("function")?;
    let name = &text[function.byte_range()];
    let known = [
        "thread::spawn",
        "std::thread::spawn",
        "tokio::spawn",
        "task::spawn",
        "tokio::task::spawn",
    ];
    let scoped = function.kind() == "field_expression"
        && function
            .child_by_field_name("field")
            .is_some_and(|method| text[method.byte_range()] == *"spawn");
    if !known.contains(&name) && !scoped {
        return None;
    }
    children(node.child_by_field_name("arguments")?)
        .first()
        .copied()
}

pub(super) fn any<'t>(node: Node<'t>, test: &dyn Fn(Node<'t>) -> bool) -> bool {
    test(node) || children(node).into_iter().any(|child| any(child, test))
}

pub(super) fn starts_tasks(body: Node<'_>, text: &str) -> bool {
    any(body, &|node| started(node, text).is_some())
}

/// `text` with each check and each print written as plain code, on the same lines.
pub(super) fn plain_checks(text: &str) -> String {
    let mut parser = Parser::new();
    if parser
        .set_language(&tree_sitter_rust::LANGUAGE.into())
        .is_err()
    {
        return text.to_string();
    }
    let Some(tree) = parser.parse(text, None) else {
        return text.to_string();
    };
    let mut found = Vec::new();
    let mut left = vec![tree.root_node()];
    while let Some(node) = left.pop() {
        let whole = &text[node.byte_range()];
        if node.kind() == "macro_invocation"
            && let Some(plain) = plain_check(whole)
        {
            let lost = whole.matches('\n').count() - plain.matches('\n').count();
            found.push((node.byte_range(), plain + &"\n".repeat(lost)));
        } else {
            left.extend(children(node));
        }
    }
    found.sort_by_key(|(range, _)| std::cmp::Reverse(range.start));
    let mut text = text.to_string();
    for (range, plain) in found {
        text.replace_range(range, &plain);
    }
    text
}

fn plain_check(whole: &str) -> Option<String> {
    let (name, rest) = whole.split_once('!')?;
    let inner = rest.trim().strip_prefix('(')?.strip_suffix(')')?;
    let parts = split(inner);
    let part = |at: usize| parts.get(at).map(|part| part.trim());
    match name.trim() {
        "assert" | "debug_assert" => Some(format!("if !({}) {{ panic!() }}", part(0)?)),
        "assert_eq" | "debug_assert_eq" => Some(format!(
            "if !(({}) == ({})) {{ panic!() }}",
            part(0)?,
            part(1)?
        )),
        "assert_ne" | "debug_assert_ne" => Some(format!(
            "if ({}) == ({}) {{ panic!() }}",
            part(0)?,
            part(1)?
        )),
        "print" | "println" | "eprint" | "eprintln" => {
            let read = parts.iter().skip(1).filter(|part| part.contains('('));
            let read: Vec<String> = read
                .map(|part| format!("let _ = {};", part.trim()))
                .collect();
            Some(read.join(" "))
        }
        _ => None,
    }
}

/// The parts of `text` between the commas that no bracket holds.
fn split(text: &str) -> Vec<&str> {
    let (mut depth, mut from, mut quoted, mut escaped) = (0usize, 0, false, false);
    let mut parts = Vec::new();
    for (at, letter) in text.char_indices() {
        match letter {
            _ if escaped => escaped = false,
            '\\' if quoted => escaped = true,
            '"' => quoted = !quoted,
            _ if quoted => {}
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(&text[from..at]);
                from = at + 1;
            }
            _ => {}
        }
    }
    if !text[from..].trim().is_empty() {
        parts.push(&text[from..]);
    }
    parts
}
