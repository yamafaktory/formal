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
    /// A `thread::scope`, by its number.
    Scope(usize),
    /// The text of an input or of the count of a loop, with its type.
    Number(String, String),
    /// A name whose value another task owns now.
    Gone,
}

pub(super) fn children(node: Node<'_>) -> Vec<Node<'_>> {
    let mut cursor = node.walk();
    node.named_children(&mut cursor)
        .filter(|child| {
            !child.is_extra() && !["empty_statement", "attribute_item"].contains(&child.kind())
        })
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

/// The value, the method and the inputs of a call such as `value.method(inputs)`.
pub(super) fn method<'t, 's>(
    node: Node<'t>,
    text: &'s str,
) -> Option<(Node<'t>, &'s str, Vec<Node<'t>>)> {
    let function = node.child_by_field_name("function")?;
    let name = function.child_by_field_name("field")?;
    let given = node.child_by_field_name("arguments")?;
    let owner = function.child_by_field_name("value")?;
    Some((plain(owner), &text[name.byte_range()], children(given)))
}

/// Whether `node` can be a call that starts a task.
fn can_start(node: Node<'_>, text: &str) -> bool {
    let function = node.child_by_field_name("function");
    let name = function.map_or("", |function| &text[function.byte_range()]);
    let ends = |word: &str| {
        name.strip_suffix(word)
            .is_some_and(|start| start.ends_with([':', '.']))
    };
    node.kind() == "call_expression" && (ends("spawn") || ends("scope") || name == "spawn")
}

pub(super) fn any<'t>(node: Node<'t>, test: &dyn Fn(Node<'t>) -> bool) -> bool {
    test(node) || children(node).into_iter().any(|child| any(child, test))
}

pub(super) fn starts_tasks(body: Node<'_>, text: &str) -> bool {
    any(body, &|node| can_start(node, text))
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
            && !whole
                .split_once('!')
                .is_some_and(|(name, _)| text.contains(&format!("macro_rules! {}", name.trim())))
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
            let is_name = |part: &str| {
                let part = part.trim();
                part.chars()
                    .all(|letter| letter.is_alphanumeric() || letter == '_')
            };
            let given = parts.iter().skip(1);
            let named = |part: &&&str| {
                let mut sides = part.splitn(2, '=');
                let name = sides.next().is_some_and(is_name);
                name && sides.next().is_some_and(|value| !value.starts_with('='))
            };
            if given.clone().any(|part| named(&part)) {
                return None;
            }
            let read = given.filter(|part| !is_name(part));
            let read: Vec<String> = read.map(|part| format!("({})", part.trim())).collect();
            Some(match read.as_slice() {
                [] => "()".to_string(),
                read => format!("{{ let _ = ({}); }}", read.join(", ")),
            })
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
