//! A lock that the code takes for one statement, as `m.lock().unwrap().push(1)` does. Rust keeps the
//! guard until the statement ends, so formal gives that guard a name in a block around the
//! statement. Then the model follows what the statement writes in the lock.

use tree_sitter::Node;

use super::{
    locks::UNWRAPS,
    syntax::Syntax,
};

/// The name of the guard, which no code uses.
const GUARD: &str = "formal_guard";
const VALUE: &str = "formal_value";

const TAKES: [&str; 3] = ["borrow_mut", "lock", "write"];

/// The methods of the library that give a reference to change what they are called on.
const LENDS: [&str; 10] = [
    "as_deref_mut",
    "as_mut",
    "entry",
    "first_mut",
    "get_mut",
    "iter_mut",
    "last_mut",
    "peek_mut",
    "range_mut",
    "values_mut",
];

/// The other methods of the library that change what they are called on.
const CHANGES: [&str; 33] = [
    "append",
    "clear",
    "dedup",
    "drain",
    "extend",
    "extend_from_slice",
    "fill",
    "get_or_insert",
    "get_or_insert_with",
    "insert",
    "pop",
    "pop_back",
    "pop_first",
    "pop_front",
    "pop_last",
    "push",
    "push_back",
    "push_front",
    "push_str",
    "remove",
    "replace",
    "resize",
    "retain",
    "reverse",
    "sort",
    "sort_by",
    "sort_by_key",
    "sort_unstable",
    "split_off",
    "swap",
    "swap_remove",
    "take",
    "truncate",
];

/// The value and the method of a call of a method.
fn method<'t, 's>(node: Node<'t>, source: &'s str) -> Option<(Node<'t>, &'s str)> {
    let function = node.child_by_field_name("function")?;
    let is_call = node.kind() == "call_expression" && function.kind() == "field_expression";
    let field = function.child_by_field_name("field").filter(|_| is_call)?;
    Some((
        function.child_by_field_name("value")?,
        &source[field.byte_range()],
    ))
}

/// The expression that `node` starts from, one step closer to the variable.
fn inner(node: Node<'_>) -> Option<Node<'_>> {
    match node.kind() {
        "call_expression" => {
            let function = node.child_by_field_name("function")?;
            let is_method = function.kind() == "field_expression";
            function.child_by_field_name("value").filter(|_| is_method)
        }
        "field_expression" | "reference_expression" => node.child_by_field_name("value"),
        "index_expression"
        | "unary_expression"
        | "parenthesized_expression"
        | "try_expression"
        | "await_expression" => node.named_child(0),
        _ => None,
    }
}

fn takes(node: Node<'_>, source: &str) -> bool {
    let is_empty = node
        .child_by_field_name("arguments")
        .is_some_and(|arguments| arguments.named_child_count() == 0);
    is_empty && method(node, source).is_some_and(|(_, name)| TAKES.contains(&name))
}

/// The expression below `node` that takes a lock and gives its guard, with the methods called on
/// what the guard holds.
fn guard<'t, 's>(node: Node<'t>, source: &'s str) -> Option<(Node<'t>, Vec<&'s str>)> {
    let mut found: Option<Node<'t>> = None;
    let mut names = Vec::new();
    let mut at = node;
    loop {
        if takes(at, source) {
            let guard = found.unwrap_or(at);
            return (guard != node).then_some((guard, names));
        }
        let called = method(at, source).map(|(_, name)| name);
        let opens = matches!(at.kind(), "try_expression" | "await_expression")
            || called.is_some_and(|name| UNWRAPS.contains(&name));
        if opens {
            found = found.or(Some(at));
        } else {
            names.extend(called);
            if at.kind() != "field_expression"
                || at.parent().and_then(|call| method(call, source)).is_none()
            {
                found = None;
            }
        }
        at = inner(at)?;
    }
}

/// The methods of the library that only read a value.
const READS: [&str; 8] = [
    "abs", "as_bytes", "as_str", "is_empty", "is_some", "len", "max", "min",
];

/// Whether nothing in `node` runs code that can take a lock or change a value.
fn is_plain(node: Node<'_>, source: &str) -> bool {
    let runs = match node.kind() {
        "macro_invocation" | "await_expression" | "try_expression" | "index_expression" => true,
        "call_expression" => {
            let name = node.child_by_field_name("function");
            let name = name.map_or("", |name| &source[name.byte_range()]);
            let last = name.rsplit("::").next().unwrap_or(name);
            let reads = method(node, source).is_some_and(|(_, name)| {
                READS.contains(&name) && !source.contains(&format!("fn {name}"))
            });
            !reads && !last.starts_with(char::is_uppercase)
        }
        _ => false,
    };
    !runs
        && Syntax::children(node)
            .into_iter()
            .all(|child| is_plain(child, source))
}

fn around<'s>(node: Node<'_>, guard: Node<'_>, source: &'s str) -> [&'s str; 3] {
    [
        &source[node.start_byte()..guard.start_byte()],
        &source[guard.byte_range()],
        &source[guard.end_byte()..node.end_byte()],
    ]
}

fn writes(name: &str, source: &str) -> bool {
    CHANGES.contains(&name)
        || LENDS.contains(&name)
        || source.contains(&format!("fn {name}(&mut self"))
}

/// `node` with a name for the guard that it takes and writes through.
pub(super) fn named_guard(node: Node<'_>, source: &str) -> Option<String> {
    let part = |name: &str| node.child_by_field_name(name);
    match node.kind() {
        "assignment_expression" | "compound_assignment_expr" => {
            let (left, right) = (part("left")?, part("right")?);
            let (guard, _) = guard(left, source)?;
            let [before, guard, after] = around(left, guard, source);
            let operator = &source[left.end_byte()..right.start_byte()];
            let right_text = &source[right.byte_range()];
            let plain = is_plain(right, source);
            if !plain && node.kind() == "compound_assignment_expr" {
                return None;
            }
            Some(if plain {
                format!(
                    "{{ let mut {GUARD} = {guard}; {before}{GUARD}{after}{operator}{right_text}; }}"
                )
            } else {
                format!(
                    "{{ let {VALUE} = {right_text}; let mut {GUARD} = {guard}; \
                     {before}{GUARD}{after}{operator}{VALUE}; }}"
                )
            })
        }
        "call_expression" => {
            let (guard, names) = guard(node, source)?;
            if !names.iter().any(|name| writes(name, source)) {
                return None;
            }
            let [before, guard, after] = around(node, guard, source);
            let text = format!("{{ let mut {GUARD} = {guard}; {before}{GUARD}{after} }}");
            let is_alone = node.parent().is_some_and(|above| {
                let alone = [
                    "expression_statement",
                    "let_declaration",
                    "block",
                    "match_arm",
                ];
                alone.contains(&above.kind())
            });
            Some(if is_alone { text } else { format!("({text})") })
        }
        "if_expression" | "match_expression" | "for_expression" => {
            let value = match node.kind() {
                "if_expression" => {
                    let condition = part("condition")?;
                    let is_let = condition.kind() == "let_condition";
                    condition.child_by_field_name("value").filter(|_| is_let)?
                }
                _ => part("value")?,
            };
            let (guard, names) = guard(value, source)?;
            if !names.iter().any(|name| LENDS.contains(name)) {
                return None;
            }
            let [before, guard, after] = around(node, guard, source);
            Some(format!(
                "{{ let mut {GUARD} = {guard}; {before}{GUARD}{after} }}"
            ))
        }
        _ => None,
    }
}
