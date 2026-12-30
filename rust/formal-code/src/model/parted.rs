//! Parts of a list that the code changes, written as slices of that list.

use std::fmt::Write;

use tree_sitter::Node;

pub(super) fn is_name(text: &str) -> bool {
    !text.is_empty()
        && text
            .chars()
            .all(|letter| letter.is_alphanumeric() || letter == '_')
}

/// A method call: its receiver, the name of the method and what it takes.
fn method<'t, 's>(node: Node<'t>, source: &'s str) -> Option<(Node<'t>, &'s str, Vec<Node<'t>>)> {
    let function = node.child_by_field_name("function")?;
    let name = function.child_by_field_name("field")?;
    let arguments = node.child_by_field_name("arguments")?;
    let mut cursor = arguments.walk();
    let given = arguments.named_children(&mut cursor).collect();
    let receiver = function.child_by_field_name("value")?;
    Some((receiver, &source[name.byte_range()], given))
}

/// A name for the list that `text` stands for, and the statement that makes the name when the text
/// is more than a place.
fn listed(text: &str, held: String) -> Option<(String, String)> {
    let place = |letter: char| letter.is_alphanumeric() || matches!(letter, '_' | '.');
    if text.chars().all(place) {
        return Some((text.to_string(), String::new()));
    }
    let sliced = |letter: char| place(letter) || matches!(letter, '[' | ']' | ' ' | '+' | '*');
    let known = text.contains('[') && text.chars().all(sliced);
    known.then(|| {
        let made = format!("let {held} = &mut {text}; ");
        (held, made)
    })
}

fn own_methods(source: &str, names: &[&str]) -> bool {
    source.contains("DerefMut for")
        || names
            .iter()
            .any(|name| source.contains(&format!("fn {name}")))
}

pub(super) fn lines(text: &str) -> usize {
    text.matches('\n').count()
}

/// `let (a, b) = v.split_at_mut(n);` as one mutable slice of `v` for each part.
pub(super) fn split_in_two(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "let_declaration" || node.child_by_field_name("alternative").is_some() {
        return None;
    }
    let text = |node: Node<'_>| &source[node.byte_range()];
    let (list, name, given) = method(node.child_by_field_name("value")?, source)?;
    let [size] = given[..] else {
        return None;
    };
    if name != "split_at_mut" || own_methods(source, &[name]) {
        return None;
    }
    let pattern = node.child_by_field_name("pattern")?;
    let parts = text(pattern).strip_prefix('(')?.strip_suffix(')')?;
    let (first, second) = parts.split_once(',')?;
    let (first, second) = (first.trim(), second.trim().trim_end_matches(','));
    let base = if first == "_" { second } else { first };
    let (cut, held) = (format!("{base}_cut"), format!("{base}_list"));
    let root = text(list).split(['.', '[']).next()?;
    if first == second
        || !is_name(first)
        || !is_name(second)
        || [first, second].contains(&root)
        || [&cut, &held].iter().any(|name| source.contains(*name))
    {
        return None;
    }
    let (list, named) = listed(text(list), held)?;
    let mut made = format!("{named}let {cut}: usize = {};", text(size));
    for (name, range) in [(first, format!("..{cut}")), (second, format!("{cut}.."))] {
        if name != "_" {
            made.extend([" let ", name, " = &mut ", &list, "[", &range, "];"]);
        }
    }
    let more = lines(text(node)).saturating_sub(lines(&made));
    Some(made + &"\n".repeat(more))
}

/// `0..*n / 2`, which the grammar reads as a product of the range `0..`, with its end in brackets.
pub(super) fn ended_range(node: Node<'_>, above: Option<Node<'_>>, source: &str) -> Option<String> {
    let outer = above.filter(|above| above.kind() == "binary_expression");
    let inner = outer.is_some_and(|outer| outer.child_by_field_name("left") == Some(node));
    if node.kind() != "binary_expression" || inner {
        return None;
    }
    let mut range = node;
    while range.kind() == "binary_expression" {
        range = range.child_by_field_name("left")?;
    }
    let from = &source[range.byte_range()];
    let open = range.kind() == "range_expression" && from.ends_with("..");
    let rest = &source[range.end_byte()..node.end_byte()];
    let signs = rest.starts_with(['*', '-', '&']);
    (open && signs).then(|| format!("{from}({rest})"))
}

/// `let (a, b) = (&mut x, &mut y);` as a line for each part.
pub(super) fn each_lent(node: Node<'_>, source: &str) -> Option<String> {
    let part = |name: &str| node.child_by_field_name(name);
    if node.kind() != "let_declaration" || part("type").is_some() || part("alternative").is_some() {
        return None;
    }
    let parts = |node: Node<'_>, kind: &str| {
        let mut cursor = node.walk();
        let held: Vec<&str> = node
            .named_children(&mut cursor)
            .map(|held| &source[held.byte_range()])
            .collect();
        (node.kind() == kind).then_some(held)
    };
    let names = parts(part("pattern")?, "tuple_pattern")?;
    let values = parts(part("value")?, "tuple_expression")?;
    let bare = |name: &str| name.strip_prefix("mut ").unwrap_or(name).trim().to_string();
    let lends = |value: &&str| value.starts_with("&mut ") || value.contains("_mut(");
    let plain = names
        .iter()
        .all(|name| is_name(&bare(name)) && *name != "_");
    let mut around = std::iter::successors(node.parent(), Node::parent);
    let mut function = || around.find(|held| held.kind() == "function_item");
    let moved = values.iter().all(|value| is_name(value))
        && function().is_some_and(|function| {
            let text = &source[function.start_byte()..node.start_byte()];
            let lent = |value: &&str| text.contains(&format!("{value}: &mut "));
            values.iter().any(lent)
        });
    if names.len() != values.len() || !plain || !(moved || values.iter().any(lends)) {
        return None;
    }
    let mut made = String::new();
    for (at, (name, value)) in names.iter().zip(&values).enumerate() {
        let is_part = |letter: char| letter.is_alphanumeric() || letter == '_';
        let mut words = value.split(|letter: char| !is_part(letter));
        if words.any(|word| names[..at].iter().any(|before| bare(before) == word)) {
            return None;
        }
        made.extend(["let ", name, " = ", value, "; "]);
    }
    let made = made.trim_end().to_string();
    let more = lines(&source[node.byte_range()]).saturating_sub(lines(&made));
    Some(made + &"\n".repeat(more))
}

/// The item of a loop before the code changes it, a name that no code uses.
const ITEM: &str = "formal_item";

/// The methods whose answer gives one item at a time.
const LAZY: [&str; 16] = [
    "bytes",
    "chars",
    "chunks",
    "copied",
    "cloned",
    "drain",
    "enumerate",
    "into_iter",
    "iter",
    "keys",
    "lines",
    "range",
    "rev",
    "values",
    "windows",
    "zip",
];

/// The text of each function `name` of the code, from its parameters to its body.
fn heads_of<'s>(source: &'s str, name: &str) -> impl Iterator<Item = &'s str> {
    let start = format!("fn {name}");
    let starts: Vec<usize> = source.match_indices(&start).map(|(at, _)| at).collect();
    starts.into_iter().filter_map(move |at| {
        let head = &source[at + start.len()..];
        let head = &head[..head.find('{').unwrap_or(head.len())];
        head.starts_with(['(', '<']).then_some(head)
    })
}

fn takes_itself(head: &str) -> bool {
    let part = |letter: char| !letter.is_alphanumeric() && letter != '_';
    head.split(part).any(|word| word == "self")
}

/// Whether a function gives an array. Its `map` runs the closure on every item at once.
fn gives_array(head: &str, source: &str) -> bool {
    let Some((_, given)) = head.rsplit_once("->") else {
        return false;
    };
    let given = given.trim_start();
    let part = |letter: char| !letter.is_alphanumeric() && letter != '_';
    let name = given.split(part).next().unwrap_or_default();
    let alias = format!("type {name}");
    let mut aliases = source.match_indices(&alias).map(|(at, _)| &source[at..]);
    given.starts_with('[')
        || !name.is_empty()
            && aliases.any(|text| {
                let text = text.split(';').next().unwrap_or_default();
                text.split_once('=')
                    .is_some_and(|(_, held)| held.trim_start().starts_with('['))
            })
}

fn leaves(node: Node<'_>) -> bool {
    let kinds = [
        "await_expression",
        "macro_invocation",
        "return_expression",
        "try_expression",
    ];
    let mut cursor = node.walk();
    kinds.contains(&node.kind()) || node.named_children(&mut cursor).any(leaves)
}

/// `for x in items.iter().map(|y| f(y)) { .. }` with the call of the closure at the start of the
/// body. Rust runs the closure just before each turn, so nothing changes.
pub(super) fn over_mapped(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "for_expression" {
        return None;
    }
    let part = |name: &str| node.child_by_field_name(name);
    let text = |node: Node<'_>| &source[node.byte_range()];
    let (pattern, value, body) = (part("pattern")?, part("value")?, part("body")?);
    let (items, "map", given) = method(value, source)? else {
        return None;
    };
    let is_lazy = method(items, source).is_some_and(|(_, name, _)| {
        LAZY.contains(&name)
            && !heads_of(source, name).any(|head| gives_array(head, source))
            && !heads_of(source, "map").any(takes_itself)
    });
    let [closure] = given.as_slice() else {
        return None;
    };
    if !is_lazy || closure.kind() != "closure_expression" || text(*closure).starts_with("move") {
        return None;
    }
    let (taken, made) = (
        closure.child_by_field_name("parameters")?,
        closure.child_by_field_name("body")?,
    );
    let taken = match (taken.named_child(0), taken.named_child_count()) {
        (Some(taken), 1) => text(taken),
        _ => return None,
    };
    if leaves(made) {
        return None;
    }
    let before = &source[node.start_byte()..pattern.start_byte()];
    let gap = "\n".repeat(lines(&source[items.end_byte()..made.start_byte()]));
    let after = "\n".repeat(lines(&source[made.end_byte()..body.start_byte()]));
    let inside = text(body).strip_prefix('{')?;
    Some(format!(
        "{before}{ITEM} in {} {gap}{{ let {} = {{ let {taken} = {ITEM}; {} }};{after}{inside}",
        text(items),
        text(pattern),
        text(made),
    ))
}

/// Where the pattern of a loop holds the item that the innermost call of `value` gives, and that
/// call.
fn innermost<'t>(value: Node<'t>, pattern: Node<'t>, source: &str) -> Option<(Node<'t>, Node<'t>)> {
    let (receiver, name, _) = method(value, source)?;
    let at = match name {
        "chunks_mut" | "chunks_exact_mut" => return Some((value, pattern)),
        "rev" | "skip" | "take" | "step_by" => return innermost(receiver, pattern, source),
        "zip" => 0,
        "enumerate" => 1,
        _ => return None,
    };
    let whole = pattern.kind() == "tuple_pattern" && pattern.named_child_count() == 2;
    innermost(receiver, pattern.named_child(at).filter(|_| whole)?, source)
}

/// A loop over `v.chunks_mut(n)` as a loop over the numbers of the chunks. Each turn takes one slice
/// of `v`.
pub(super) fn over_places(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "for_expression" {
        return None;
    }
    let text = |node: Node<'_>| &source[node.byte_range()];
    let value = node.child_by_field_name("value")?;
    let body = node.child_by_field_name("body")?;
    let (chunks, item) = innermost(value, node.child_by_field_name("pattern")?, source)?;
    let (list, method, given) = method(chunks, source)?;
    let (name, [size]) = (text(item), &given[..]) else {
        return None;
    };
    let base = name.trim_start_matches('_');
    let [at, wide, held] = ["at", "wide", "list"].map(|word| format!("{base}_{word}"));
    let used = [&at, &wide, &held]
        .iter()
        .any(|name| source.contains(*name));
    if !is_name(name) || base.is_empty() || used || own_methods(source, &[method, "len"]) {
        return None;
    }
    let (list, named) = listed(text(list), held)?;
    let (count, end) = if method == "chunks_mut" {
        let count = format!("{list}.len().div_ceil({wide})");
        (
            count,
            format!("{at} * {wide} + {wide}.min({list}.len() - {at} * {wide})"),
        )
    } else {
        (
            format!("{list}.len() / {wide}"),
            format!("({at} + 1) * {wide}"),
        )
    };
    let start = node.start_byte();
    let before = &source[start..item.start_byte()];
    let between = &source[item.end_byte()..chunks.start_byte()];
    let after = &source[chunks.end_byte()..body.start_byte()];
    let inner = text(body).strip_prefix('{')?;
    Some(format!(
        "{{ {named}let {wide}: usize = {}; {before}{at}{between}(0..{count}){after}{{ let {name} = &mut {list}[{at} * {wide}..{end}];{inner} }}",
        text(*size),
    ))
}

/// A function or a changing closure `node` where a parameter that is a pattern gets a name. The body
/// then starts with a `let` that takes it apart: `f((mut a, b): T)` becomes `f(given_0_: T)`.
pub(super) fn named_patterns(node: Node<'_>, source: &str) -> Option<String> {
    let text = |node: Node<'_>| &source[node.byte_range()];
    let closure = node.kind() == "closure_expression";
    let changing = |holder: Node<'_>| {
        let mut cursor = holder.walk();
        let mut children = holder.children(&mut cursor);
        holder.kind() == "let_declaration"
            && children.any(|child| child.kind() == "mutable_specifier")
    };
    let asked = if closure {
        node.parent().is_some_and(changing)
    } else {
        node.kind() == "function_item"
    };
    let body = node.child_by_field_name("body").filter(|_| asked)?;
    let list = node.child_by_field_name("parameters")?;
    let mut cursor = list.walk();
    let mut parts = source[node.start_byte()..list.start_byte()].to_string();
    let (mut at, mut lets) = (list.start_byte(), String::new());
    for (place, child) in list.named_children(&mut cursor).enumerate() {
        let pattern = child.child_by_field_name("pattern").unwrap_or(child);
        let split = matches!(
            pattern.kind(),
            "tuple_pattern" | "struct_pattern" | "tuple_struct_pattern" | "slice_pattern"
        );
        let words = text(pattern);
        if !split || !closure && !words.contains("mut ") || words.contains('\n') {
            continue;
        }
        let name = format!("given_{place}_");
        let _ = write!(lets, "let {words} = {name}; ");
        parts.push_str(&source[at..pattern.start_byte()]);
        parts.push_str(&name);
        at = pattern.end_byte();
    }
    if lets.is_empty() {
        return None;
    }
    parts.push_str(&source[at..body.start_byte()]);
    let whole = text(body);
    let _ = match whole.strip_prefix('{').filter(|_| body.kind() == "block") {
        Some(rest) => write!(parts, "{{ {lets}{rest}"),
        None => write!(parts, "{{ {lets}{whole} }}"),
    };
    Some(parts)
}

/// `S { mut a, b }` as a pattern, written `S { a: mut a, b }`.
pub(super) fn named_fields(node: Node<'_>, source: &str) -> Option<String> {
    let text = &source[node.byte_range()];
    let name = text.strip_prefix("mut ").map(str::trim)?;
    let short = node.child_by_field_name("pattern").is_none();
    (node.kind() == "field_pattern" && short).then(|| format!("{name}: mut {name}"))
}

/// `let v = &mut made();` where the new value gets a name first.
pub(super) fn held_first(node: Node<'_>, source: &str) -> Option<String> {
    let part = |name: &str| node.child_by_field_name(name);
    let text = |node: Node<'_>| &source[node.byte_range()];
    let mut lent = part("value").filter(|_| node.kind() == "let_declaration")?;
    let inner = |node: Node<'_>| node.kind() == "parenthesized_expression";
    while inner(lent) {
        lent = lent.named_child(0)?;
    }
    let mut cursor = lent.walk();
    let mutable = lent
        .children(&mut cursor)
        .any(|child| child.kind() == "mutable_specifier");
    let made = lent.child_by_field_name("value").filter(|_| mutable)?;
    let mut value = made;
    while inner(value) {
        value = value.named_child(0)?;
    }
    let new = matches!(
        value.kind(),
        "call_expression" | "macro_invocation" | "array_expression" | "struct_expression"
    );
    let name = text(part("pattern")?);
    if lent.kind() != "reference_expression" || !new || !is_name(name) || name == "_" {
        return None;
    }
    let ty = match part("type") {
        Some(ty) => format!(": {}", text(ty).strip_prefix("&mut ")?),
        None => String::new(),
    };
    let own = format!("{name}_own_");
    let after = node
        .parent()
        .map_or("", |block| &source[node.end_byte()..block.end_byte()]);
    let marks = [format!("{name} = "), format!("mut {name}")];
    let again = marks.iter().any(|mark| after.contains(mark.as_str()));
    let start = if again { "let mut " } else { "let " };
    Some(format!(
        "let mut {own}{ty} = {}; {start}{name} = &mut {own};",
        text(made)
    ))
}
