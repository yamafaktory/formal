//! Parts of a list that the code changes, written as slices of that list.

use tree_sitter::Node;

fn is_name(text: &str) -> bool {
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

fn lines(text: &str) -> usize {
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
