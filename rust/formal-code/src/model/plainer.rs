//! Forms that formal rewrites as longer ones that mean the same.

use tree_sitter::Node;

/// The methods that call a function once for a value, with that value alone.
const TAKING_ONE: [&str; 6] = [
    "and_then",
    "filter_map",
    "flat_map",
    "for_each",
    "map",
    "map_err",
];

/// The methods of a number that a call can also name by its type.
const OF_THE_FIRST: [&str; 8] = [
    "clamp",
    "clone",
    "cmp",
    "max",
    "min",
    "partial_cmp",
    "to_owned",
    "to_string",
];

/// `let r = &mut (a + b);` with a name for the value that `r` refers to.
pub(super) fn with_a_name(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "let_declaration" {
        return None;
    }
    let part = |name: &str| node.child_by_field_name(name);
    let pattern = part("pattern").filter(|pattern| pattern.kind() == "identifier")?;
    let value = part("value").filter(|value| value.kind() == "reference_expression")?;
    let mut inner = value.child_by_field_name("value")?;
    if part("alternative").is_some() || !source[value.byte_range()].starts_with("&mut ") {
        return None;
    }
    while inner.kind() == "parenthesized_expression" {
        inner = inner.named_child(0)?;
    }
    if inner.kind() != "binary_expression" {
        return None;
    }
    let name = &source[pattern.byte_range()];
    let held = format!("{name}_held");
    if source.contains(&held) {
        return None;
    }
    let before = &source[node.start_byte()..value.start_byte()];
    let value = &source[inner.byte_range()];
    Some(format!("let mut {held} = {value}; {before}&mut {held};"))
}

/// A function with type arguments that a method such as `map` takes, as a closure that calls it.
pub(super) fn called_in_place(
    node: Node<'_>,
    above: Option<Node<'_>>,
    source: &str,
) -> Option<String> {
    let text = &source[node.byte_range()];
    let from_bytes = || {
        let (owner, name) = text.split_once("::")?;
        let number = owner.strip_prefix(['i', 'u'])?;
        let sized = number == "size" || number.parse::<u8>().is_ok();
        let named = ["from_be_bytes", "from_le_bytes", "from_ne_bytes"].contains(&name);
        (sized && named).then_some(())
    };
    let wanted = match node.kind() {
        "generic_function" => true,
        "scoped_identifier" => from_bytes().is_some(),
        _ => false,
    };
    let arguments = above
        .filter(|above| wanted && above.kind() == "arguments" && above.named_child_count() == 1)?;
    let function = arguments.parent()?.child_by_field_name("function")?;
    let method = function.child_by_field_name("field")?;
    let method = &source[method.byte_range()];
    TAKING_ONE
        .contains(&method)
        .then(|| format!("|taken_| {text}(taken_)"))
}

/// A call such as `u8::max(a, b)`, as the same call of a method.
pub(super) fn called_on_first(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "call_expression" {
        return None;
    }
    let function = &source[node.child_by_field_name("function")?.byte_range()];
    let (owner, name) = function.split_once("::")?;
    let number = owner.strip_prefix(['i', 'u']);
    let number = number.is_some_and(|size| size == "size" || size.parse::<u8>().is_ok());
    if !number || !OF_THE_FIRST.contains(&name) || source.contains(&format!("fn {name}")) {
        return None;
    }
    let arguments = node.child_by_field_name("arguments")?;
    let mut cursor = arguments.walk();
    let mut given = arguments.named_children(&mut cursor);
    let first = given.next()?;
    let mut inner = first;
    while matches!(
        inner.kind(),
        "parenthesized_expression" | "reference_expression" | "unary_expression"
    ) {
        inner = inner
            .child_by_field_name("value")
            .or(inner.named_child(0))?;
    }
    if inner.kind() == "integer_literal" {
        return None;
    }
    let rest: Vec<&str> = given.map(|held| &source[held.byte_range()]).collect();
    let first = &source[first.byte_range()];
    Some(format!("({first}).{name}({})", rest.join(", ")))
}

/// The declarations of outside functions in the body of a function, which do nothing when it runs.
pub(super) fn without_declarations(node: Node<'_>, source: &str) -> Option<String> {
    let inside = node.kind() == "foreign_mod_item"
        && node.parent().is_some_and(|above| above.kind() == "block");
    inside.then(|| {
        let lines = source[node.byte_range()].matches('\n').count();
        "\n".repeat(lines)
    })
}
