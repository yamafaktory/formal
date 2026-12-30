//! The type of a value that a task keeps between two of its steps.

use tree_sitter::Node;

use super::names::children;

/// The start of the type of a whole number that no line tells. The place of the number comes after it,
/// because two numbers can have two types.
pub(super) const WHOLE: &str = "__whole";

pub(super) fn is_open(ty: &str) -> bool {
    ty.starts_with(WHOLE)
}

fn open_at(node: Node<'_>) -> String {
    format!("{WHOLE}{}_", node.start_byte())
}

/// The places of the numbers in `text` whose types no line tells.
pub(super) fn open_types(text: &str) -> Vec<String> {
    let mut found: Vec<String> = Vec::new();
    for part in text.split(WHOLE).skip(1) {
        let place = part.split('_').next().unwrap_or_default();
        let ty = format!("{WHOLE}{place}_");
        if !found.contains(&ty) {
            found.push(ty);
        }
    }
    found
}

/// The type of `node`, when the text around it says enough. `known` gives the type of a name.
pub(super) fn type_of<'t>(
    node: Node<'t>,
    source: &str,
    known: &dyn Fn(Node<'t>) -> Option<String>,
) -> Option<String> {
    if let Some(ty) = known(node) {
        return Some(ty);
    }
    let text = |node: Node<'_>| &source[node.byte_range()];
    let part = |name: &str| node.child_by_field_name(name);
    let of = |node: Node<'t>| type_of(node, source, known);
    match node.kind() {
        "integer_literal" => {
            let text = text(node);
            let at = text.find(['i', 'u']).filter(|_| !text.starts_with("0x"));
            Some(at.map_or_else(|| open_at(node), |at| text[at..].to_string()))
        }
        "boolean_literal" => Some("bool".to_string()),
        "char_literal" => Some("char".to_string()),
        "unit_expression" => Some("()".to_string()),
        "parenthesized_expression" | "unary_expression" => of(node.named_child(0)?),
        "type_cast_expression" => Some(text(part("type")?).to_string()),
        "struct_expression" => Some(text(part("name")?).to_string()),
        "binary_expression" => {
            let sign = text(part("operator")?);
            if ["==", "!=", "<", ">", "<=", ">=", "&&", "||"].contains(&sign) {
                return Some("bool".to_string());
            }
            let left = of(part("left")?);
            if ["<<", ">>"].contains(&sign) {
                return left;
            }
            let right = || of(part("right")?);
            match left {
                Some(ty) if is_open(&ty) => right().or(Some(ty)),
                Some(ty) => Some(ty),
                None => right(),
            }
        }
        "if_expression" => of(part("consequence")?),
        "block" => of(children(node).last().copied()?),
        "macro_invocation" => {
            let inner = text(node).strip_prefix("vec![")?.strip_suffix(']')?;
            let first = inner.split([';', ',']).next()?.trim();
            let digits = first.find(['i', 'u']).map_or(first, |at| &first[..at]);
            let whole = !digits.is_empty() && digits.chars().all(|letter| letter.is_ascii_digit());
            let ty = &first[digits.len()..];
            whole.then(|| match ty {
                "" => format!("Vec<{}>", open_at(node)),
                ty => format!("Vec<{ty}>"),
            })
        }
        "call_expression" => called(node, source, known),
        _ => None,
    }
}

fn called<'t>(
    node: Node<'t>,
    source: &str,
    known: &dyn Fn(Node<'t>) -> Option<String>,
) -> Option<String> {
    let function = node.child_by_field_name("function")?;
    let text = &source[function.byte_range()];
    let given = function.child_by_field_name("type_arguments");
    let method_of = function.child_by_field_name("function").unwrap_or(function);
    if method_of.kind() == "field_expression" {
        let function = method_of;
        let method = &source[function.child_by_field_name("field")?.byte_range()];
        if let Some(given) = given {
            let given = source[given.byte_range()].trim_matches(['<', '>']);
            return ["sum", "product"]
                .contains(&method)
                .then(|| given.to_string());
        }
        let owner = type_of(function.child_by_field_name("value")?, source, known);
        return match method {
            "len" | "count" => Some("usize".to_string()),
            "is_empty" | "is_some" | "is_none" | "contains" => Some("bool".to_string()),
            "clone" | "min" | "max" | "pow" | "abs" => owner,
            _ if method.starts_with("wrapping_") || method.starts_with("saturating_") => owner,
            _ => None,
        };
    }
    if text == "String::new" {
        return Some("String".to_string());
    }
    let mut root = node;
    while let Some(above) = root.parent() {
        root = above;
    }
    let mut cursor = root.walk();
    let own = root.named_children(&mut cursor).find(|item| {
        let name = item.child_by_field_name("name");
        item.kind() == "function_item"
            && name.is_some_and(|name| source[name.byte_range()] == *text)
    })?;
    if own.child_by_field_name("type_parameters").is_some() {
        return None;
    }
    let ty = own.child_by_field_name("return_type");
    Some(ty.map_or("()", |ty| &source[ty.byte_range()]).to_string())
}
