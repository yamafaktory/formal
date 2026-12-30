//! A receiver with a type, such as `self: Arc<Self>`. `Pin`, `Box`, `Rc` and `Arc` hold the same
//! value as the type in them, so formal writes the plain receiver, once no call of the function
//! names what only `Pin` has.

use tree_sitter::Node;

const OWN: [&str; 9] = [
    "as_mut",
    "as_ref",
    "get_mut",
    "get_ref",
    "get_unchecked_mut",
    "into_ref",
    "map_unchecked",
    "map_unchecked_mut",
    "set",
];

fn squeezed(text: &str) -> String {
    text.split_whitespace().collect()
}

fn receiver(node: Node<'_>, source: &str) -> Option<&'static str> {
    if node.kind() != "parameter" || node.child_by_field_name("pattern")?.kind() != "self" {
        return None;
    }
    let ty = squeezed(&source[node.child_by_field_name("type")?.byte_range()]);
    let mut cursor = node.walk();
    let own = node
        .children(&mut cursor)
        .any(|part| part.kind() == "mutable_specifier");
    let (mark, held) = if let Some(held) = ty.strip_prefix("&mut") {
        ("&mut self", held)
    } else if let Some(held) = ty.strip_prefix('&') {
        ("&self", held)
    } else if own {
        ("mut self", ty.as_str())
    } else {
        ("self", ty.as_str())
    };
    match in_library(held) {
        "Pin<&mutSelf>" if !mark.starts_with('&') => Some("&mut self"),
        "Pin<&Self>" if !mark.starts_with('&') => Some("&self"),
        "Self" | "Box<Self>" => Some(mark),
        "Rc<Self>" | "Arc<Self>" if !clones(node, source) => Some(mark),
        _ => None,
    }
}

fn in_library(ty: &str) -> &str {
    let modules = ["pin", "boxed", "rc", "sync"];
    let path = ty.rsplit_once("::").filter(|(path, _)| {
        let plain = ["std::", "core::", "alloc::"]
            .iter()
            .find_map(|library| path.strip_prefix(library));
        modules.contains(&plain.unwrap_or(path))
    });
    path.map_or(ty, |(_, name)| name)
}

/// Whether the function copies its receiver while the file writes a `clone` of its own. The copy of
/// an `Arc` does not run that code.
fn clones(node: Node<'_>, source: &str) -> bool {
    let function = node.parent().and_then(|list| list.parent());
    let text = function.map_or("", |function| &source[function.byte_range()]);
    source.contains("fn clone(") && squeezed(text).contains("self.clone()")
}

fn is_pinned(node: Node<'_>, source: &str) -> bool {
    let ty = node.child_by_field_name("type");
    ty.is_some_and(|ty| source[ty.byte_range()].contains("Pin"))
}

fn pinned<'t>(function: Node<'t>, source: &str) -> Option<Node<'t>> {
    let parameters = function.child_by_field_name("parameters")?;
    let mut cursor = parameters.walk();
    let mut held = parameters.named_children(&mut cursor);
    held.find(|node| receiver(*node, source).is_some() && is_pinned(*node, source))
}

fn padded(text: &str, old: &str) -> String {
    let lines = old.matches('\n').count() - text.matches('\n').count();
    format!("{text}{}", "\n".repeat(lines))
}

/// What `Pin::get_mut(self)` and its kind mean, once the receiver is a plain one.
fn plain_path(node: Node<'_>, source: &str) -> Option<String> {
    let function = squeezed(&source[node.child_by_field_name("function")?.byte_range()]);
    let (path, name) = function.rsplit_once("::")?;
    let arguments = node.child_by_field_name("arguments")?;
    let given = squeezed(&source[arguments.byte_range()]);
    let text = match (name, given.as_str()) {
        ("get_mut" | "get_unchecked_mut" | "into_inner", "(self)") => "self",
        ("as_mut", "(&mutself)") => "(&mut *self)",
        ("get_ref", "(self)") | ("as_ref", "(&self)") => "(&*self)",
        _ => return None,
    };
    let mut around = std::iter::successors(Some(node), Node::parent);
    let known = in_library(path) == "Pin"
        && pinned(around.find(|node| node.kind() == "function_item")?, source).is_some();
    known.then(|| padded(text, &source[node.byte_range()]))
}

/// Whether the function still names what only a `Pin` has. The calls that formal writes plain go
/// first. A method that no code of the file writes stays an unknown one.
fn needs_pin(node: Node<'_>, source: &str) -> bool {
    if node.kind() == "call_expression" {
        if plain_call(node, source)
            .or_else(|| plain_path(node, source))
            .is_some()
        {
            return true;
        }
        let function = node.child_by_field_name("function");
        let text = function.map_or_default(|function| squeezed(&source[function.byte_range()]));
        let given = node.child_by_field_name("arguments");
        let given = given.map_or_default(|given| squeezed(&source[given.byte_range()]));
        let own = |name: &str| OWN.contains(&name) && source.contains(&format!("fn {name}"));
        let place = given.starts_with("(&mutself.") || given.starts_with("(&mut*");
        if text.strip_prefix("self.").is_some_and(own)
            || text.contains("Pin::") && given.contains("self") && !place
        {
            return true;
        }
    }
    let mut cursor = node.walk();
    let mut parts = node.named_children(&mut cursor);
    parts.any(|part| needs_pin(part, source))
}

fn plain_call(node: Node<'_>, source: &str) -> Option<String> {
    let function = node.child_by_field_name("function")?;
    let value = function.child_by_field_name("value")?;
    let name = &source[function.child_by_field_name("field")?.byte_range()];
    if node.kind() != "call_expression" || value.kind() != "self" || !OWN.contains(&name) {
        return None;
    }
    let mut around = std::iter::successors(Some(node), Node::parent);
    pinned(around.find(|node| node.kind() == "function_item")?, source)?;
    let arguments = node.child_by_field_name("arguments")?;
    let used = node
        .parent()
        .is_some_and(|above| above.kind() == "field_expression");
    let text = match (name, arguments.named_child(0)) {
        ("get_mut" | "get_unchecked_mut", None) => "self".to_string(),
        (name, None) if used && !name.starts_with("map") => "self".to_string(),
        ("as_mut", None) => "(&mut *self)".to_string(),
        ("as_ref" | "get_ref" | "into_ref", None) => "(&*self)".to_string(),
        ("set", Some(value)) if arguments.named_child_count() == 1 => {
            format!("{{ *self = {}; }}", &source[value.byte_range()])
        }
        _ => return None,
    };
    Some(padded(&text, &source[node.byte_range()]))
}

pub(super) fn unpinned(node: Node<'_>, source: &str) -> Option<String> {
    if !matches!(node.kind(), "parameter" | "call_expression") {
        return None;
    }
    let text = match receiver(node, source) {
        None => plain_call(node, source).or_else(|| plain_path(node, source))?,
        Some(text) => {
            let body = node.parent()?.parent()?.child_by_field_name("body")?;
            if is_pinned(node, source) && needs_pin(body, source) {
                return None;
            }
            padded(text, &source[node.byte_range()])
        }
    };
    let own = |name| source.contains(&format!("struct {name}"));
    (!["Pin", "Box", "Rc", "Arc"].into_iter().any(own)).then_some(text)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rewritten(source: &str) -> Vec<String> {
        fn found(node: Node<'_>, source: &str, held: &mut Vec<String>) {
            held.extend(unpinned(node, source));
            let mut cursor = node.walk();
            for child in node.named_children(&mut cursor) {
                found(child, source, held);
            }
        }
        let mut parser = tree_sitter::Parser::new();
        let index = crate::grammar("a.rs").expect("a grammar");
        parser
            .set_language(&(crate::GRAMMARS[index].language)())
            .expect("a language");
        let tree = parser.parse(source, None).expect("a tree");
        let mut held = Vec::new();
        found(tree.root_node(), source, &mut held);
        held
    }

    #[test]
    fn a_pinned_receiver_becomes_a_plain_one() {
        let source = "impl P { fn a(mut self: Pin<&mut Self>) -> u8 { self.n } }";
        assert_eq!(rewritten(source), ["&mut self"]);
    }

    #[test]
    fn what_only_a_pin_has_goes_first() {
        let source = "impl P { fn a(self: Pin<&mut Self>) { self.as_mut().b(); self.set(P(1)); } }";
        assert_eq!(rewritten(source), ["self", "{ *self = P(1); }"]);
    }

    #[test]
    fn a_part_of_a_pin_is_an_unknown_call() {
        let part = "fn a(self: Pin<&mut Self>) { self.map_unchecked_mut(|p| &mut p.q); }";
        assert_eq!(rewritten(&format!("impl P {{ {part} }}")), ["&mut self"]);
        let own = format!("impl P {{ {part} fn map_unchecked_mut(&mut self) {{}} }}");
        assert_eq!(rewritten(&own).len(), 0);
    }

    #[test]
    fn a_pin_of_the_file_stays() {
        let source = "struct Pin<T>(T); impl P { fn a(self: Pin<&mut Self>) -> u8 { self.n } }";
        assert_eq!(rewritten(source).len(), 0);
    }
}
