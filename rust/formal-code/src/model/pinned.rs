//! A receiver behind `Pin`. `Pin<&mut Self>` gives the same value as `&mut Self`, so formal writes
//! the plain receiver, once no call of the function names what only `Pin` has.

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
    let ty = ["std::pin::", "core::pin::", "pin::"]
        .iter()
        .find_map(|path| ty.strip_prefix(path))
        .unwrap_or(&ty);
    match ty {
        "Pin<&mutSelf>" => Some("&mut self"),
        "Pin<&Self>" => Some("&self"),
        _ => None,
    }
}

fn pinned<'t>(function: Node<'t>, source: &str) -> Option<Node<'t>> {
    let parameters = function.child_by_field_name("parameters")?;
    let mut cursor = parameters.walk();
    let mut held = parameters.named_children(&mut cursor);
    held.find(|node| receiver(*node, source).is_some())
}

fn padded(text: &str, old: &str) -> String {
    let lines = old.matches('\n').count() - text.matches('\n').count();
    format!("{text}{}", "\n".repeat(lines))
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
        None => plain_call(node, source)?,
        Some(text) => {
            let body = node.parent()?.parent()?.child_by_field_name("body")?;
            let body = squeezed(&source[body.byte_range()]);
            let holds = |name: &str| body.contains(&format!("self.{name}("));
            if OWN.into_iter().any(holds) || body.contains("Pin::") {
                return None;
            }
            padded(text, &source[node.byte_range()])
        }
    };
    (!source.contains("struct Pin")).then_some(text)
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
    fn a_part_of_a_pin_stays() {
        let source =
            "impl P { fn a(self: Pin<&mut Self>) { self.map_unchecked_mut(|p| &mut p.q); } }";
        assert_eq!(rewritten(source).len(), 0);
    }

    #[test]
    fn a_pin_of_the_file_stays() {
        let source = "struct Pin<T>(T); impl P { fn a(self: Pin<&mut Self>) -> u8 { self.n } }";
        assert_eq!(rewritten(source).len(), 0);
    }
}
