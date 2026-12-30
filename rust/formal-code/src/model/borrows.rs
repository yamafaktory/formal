//! What the rules of Rust for `&mut` tell about the answer of a call, from the code after it.

use tree_sitter::Node;

use super::{
    shared::Writers,
    syntax::Syntax,
    translate::Translator,
};

pub(super) fn any_in<'t>(node: Node<'t>, test: &dyn Fn(Node<'t>) -> bool) -> bool {
    test(node) || {
        let mut cursor = node.walk();
        let mut below = node.children(&mut cursor);
        below.any(|child| any_in(child, test))
    }
}

/// Whether the code reaches a place in `node` that `test` accepts each time that it runs past
/// `node`, or leaves the function there.
fn on_the_way<'t>(node: Node<'t>, test: &dyn Fn(Node<'t>) -> bool) -> bool {
    let apart = ["block", "match_block", "closure_expression", "async_block"];
    test(node)
        || !apart.contains(&node.kind()) && {
            let mut cursor = node.walk();
            let mut below = node.children(&mut cursor);
            below.any(|child| on_the_way(child, test))
        }
}

pub(super) fn binds<'t>(syntax: &Syntax<'t>, node: Node<'t>, name: &str) -> bool {
    let part = node.child_by_field_name("pattern");
    let part = part.or_else(|| node.child_by_field_name("parameters"));
    part.is_some_and(|part| {
        any_in(part, &|held| {
            held.child_count() == 0 && syntax.text(held) == name
        })
    })
}

/// The code that runs while the names of `above` live.
fn after(above: Node<'_>) -> Vec<Node<'_>> {
    let body = match above.kind() {
        "let_declaration" => {
            let next = above.next_named_sibling();
            return std::iter::successors(next, Node::next_named_sibling).collect();
        }
        "let_condition" => above.parent().and_then(|whole| {
            let body = whole.child_by_field_name("consequence");
            body.or_else(|| whole.child_by_field_name("body"))
        }),
        _ => None,
    };
    body.map_or_else(Vec::new, Syntax::children)
}

impl<'t> Translator<'_, 't> {
    /// Whether the code after `node` shows that its answer keeps no `&mut` to the values that `paths`
    /// name. Rust compiles a use of such a value only when no holder of a `&mut` to it is in use
    /// later, or goes away later with code of its own.
    pub(super) fn keeps_none(&self, node: Node<'t>, paths: &[&str]) -> bool {
        let above = self.handed_up(node).parent();
        let pattern = above.and_then(|above| above.child_by_field_name("pattern"));
        let (Some(above), Some(pattern)) = (above, pattern) else {
            return false;
        };
        let part =
            above.kind() != "let_condition" || self.syntax.text(pattern).starts_with("Some(");
        let mut cursor = above.walk();
        let mut parts = above.children(&mut cursor);
        let changes = parts.any(|part| {
            part.kind() == "mutable_specifier"
                || part == pattern && any_in(part, &|held| held.kind() == "mutable_specifier")
        });
        let names = Writers::names(self.syntax, pattern);
        if names.is_empty() || changes || !part || self.is_risky(node) {
            return false;
        }
        let after = after(above);
        paths.iter().all(|path| {
            let root = path.split('.').next().unwrap_or(path);
            names.iter().all(|name| {
                let visible = |held: &Node<'t>| {
                    let hides =
                        |held| binds(self.syntax, held, root) || binds(self.syntax, held, name);
                    !any_in(*held, &hides)
                };
                let seen: Vec<Node<'t>> = after.iter().copied().take_while(visible).collect();
                self.shows_it(&seen, seen.len() == after.len(), path, name)
            })
        })
    }

    fn shows_it(&self, after: &[Node<'t>], whole: bool, path: &str, name: &str) -> bool {
        let is = |held: Node<'t>, text: &str| {
            let plain = matches!(held.kind(), "identifier" | "self" | "field_expression");
            plain && self.syntax.text(held) == text
        };
        let used = |held: Node<'t>| is(held, path);
        let named = |node: Node<'t>| {
            let mut words = self
                .syntax
                .text(node)
                .split(|letter: char| !letter.is_alphanumeric() && letter != '_');
            words.any(|word| word == name)
        };
        let Some(at) = after.iter().position(|node| on_the_way(*node, &used)) else {
            return false;
        };
        if whole && !after.iter().any(|node| named(*node)) {
            return true;
        }
        let ends = [
            "return_expression",
            "break_expression",
            "continue_expression",
        ];
        let leaves = |held: Node<'t>| ends.contains(&held.kind());
        let later = after[at + 1..]
            .iter()
            .any(|node| any_in(*node, &|held| is(held, name)));
        later && !on_the_way(after[at], &leaves)
    }
}
