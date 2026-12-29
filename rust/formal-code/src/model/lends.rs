//! Whether a function lends a value of its own in a way that lets another one change it later.

use std::collections::HashSet;

use tree_sitter::Node;

use super::{
    shared::is_plain_type,
    syntax::Syntax,
    translate::Translator,
};

const SELF: &str = "self";

fn above<'t>(node: Node<'t>, kind: &str) -> Option<Node<'t>> {
    std::iter::successors(node.parent(), Node::parent).find(|node| node.kind() == kind)
}

/// Whether `node` is where a `mut` only lets the code change a name.
fn declares_name(node: Node<'_>) -> bool {
    node.parent().is_some_and(|around| {
        matches!(
            around.kind(),
            "let_declaration" | "parameter" | "self_parameter" | "mut_pattern"
        ) && !around
            .children(&mut around.walk())
            .any(|child| child.kind() == "&")
    })
}

struct Lends<'s, 't> {
    syntax: &'s Syntax<'t>,
    /// The names that the code can change, and those that are a `&mut` themselves.
    changed: HashSet<&'t str>,
    lent: HashSet<&'t str>,
}

impl<'t> Lends<'_, 't> {
    fn names(&mut self, node: Node<'t>) {
        let name = |node: Node<'t>| {
            let mut waiting = vec![node];
            let mut found = Vec::new();
            while let Some(node) = waiting.pop() {
                if matches!(node.kind(), "identifier" | SELF) {
                    found.push(self.syntax.text(node));
                }
                waiting.extend(Syntax::children(node));
            }
            found
        };
        if node.kind() == "mutable_specifier"
            && let Some(around) = node.parent()
        {
            let borrows = around.kind() == "self_parameter" && !declares_name(node);
            let reference = around.kind() == "reference_type";
            let parameter = above(around, "parameter");
            if let Some(parameter) = parameter.filter(|_| reference) {
                let pattern = parameter.child_by_field_name("pattern");
                let found = pattern.map_or_default(name);
                self.lent.extend(found);
            } else if borrows {
                self.lent.insert(SELF);
            } else if around.kind() == "self_parameter" {
                self.changed.insert(SELF);
            } else if let Some(pattern) = around.child_by_field_name("pattern") {
                let found = name(pattern);
                self.changed.extend(found);
            } else if around.kind() == "mut_pattern" {
                let found = name(around);
                self.changed.extend(found);
            }
        }
        for child in Syntax::children(node) {
            self.names(child);
        }
    }

    /// Whether a call of `method` leaves the value that it is called on as it was.
    fn only_reads(&self, method: &str) -> bool {
        let own = self.syntax.named("function", method);
        !own.is_empty()
            && own.iter().all(|function| {
                let list = function.child_by_field_name("parameters");
                let first = list.and_then(|list| Syntax::children(list).first().copied());
                first.is_some_and(|first| {
                    first.kind() == "self_parameter" && !self.syntax.text(first).contains("mut")
                })
            })
    }

    fn uses(&self, node: Node<'t>) -> bool {
        let name = self.syntax.text(node);
        let lent = self.lent.contains(name);
        if !lent && !self.changed.contains(name) {
            return false;
        }
        if above(node, "closure_expression").is_some() || above(node, "macro_invocation").is_some()
        {
            return true;
        }
        let mut below = node;
        let mut whole = true;
        while let Some(around) = below.parent() {
            let field = |name: &str| around.child_by_field_name(name) == Some(below);
            match around.kind() {
                "field_expression" => {
                    let called = around.parent().filter(|call| {
                        call.kind() == "call_expression"
                            && call.child_by_field_name("function") == Some(around)
                    });
                    if called.is_some() {
                        let method = around.child_by_field_name("field");
                        return !method.is_some_and(|name| self.only_reads(self.syntax.text(name)));
                    }
                }
                "index_expression" if around.named_child(0) != Some(below) => {
                    return lent && whole;
                }
                "index_expression" | "unary_expression" | "parenthesized_expression" => {}
                "assignment_expression" | "compound_assignment_expr" if field("left") => {
                    return false;
                }
                _ => return lent && whole,
            }
            whole = false;
            below = around;
        }
        true
    }

    fn found(&self, node: Node<'t>) -> bool {
        let here = match node.kind() {
            "mutable_specifier" => !declares_name(node),
            "macro_invocation" => {
                let text = self.syntax.text(node);
                text.split(|letter: char| !letter.is_alphanumeric() && letter != '_')
                    .any(|word| {
                        word == "mut"
                            || word.ends_with("_mut")
                            || self.lent.contains(word)
                            || self.changed.contains(word)
                    })
            }
            "identifier" | "field_identifier" if self.syntax.text(node).ends_with("_mut") => true,
            "identifier" | SELF => self.uses(node),
            _ => false,
        };
        here || Syntax::children(node)
            .into_iter()
            .any(|child| self.found(child))
    }
}

impl<'t> Translator<'_, 't> {
    /// Whether the written answer of `function` names only types that can hold no reference.
    pub(super) fn answers_owned(&self, function: Node<'t>) -> bool {
        let Some(answer) = function.child_by_field_name("return_type") else {
            return true;
        };
        let text = self.syntax.text(answer);
        let words = text.split(|letter: char| !letter.is_alphanumeric() && letter != '_');
        let mut words = words.filter(|word| !word.is_empty());
        !text.contains(['&', '*'])
            && words.all(|word| {
                let own = above(function, "impl_item").filter(|_| word == "Self");
                let own = own.and_then(|held| held.child_by_field_name("type"));
                let word = own.map_or(word, |own| self.syntax.text(own));
                is_plain_type(word) || self.has_no_lifetime(word, &mut Vec::new())
            })
    }

    /// Whether nothing in the function around `node` can hold a `&mut` to a value that the function
    /// reads later. Only such a holder can change that value when it goes away.
    pub(super) fn lends_nothing(&self, node: Node<'t>) -> bool {
        let mut around = std::iter::successors(Some(node), Node::parent);
        let Some(function) = around.find(|node| node.kind() == "function_item") else {
            return false;
        };
        let (Some(list), Some(body)) = (
            function.child_by_field_name("parameters"),
            function.child_by_field_name("body"),
        ) else {
            return false;
        };
        let mut lends = Lends {
            syntax: self.syntax,
            changed: HashSet::new(),
            lent: HashSet::new(),
        };
        lends.names(list);
        lends.names(body);
        !lends.found(body)
    }
}
