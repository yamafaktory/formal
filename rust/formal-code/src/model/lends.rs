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

    /// The name that `node` reads a part of.
    fn root(&self, mut node: Node<'t>) -> Option<&'t str> {
        loop {
            match node.kind() {
                "identifier" | SELF => return Some(self.syntax.text(node)),
                "field_expression"
                | "index_expression"
                | "unary_expression"
                | "parenthesized_expression"
                | "try_expression"
                | "reference_expression" => {
                    node = Syntax::children(node)
                        .into_iter()
                        .find(|child| child.kind() != "mutable_specifier")?;
                }
                "call_expression" => {
                    let called = node.child_by_field_name("function")?;
                    if called.kind() != "field_expression" {
                        return None;
                    }
                    node = called;
                }
                _ => return None,
            }
        }
    }

    /// Adds the names that `node` itself lends, or answers `false` when one of them has no name.
    fn lent_by(&self, node: Node<'t>, names: &mut Vec<&'t str>) -> bool {
        match node.kind() {
            "macro_invocation" => {
                let mut waiting = vec![node];
                while let Some(node) = waiting.pop() {
                    if matches!(node.kind(), "identifier" | SELF) {
                        names.push(self.syntax.text(node));
                    }
                    waiting.extend(Syntax::children(node));
                }
                !self.syntax.text(node).contains('{')
            }
            "mutable_specifier" => {
                let around = node.parent();
                let borrow = around.filter(|around| around.kind() == "reference_expression");
                let Some(value) = borrow.and_then(|around| around.child_by_field_name("value"))
                else {
                    return false;
                };
                let root = self.root(value);
                names.extend(root);
                root.is_some()
            }
            "field_identifier" => {
                let root = node.parent().and_then(|around| self.root(around));
                names.extend(root);
                root.is_some()
            }
            SELF => {
                names.push(SELF);
                true
            }
            "identifier" => {
                names.push(self.syntax.text(node));
                !self.syntax.text(node).ends_with("_mut")
            }
            _ => false,
        }
    }

    /// The names of all the values that `node` lends, when each of them has one.
    fn lending(&self, node: Node<'t>, names: &mut Vec<&'t str>) -> bool {
        (!self.lends(node) || self.lent_by(node, names))
            && Syntax::children(node)
                .into_iter()
                .all(|child| self.lending(child, names))
    }

    fn found(&self, node: Node<'t>) -> bool {
        self.lends(node)
            || Syntax::children(node)
                .into_iter()
                .any(|child| self.found(child))
    }

    fn lends(&self, node: Node<'t>) -> bool {
        match node.kind() {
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
        }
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
        self.lends_of(node)
            .is_some_and(|(lends, body)| !lends.found(body))
    }

    /// The names of the values that the function around `node` lends as a `&mut`, with those that
    /// are a `&mut` of the caller. There is no answer when one of the values has no name.
    pub(super) fn lent_by_name(&self, node: Node<'t>) -> Option<(Vec<&'t str>, bool)> {
        let (lends, body) = self.lends_of(node)?;
        let mut names = Vec::new();
        let whole = lends.lending(body, &mut names);
        names.sort_unstable();
        names.dedup();
        let caller = names.iter().any(|name| lends.lent.contains(name));
        whole.then_some((names, caller))
    }

    fn lends_of(&self, node: Node<'t>) -> Option<(Lends<'_, 't>, Node<'t>)> {
        let mut around = std::iter::successors(Some(node), Node::parent);
        let function = around.find(|node| node.kind() == "function_item")?;
        let list = function.child_by_field_name("parameters")?;
        let body = function.child_by_field_name("body")?;
        let mut lends = Lends {
            syntax: self.syntax,
            changed: HashSet::new(),
            lent: HashSet::new(),
        };
        lends.names(list);
        lends.names(body);
        Some((lends, body))
    }
}
