//! An answer that lends the caller a place, such as `&mut self.v`. Nothing runs after it, so the
//! model gives the value of the place at that time.

use tree_sitter::Node;

use super::{
    syntax::Form,
    translate::{
        Outcome,
        Translator,
        Value,
    },
    types::Type,
};

const LENDING: [(&str, &str); 5] = [
    ("get_mut", "get"),
    ("first_mut", "first"),
    ("last_mut", "last"),
    ("as_mut", "as_ref"),
    ("as_deref_mut", "as_deref"),
];

const WHOLE: [&str; 2] = ["iter_mut", "as_mut_slice"];

const FOLLOWING: [&str; 15] = [
    "get_mut",
    "first_mut",
    "last_mut",
    "as_mut",
    "as_deref_mut",
    "unwrap",
    "expect",
    "ok_or",
    "ok_or_else",
    "find",
    "next",
    "nth",
    "last",
    "rev",
    "skip",
];

const HOLDING: [&str; 4] = ["Option", "Result", "Some", "Ok"];

impl<'t> Translator<'_, 't> {
    /// The type `T` of an answer `&mut T`.
    pub(super) fn lent_answer(&mut self, node: Node<'t>) -> Option<Outcome<Type>> {
        let above = self.lent_by(node)?;
        let held = node.child_by_field_name("type")?;
        self.keeps |= self.calling.as_slice() == [above.id()];
        Some(self.ty(held))
    }

    /// The function that answers with `&mut T`, when `node` is that type.
    fn lent_by(&self, node: Node<'t>) -> Option<Node<'t>> {
        let mut cursor = node.walk();
        let mut children = node.children(&mut cursor);
        if node.kind() != "reference_type"
            || !children.any(|child| child.kind() == "mutable_specifier")
        {
            return None;
        }
        let mut below = node;
        loop {
            let above = below.parent()?;
            match above.kind() {
                "function_item" => {
                    let result = above.child_by_field_name("return_type");
                    return (result == Some(below)).then_some(above);
                }
                "tuple_type" | "type_arguments" => {}
                "generic_type" => {
                    let name = above.child_by_field_name("type")?;
                    if !HOLDING.contains(&self.syntax.text(name)) {
                        return None;
                    }
                }
                _ => return None,
            }
            below = above;
        }
    }

    pub(super) fn lends_answer(&self, function: Node<'t>) -> bool {
        let mut left: Vec<Node<'t>> = function
            .child_by_field_name("return_type")
            .into_iter()
            .collect();
        while let Some(node) = left.pop() {
            if self.lent_by(node).is_some() {
                return true;
            }
            let mut cursor = node.walk();
            left.extend(node.named_children(&mut cursor));
        }
        false
    }

    /// Whether `node` is in a function that lends its answer.
    pub(super) fn is_lending(&self, node: Node<'t>) -> bool {
        let mut around = std::iter::successors(Some(node), Node::parent);
        let function = around.find(|node| node.kind() == "function_item");
        function.is_some_and(|function| self.lends_answer(function))
    }

    /// Whether the function answers with this place, or with a part of it, and does nothing after.
    pub(super) fn is_placed(&self, node: Node<'t>) -> bool {
        self.is_lending(node) && self.goes_out(node)
    }

    fn goes_out(&self, node: Node<'t>) -> bool {
        let mut held = node;
        loop {
            if self.is_last(held) {
                return true;
            }
            let Some(above) = held.parent() else {
                return false;
            };
            let field = |node: Node<'t>, name: &str| node.child_by_field_name(name);
            let follows = match above.kind() {
                "tuple_expression"
                | "arguments"
                | "try_expression"
                | "parenthesized_expression" => true,
                "field_expression" => {
                    let call = above.parent();
                    let name = field(above, "field").map(|name| self.syntax.text(name));
                    call.and_then(|call| field(call, "function")) == Some(above)
                        && name.is_some_and(|name| FOLLOWING.contains(&name))
                }
                "call_expression" => {
                    let called = field(above, "function");
                    called == Some(held)
                        || called.is_some_and(|name| HOLDING.contains(&self.syntax.text(name)))
                }
                _ => false,
            };
            if !follows {
                return false;
            }
            held = above;
        }
    }

    pub(super) fn placed(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let value = form.part("value").filter(|_| self.is_placed(node));
        self.value(value.ok_or_else(|| self.unknown(node))?)
    }

    /// The method that reads what `name` lends, when the call lends its answer to the caller.
    pub(super) fn reading(&mut self, node: Node<'t>, form: &Form<'t>, name: &'t str) -> &'t str {
        let read = LENDING.iter().find(|(lending, _)| *lending == name);
        let (Some((_, read)), Some(receiver)) = (read, form.part("receiver")) else {
            return name;
        };
        if !self.is_placed(node) || !self.is_of_library(receiver) {
            return name;
        }
        read
    }

    /// The list itself, when a call lends all of it to the caller.
    pub(super) fn lent_whole(&mut self, node: Node<'t>, form: &Form<'t>) -> Option<Node<'t>> {
        let name = self.syntax.text(form.part("name")?);
        let receiver = form.part("receiver")?;
        let whole = WHOLE.contains(&name) && self.is_placed(node) && self.is_of_library(receiver);
        whole.then_some(receiver)
    }

    fn is_of_library(&mut self, receiver: Node<'t>) -> bool {
        let saved = self.clone();
        let ty = self.value(receiver).map(|value| self.types.head(&value.ty));
        self.back_to(saved);
        matches!(
            ty,
            Ok(Type::List(_) | Type::Array(..) | Type::Map(..) | Type::Option(_))
        )
    }
}
