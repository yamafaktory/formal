//! A value that the code turns into one of a type that only the running program knows.

use tree_sitter::Node;

use super::{
    strangers::UNSIZED,
    syntax::{
        Form,
        Syntax,
    },
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::Type,
};

impl<'t> Translator<'_, 't> {
    fn is_unsized(&self, ty: &Type) -> bool {
        let Type::Outside(name) = self.types.head(ty) else {
            return false;
        };
        let held = self.outer_types.iter().find(|(held, _)| **held == *name);
        held.is_some_and(|(name, whole)| {
            whole.starts_with(UNSIZED) || self.unsized_ones.contains(name)
        })
    }

    /// Notes each part of the code that gives the answer, when that answer has such a type.
    pub(super) fn heads_for(&mut self, node: Node<'t>, ty: &Type) {
        if !self.reach.open {
            return;
        }
        let node = self.syntax.plain(node);
        match node.kind() {
            "loop_expression" => {
                for value in self.answers_of(node) {
                    self.heads_for(value, ty);
                }
                return;
            }
            "block" => {
                for value in self.answers_of(node) {
                    self.heads_for(value, ty);
                }
                if let Some(last) = Syntax::children(node).last() {
                    self.heads_for(*last, ty);
                }
                return;
            }
            "unsafe_block" | "else_clause" | "expression_statement" => {
                if !self.syntax.text(node).ends_with(';')
                    && let Some(inner) = Syntax::children(node).last()
                {
                    self.heads_for(*inner, ty);
                }
                return;
            }
            "if_expression" => {
                for part in ["consequence", "alternative"] {
                    if let Some(part) = node.child_by_field_name(part) {
                        self.heads_for(part, ty);
                    }
                }
                return;
            }
            "match_expression" => {
                let body = node.child_by_field_name("body");
                for arm in body.map_or_else(Vec::new, Syntax::children) {
                    if let Some(value) = arm.child_by_field_name("value") {
                        self.heads_for(value, ty);
                    }
                }
                return;
            }
            _ => {}
        }
        let head = self.types.head(ty);
        let form = self.syntax.form(node);
        if matches!(head, Type::Outside(_)) || form.is_some_and(Form::is_place) {
            self.aims.insert(node.id(), head);
            return;
        }
        let Some(form) = form else {
            return;
        };
        let inner = match (form.kind, head) {
            ("some", Type::Option(inner))
            | ("good", Type::Result(inner, _))
            | ("bad", Type::Result(_, inner)) => *inner,
            ("tuple", Type::Tuple(types)) => {
                let items: Vec<Node<'t>> = form.all("item").collect();
                if items.len() == types.len() {
                    for (item, ty) in items.into_iter().zip(&types) {
                        self.heads_for(item, ty);
                    }
                }
                return;
            }
            _ => return,
        };
        if let Some(value) = form.part("value") {
            self.heads_for(value, &inner);
        }
    }

    pub(super) fn aimed(&mut self, node: Node<'t>, value: Value) -> Outcome<Value> {
        match self.aims.get(&node.id()).cloned() {
            Some(ty) => self.behind(node, value, &ty),
            None => Ok(value),
        }
    }

    pub(super) fn behind(&mut self, node: Node<'t>, value: Value, wanted: &Type) -> Outcome<Value> {
        let held = self.types.head(&value.ty);
        let wanted = self.types.head(wanted);
        if !self.reach.open || held == wanted || held == Type::Never {
            return Ok(value);
        }
        let known = !matches!(held, Type::Open(_));
        let turns = known && (self.is_unsized(&wanted) || self.is_outcome(&held, &wanted));
        if !turns && !self.is_foreign(&value.ty, &wanted) {
            return Ok(value);
        }
        if self.learns_type(node, &held, &wanted) {
            return Err(self.unmatched(node));
        }
        if self.goes_away(node)? {
            return Err(refusal(node, "code outside the file can change this value"));
        }
        self.turned_into(node, value, wanted)
    }

    /// Whether two types differ, and one of them holds a type that no file here holds. The code
    /// compiles, so they are two names of one type, or Rust turns the first into the second.
    fn is_foreign(&self, held: &Type, wanted: &Type) -> bool {
        (self.types.has_outside(held) || self.types.has_outside(wanted))
            && !self.types.clone().unify(held, wanted)
    }

    /// Whether the code writes an outcome where its answer has a type that no file here holds, such
    /// as an alias of `Result`.
    fn is_outcome(&mut self, held: &Type, wanted: &Type) -> bool {
        let Type::Outside(name) = wanted else {
            return false;
        };
        let bad = match held {
            Type::Option(_) => return true,
            Type::Result(_, bad) => bad,
            _ => return false,
        };
        if matches!(self.types.head(bad), Type::Open(_)) {
            let fault = self.fault_of(name);
            self.types.unify(bad, &fault);
        }
        true
    }
}
