//! The types that later code gives to the answers of unknown code. formal names the type of an answer
//! as soon as the code uses it. When code further down shows that it is an outside type with a name,
//! formal reads the function again with that type from the start.

use tree_sitter::Node;

use super::{
    translate::{
        Outcome,
        Translator,
        Value,
    },
    types::Type,
};

/// Whether `whole` names the type of an answer, which nothing in the code told.
fn is_answer(whole: &str) -> bool {
    let mut left = whole;
    while let Some(rest) = left.strip_suffix(" part") {
        left = rest;
    }
    left.ends_with("()")
}

impl<'t> Translator<'_, 't> {
    /// The type of the answer that `key` names.
    pub(super) fn named_later(&mut self, key: &str) -> Type {
        let whole = self.last_name(key);
        self.foreign_type(&whole)
    }

    fn last_name(&self, key: &str) -> String {
        let learnt = self.reach.learnt.borrow();
        let names = std::iter::successors(Some(key), |key| learnt.get(*key).map(String::as_str));
        names.last().unwrap_or(key).to_string()
    }

    /// The outside type of the values that the case `path` makes, such as `Event` for `Event::Key`. The
    /// parameters of a type that has some stay open.
    pub(super) fn type_of_case(&mut self, path: &str) -> Option<Type> {
        let (above, case) = path.rsplit_once("::")?;
        let name = above.rsplit("::").next().unwrap_or(above);
        let plain = |word: &str| {
            word.starts_with(char::is_uppercase)
                && word
                    .chars()
                    .all(|letter| letter.is_alphanumeric() || letter == '_')
        };
        let generic = self.generics.iter().any(|(held, _)| *held == name);
        if !plain(case) || !plain(name) || name == "Self" || generic || self.types_here(above) {
            return None;
        }
        Some(self.type_at(above))
    }

    /// The outside type that `path` names without its parameters.
    pub(super) fn type_at(&mut self, path: &str) -> Type {
        let name = path.rsplit("::").next().unwrap_or(path);
        let whole = self.whole_path(path);
        if self.syntax.writes_text(&format!("{name}<")) {
            self.named_later(&format!("{whole}()"))
        } else {
            self.foreign_type(&whole)
        }
    }

    /// Gives `subject` the type that a pattern with the case `path` tells, when nothing told it yet.
    pub(super) fn names_subject(
        &mut self,
        node: Node<'t>,
        path: &str,
        subject: &Value,
    ) -> Outcome<()> {
        let untold = match self.types.head(&subject.ty) {
            Type::Open(_) => !self.types.is_number(&subject.ty),
            Type::Outside(name) => {
                let mut types = self.outer_types.iter();
                types.any(|(held, whole)| **held == *name && is_answer(whole))
            }
            _ => false,
        };
        if untold && let Some(ty) = self.type_of_case(path) {
            self.same(node, &subject.ty, &ty)?;
        }
        Ok(())
    }

    /// Whether later code gave the answer of `whole` its type. That code can use the answer through a
    /// type it converts to, so the answer itself can still hold a reference.
    pub(super) fn is_named_later(&self, whole: &str) -> bool {
        let start = format!("{whole}()");
        let learnt = self.reach.learnt.borrow();
        learnt.keys().any(|key| key.starts_with(&start))
    }

    /// Remembers the type of an answer when the code at `node` uses it as another outside type, and says
    /// whether that is new. An operator can take two types, so it tells nothing.
    pub(super) fn learns_type(&self, node: Node<'t>, left: &Type, right: &Type) -> bool {
        if !self.reach.open || node.kind() == "binary_expression" {
            return false;
        }
        let Some((Type::Outside(left), Type::Outside(right))) = self.types.apart(left, right)
        else {
            return false;
        };
        let whole = |name: &str| {
            let found = self.outer_types.iter().find(|(held, _)| held == name);
            found.map(|(_, whole)| whole.clone())
        };
        let (Some(left), Some(right)) = (whole(&left), whole(&right)) else {
            return false;
        };
        let (answer, ty) = if is_answer(&left) {
            (left, right)
        } else {
            (right, left)
        };
        let learns = is_answer(&answer)
            && self.last_name(&answer) == answer
            && self.last_name(&ty) != answer;
        if learns {
            self.reach.learnt.borrow_mut().insert(answer, ty);
        }
        learns
    }
}
