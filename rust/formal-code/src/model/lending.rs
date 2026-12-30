//! A call of unknown code that can change values of the code: it answers their new values too.

use tree_sitter::Node;

use super::{
    Refusal,
    places::Place,
    shared::{
        Writers,
        mutable,
    },
    syntax::Syntax,
    translate::{
        Outcome,
        Translator,
        Value,
    },
    types::{
        Type,
        projection,
    },
};

const COMPARES: [&str; 6] = ["!=", "<", "<=", "==", ">", ">="];

impl<'t> Translator<'_, 't> {
    /// Whether the code only compares the answer of `node` with whole numbers, so that the answer is
    /// a number and keeps no reference.
    pub(super) fn is_counted(&self, node: Node<'t>) -> bool {
        let part = |node: Node<'t>, name: &str| node.child_by_field_name(name);
        let compared = |node: Node<'t>| {
            let above = node.parent().filter(|above| {
                let operator = part(*above, "operator").map(|sign| self.syntax.text(sign));
                above.kind() == "binary_expression"
                    && operator.is_some_and(|sign| COMPARES.contains(&sign))
            });
            above.is_some_and(|above| {
                let sides = [part(above, "left"), part(above, "right")];
                let mut others = sides.into_iter().flatten().filter(|side| *side != node);
                others.all(|side| side.kind() == "integer_literal")
            })
        };
        let top = self.handed_up(node);
        let above = top
            .parent()
            .filter(|above| above.kind() == "let_declaration");
        let Some(above) = above else {
            return compared(top);
        };
        let Some(pattern) = part(above, "pattern") else {
            return false;
        };
        let mut around = std::iter::successors(Some(node), Node::parent);
        let function = around.find(|node| node.kind() == "function_item");
        let (Some(function), "identifier") = (function, pattern.kind()) else {
            return false;
        };
        let name = self.syntax.text(pattern);
        let mut left = vec![function];
        let mut uses = 0;
        while let Some(held) = left.pop() {
            left.extend(Syntax::children(held));
            if held != pattern
                && Syntax::children(held).is_empty()
                && self.syntax.text(held) == name
            {
                uses += 1;
                if !compared(held) {
                    return false;
                }
            }
        }
        uses > 0
    }

    /// The largest expression around `node` whose value is the answer of `node`, or a part of it that
    /// the code goes on with.
    pub(super) fn handed_up(&self, node: Node<'t>) -> Node<'t> {
        let part = |node: Node<'t>, name: &str| node.child_by_field_name(name);
        let mut below = node;
        while let Some(above) = below.parent() {
            let goes_on = match above.kind() {
                "try_expression" | "await_expression" | "parenthesized_expression" => true,
                "field_expression" if part(above, "value") == Some(below) => {
                    let name = part(above, "field").map(|name| self.syntax.text(name));
                    name.is_some_and(|name| ["expect", "unwrap"].contains(&name))
                }
                "call_expression" => part(above, "function") == Some(below),
                _ => false,
            };
            if !goes_on {
                break;
            }
            below = above;
        }
        below
    }

    /// The outside value that `node` names, or the one that it is a part of.
    pub(super) fn outside_place(&mut self, node: Node<'t>) -> Option<Place<'t>> {
        let mut node = node;
        while self.reach.open {
            let saved = self.clone();
            if let Ok(place) = self.place(node)
                && !place.is_apart()
            {
                let outside = matches!(self.types.head(&place.value.ty), Type::Outside(_));
                return outside.then_some(place);
            }
            self.back_to(saved);
            node = node.child_by_field_name("value")?;
        }
        None
    }

    /// The items that a loop over `&mut` of an outside value goes through. Each one can be a way to
    /// change that value.
    pub(super) fn lent_items(&mut self, node: Node<'t>) -> Outcome<Option<Value>> {
        let form = self.syntax.form(node);
        let inner = form.filter(|form| form.kind == "lent" && self.reach.open);
        let Some(inner) = inner.and_then(|form| form.part("value")) else {
            return Ok(None);
        };
        let Some(place) = self.outside_place(inner) else {
            return Ok(None);
        };
        let held = self.value(inner)?;
        let Some(owner) = self.outer_owner(node, &held)? else {
            return Ok(None);
        };
        self.changeable(node, place.name)?;
        let gives = Type::List(Box::new(self.types.open()));
        let whole = format!("{owner} in turn");
        self.asked(node, whole, &[held], Some(gives), true)
            .map(Some)
    }

    pub(super) fn lent_place(&mut self, node: Node<'t>, why: &Refusal) -> Outcome<Place<'t>> {
        let place = self.place(node).map_err(|_| why.clone())?;
        if self.changeable(node, place.name).is_err() {
            self.declared_mutable(std::iter::once(place.name), why)?;
            return Err(why.clone());
        }
        Ok(place)
    }

    /// What the unknown code `whole` answers when `node` lends it the places `lent`. Each place then
    /// holds what that code leaves in it.
    pub(super) fn asked_lending(
        &mut self,
        node: Node<'t>,
        whole: String,
        values: &[Value],
        gives: Option<Type>,
        lent: &[(&'t str, Place<'t>)],
        why: &Refusal,
    ) -> Outcome<Value> {
        let mut around = std::iter::successors(Some(node), Node::parent);
        let function = around.find(|node| node.kind() == "function_item");
        let function = function.ok_or_else(|| why.clone())?;
        if self.frame.closure != 0 {
            self.declared_mutable(lent.iter().map(|(_, place)| place.name), why)?;
        }
        let mut changed = self
            .changed_by(node, function, false)
            .ok_or_else(|| why.clone())?;
        changed.extend(lent.iter().map(|(_, place)| place.name));
        changed.sort_unstable();
        changed.dedup();
        let fixed = self.fixed_among(function, &changed);
        let fixed: Vec<&str> = fixed.into_iter().map(|at| changed[at]).collect();
        let mut keeper = false;
        for name in &changed {
            if lent.iter().any(|(_, place)| place.name == *name) {
                continue;
            }
            if !self.shows_no_change(function, name) {
                return Err(why.clone());
            }
            keeper |= !fixed.contains(name);
        }
        let paths: Vec<&str> = lent.iter().map(|(path, _)| *path).collect();
        let free = self.keeps_none(node, &paths);
        if free {
            self.plain.borrow_mut().insert(node.id());
        }
        let loose = self.loose_after(node, &changed);
        let standard = self.standard_call(node);
        if standard.is_none()
            && !free
            && !self.is_thrown_away(node)
            && !self.is_counted(node)
            && !Writers::is_read(self.syntax, node, function)
            && !self.is_loose(loose.as_deref(), why)?
        {
            return Err(why.clone());
        }
        let raw = lends_raw(self.syntax.text(node));
        keeper &= standard.is_none();
        if (keeper || raw) && !self.is_loose(loose.as_deref(), why)? {
            return Err(why.clone());
        }
        if keeper || raw {
            self.keeps |= self.reaches_lent(&changed);
        }
        self.declared_mutable(lent.iter().map(|(_, place)| place.name), why)?;
        let answer = gives.or(standard);
        let answer = answer.unwrap_or_else(|| self.types.open());
        let mut parts = vec![answer.clone()];
        parts.extend(lent.iter().map(|(_, place)| place.value.ty.clone()));
        let count = parts.len();
        let at = self.answers.len();
        let found = self.asked_with(node, whole, values, Type::Tuple(parts), lent.len())?;
        self.answers[at].free = free;
        self.answers[at].loose = loose;
        let places = lent.iter().enumerate();
        self.answers[at].fixed = places
            .filter(|(_, (_, place))| fixed.contains(&place.name))
            .map(|(at, _)| at)
            .collect();
        for (at, (_, place)) in lent.iter().enumerate() {
            let root = self.variable(node, place.name)?.text;
            let part = projection(&found.text, at + 1, count);
            self.store_in(place, &root, &part);
        }
        if !free && !self.is_thrown_away(node) || changed.len() > 1 {
            self.loses(&changed);
        }
        Ok(Value {
            text: projection(&found.text, 0, count),
            ty: answer,
        })
    }

    /// The variables that the reference in `name` leads to, the nearest one first. What unknown code
    /// leaves in such a reference goes back into them.
    pub(super) fn led_to(&self, name: &str) -> Vec<&'t str> {
        let mut found: Vec<&'t str> = Vec::new();
        let mut held = self.find(name);
        while let Some(value) = held
            && let Some((_, to)) = self
                .frame
                .pointers
                .iter()
                .rev()
                .find(|(pointer, _)| *pointer == value.text)
            && !found.contains(&to.place.name)
        {
            found.push(to.place.name);
            held = self.find(to.place.name);
        }
        found
    }

    /// Whether one of `names`, or a variable that one of them leads to, belongs to the caller.
    pub(super) fn reaches_lent(&self, names: &[&'t str]) -> bool {
        let lent = |name: &&str| self.frame.lent.contains(name);
        names
            .iter()
            .any(|name| lent(name) || self.led_to(name).iter().any(lent))
    }

    /// Whether `name` holds one reference for as long as it lives.
    pub(super) fn is_steady_pointer(&self, node: Node<'t>, name: &str) -> bool {
        let mut around = std::iter::successors(Some(node), Node::parent);
        let function = around.find(|node| node.kind() == "function_item");
        function.is_some_and(|function| {
            let mut open = std::collections::HashSet::new();
            mutable(self.syntax, function, &mut open);
            self.is_pointer(name) && !open.contains(name)
        })
    }
}

/// Whether the code gives away a raw pointer. The code that gets it can keep it, whatever it answers.
pub(super) fn lends_raw(text: &str) -> bool {
    let pointers = ["*mut", "*const", "&raw ", "addr_of", "as_mut_ptr"];
    pointers.iter().any(|word| text.contains(word))
}
