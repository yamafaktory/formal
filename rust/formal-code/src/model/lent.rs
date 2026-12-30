//! The arguments that a function changes for its caller, which the model gives back.

use tree_sitter::Node;

use super::{
    outside::COUNT,
    syntax::{
        Form,
        Syntax,
    },
    through::POINTING,
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::{
        Type,
        projection,
    },
};

pub(super) struct Done {
    pub(super) name: String,
    pub(super) parameters: Vec<Type>,
    pub(super) result: Type,
    pub(super) longer: Vec<usize>,
    pub(super) lent: Vec<usize>,
    pub(super) counts: bool,
}

impl Done {
    pub(super) fn gives(&self) -> Type {
        let mut parts = Vec::new();
        if self.lent.is_empty() || self.result != Type::Unit {
            parts.push(self.result.clone());
        }
        parts.extend(self.lent.iter().map(|at| self.parameters[*at].clone()));
        match parts.as_slice() {
            [only] => only.clone(),
            _ => Type::Tuple(parts),
        }
    }
}

fn is_part(letter: char) -> bool {
    letter.is_alphanumeric() || letter == '_'
}

impl<'t> Translator<'_, 't> {
    pub(super) fn checked(&self) -> bool {
        self.language.setting("borrow") == Some("checked")
    }

    pub(super) fn answer(&mut self, node: Node<'t>, value: &str) -> Outcome<()> {
        if self.frame.inlined {
            self.line(format!("return {value}"));
            return Ok(());
        }
        self.ends_values(node)?;
        let value = self.before_refresh(node, value)?;
        let mut parts = Vec::new();
        let gives_back = !self.frame.lent.is_empty() || !self.frame.carried.is_empty();
        if !gives_back || self.types.head(&self.frame.result) != Type::Unit {
            parts.push(value);
        }
        let mut carried = self.frame.carried.clone();
        for name in self.frame.lent.clone() {
            if name == COUNT {
                parts.append(&mut carried);
            }
            let held = self.frame.scope.iter().find(|held| held.name == name);
            parts.push(held.ok_or_else(|| self.unknown(node))?.text.clone());
        }
        parts.append(&mut carried);
        let text = match parts.as_slice() {
            [only] => only.clone(),
            _ => format!("({})", parts.join(", ")),
        };
        self.line(format!("return {text}"));
        Ok(())
    }

    pub(super) fn lent_names(&self, function: Node<'t>) -> Vec<&'t str> {
        let Some(form) = self.syntax.form(function) else {
            return Vec::new();
        };
        let mut names = Vec::new();
        for list in form.all("receiver").chain(form.all("parameters")) {
            for child in Syntax::children(list) {
                match self.syntax.form(child) {
                    Some(held) if held.part("changes").is_some() => match held.kind {
                        "receiver" => names.push("self"),
                        _ => names.extend(held.all("name").map(|name| self.syntax.text(name))),
                    },
                    _ => {}
                }
            }
        }
        names
    }

    pub(super) fn root(&self, node: Node<'t>) -> Option<&'t str> {
        let node = self.syntax.plain(node);
        let form = self.syntax.form(node)?;
        match form.kind {
            "name" => Some(self.syntax.text(node)),
            "get" | "part" | "item" | "lent" => self.root(form.part("value")?),
            "slice" if self.checked() => self.root(form.part("value")?),
            _ => None,
        }
    }

    pub(super) fn lends(&self, form: &Form<'t>) -> Vec<&'t str> {
        if form.kind == "lent" && self.checked() {
            let inner = form.part("value").and_then(|node| self.root(node));
            return inner.into_iter().collect();
        }
        if form.kind != "call" || !self.checked() {
            return Vec::new();
        }
        let mut names = Vec::new();
        if let (Some(receiver), Some(name)) = (form.part("receiver"), form.part("name"))
            && POINTING.contains(&self.syntax.text(name))
        {
            names.extend(self.root(receiver));
        }
        if self.is_changing(form) {
            names.extend(form.part("receiver").and_then(|node| self.root(node)));
        }
        for argument in form
            .part("arguments")
            .map_or_else(Vec::new, Syntax::children)
        {
            let lent = self
                .syntax
                .form(argument)
                .is_some_and(|form| form.kind == "lent");
            names.extend(self.root(argument).filter(|_| lent));
        }
        if let (Some(receiver), Some(name)) = (form.part("receiver"), form.part("name")) {
            let functions = self.syntax.named("function", self.syntax.text(name));
            let lent = functions
                .into_iter()
                .any(|function| self.lent_names(function).contains(&"self"));
            names.extend(self.root(receiver).filter(|_| lent));
        }
        names
    }

    pub(super) fn changeable(&self, node: Node<'t>, name: &str) -> Outcome<()> {
        let held = self.frame.scope.iter().rev().find(|held| held.name == name);
        if held.is_some_and(|held| held.fixed) {
            return Err(refusal(
                node,
                "formal cannot follow the reference that this line writes through",
            ));
        }
        Ok(())
    }

    pub(super) fn mutable(&self, node: Node<'t>) -> Vec<&'t str> {
        let mut names = Vec::new();
        let form = self.syntax.form(node);
        if form.is_some_and(|form| form.setting("is") == Some("mutable")) {
            self.leaves(node, &mut names);
            return names;
        }
        for child in Syntax::children(node) {
            names.extend(self.mutable(child));
        }
        names
    }

    pub(super) fn aliases(&self, node: Node<'t>) -> bool {
        let Some(form) = self.syntax.form(node) else {
            return Syntax::children(node)
                .into_iter()
                .any(|child| self.aliases(child));
        };
        match form.kind {
            "name" => {
                let name = self.syntax.text(node);
                self.frame.lent.contains(&name) || self.is_pointer(name)
            }
            "lent" => true,
            "group" => {
                form.setting("is") != Some("read")
                    && form.part("value").is_some_and(|value| self.aliases(value))
            }
            "if" | "elif" | "block" | "tuple" | "match" | "arm" | "some" | "good" | "bad"
            | "discard" => Syntax::children(node)
                .into_iter()
                .any(|child| self.aliases(child)),
            _ => false,
        }
    }

    pub(super) fn inner_arguments(
        &self,
        node: Node<'t>,
        arguments: &mut [Node<'t>],
    ) -> Outcome<Vec<Node<'t>>> {
        let mut lent = Vec::new();
        for argument in arguments {
            if let Some(form) = self.syntax.form(*argument)
                && form.kind == "lent"
            {
                *argument = form.part("value").ok_or_else(|| self.unknown(node))?;
                lent.push(*argument);
            } else if self.points(*argument) {
                lent.push(*argument);
            }
        }
        Ok(lent)
    }

    pub(super) fn reads_twice(&self, place: Node<'t>) -> Outcome<()> {
        let mut found = false;
        self.syntax.within(place, &mut |form| {
            let name = form.part("name").map(|name| self.syntax.text(name));
            let points = form.kind == "call" && name.is_some_and(|name| POINTING.contains(&name));
            let mut names = self.assigned(form);
            names.extend(self.lends(form));
            found |= !points && !names.is_empty();
        });
        if found {
            return Err(refusal(
                place,
                "the place that this call changes is found by a call that changes a value",
            ));
        }
        Ok(())
    }

    /// Refuses a place whose index another argument of the same call changes.
    fn stays_in_place(&self, done: &Done, at: usize, arguments: &[Node<'t>]) -> Outcome<()> {
        let mut read = Vec::new();
        self.syntax.within(arguments[at], &mut |form| {
            let parts = ["at", "from", "to"].into_iter();
            read.extend(parts.filter_map(|part| form.part(part)));
        });
        let read: Vec<&str> = read
            .into_iter()
            .flat_map(|part| {
                self.syntax
                    .text(part)
                    .split(|letter: char| !is_part(letter))
            })
            .collect();
        let mut names = Vec::new();
        for (place, other) in arguments.iter().enumerate() {
            if place == at {
                continue;
            }
            if done.lent.contains(&place) {
                names.extend(self.root(*other));
            }
            self.syntax.within(*other, &mut |form| {
                names.extend(self.assigned(form));
                names.extend(self.lends(form));
            });
        }
        if names.iter().any(|name| read.contains(name)) {
            return Err(refusal(
                arguments[at],
                "another argument changes where this call writes",
            ));
        }
        Ok(())
    }

    pub(super) fn give_back(
        &mut self,
        node: Node<'t>,
        done: &Done,
        arguments: &[Node<'t>],
        answer: &Value,
        carried: &[(usize, String)],
    ) -> Outcome<Value> {
        if done.lent.is_empty() {
            return Ok(answer.clone());
        }
        let first = usize::from(done.result != Type::Unit);
        let count = done.lent.len() + first;
        for (order, at) in done.lent.iter().enumerate() {
            if done.counts && order + 1 == done.lent.len() {
                let value = projection(&answer.text, first + order, count);
                self.line(format!("{COUNT} := {value}"));
                continue;
            }
            if let Some((_, to)) = carried.iter().find(|(held, _)| held == at) {
                let value = projection(&answer.text, first + order, count);
                self.store(to, &value);
                continue;
            }
            let argument = *arguments.get(*at).ok_or_else(|| self.unknown(node))?;
            self.stays_in_place(done, *at, arguments)?;
            let kept = self.kept.remove(&self.syntax.plain(argument).id());
            let place = if let Some(place) = kept {
                place
            } else {
                self.reads_twice(argument)?;
                self.place(argument)?
            };
            self.changeable(argument, place.name)?;
            self.holds_given(node, order, &place);
            self.declared_mutable(std::iter::once(place.name), &self.unknown(node))?;
            let ty = done.parameters[*at].clone();
            self.same(node, &place.value.ty, &ty)?;
            let root = self.variable(node, place.name)?.text;
            let value = projection(&answer.text, first + order, count);
            self.store_in(&place, &root, &value);
        }
        Ok(if first == 0 {
            super::translate::unit()
        } else {
            Value {
                text: projection(&answer.text, 0, count),
                ty: done.result.clone(),
            }
        })
    }
}
