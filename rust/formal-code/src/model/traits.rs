//! A function of a trait: the one written for a type, or the one that the trait gives by default.

use tree_sitter::Node;

use super::{
    generic::Instance,
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::Type,
};

impl<'t> Translator<'_, 't> {
    pub(super) fn default_of(&self, function: Node<'t>) -> Option<&'t str> {
        let mut above = function.parent();
        while let Some(node) = above {
            match self.syntax.form(node) {
                Some(form) if form.setting("is") == Some("trait") => {
                    return form.part("name").map(|name| self.syntax.text(name));
                }
                Some(form) if matches!(form.kind, "function" | "owner") => return None,
                _ => {}
            }
            above = node.parent();
        }
        None
    }

    fn is_blanket(&self, function: Node<'t>) -> bool {
        let around = self
            .around(function)
            .and_then(|held| self.syntax.form(held));
        around.is_some_and(|form| form.setting("is") == Some("blanket"))
    }

    fn owners(&self, node: Node<'t>, found: &mut Vec<(&'t str, Node<'t>)>) {
        if let Some(form) = self.syntax.form(node)
            && form.kind == "owner"
            && form.setting("is") != Some("blanket")
            && let (Some(held), Some(name)) = (form.part("trait"), form.part("name"))
        {
            let held = self.syntax.text(held);
            found.push((held.rsplit("::").next().unwrap_or(held), name));
        }
        for child in super::syntax::Syntax::children(node) {
            self.owners(child, found);
        }
    }

    fn types_of(&mut self, wanted: &str) -> Vec<(Node<'t>, Type)> {
        let mut found = Vec::new();
        self.owners(self.syntax.root, &mut found);
        let mut types = Vec::new();
        for (held, name) in found {
            if held != wanted {
                continue;
            }
            let from = std::mem::replace(&mut self.from, self.syntax.module_of(name));
            let ty = self.ty(name);
            self.from = from;
            types.extend(ty.ok().map(|ty| (name, ty)));
        }
        types
    }

    pub(super) fn chosen_self(&mut self, node: Node<'t>) -> Outcome<Option<Type>> {
        let Some(name) = self.default_of(node) else {
            return Ok(None);
        };
        self.first_of(node, "Self", name).map(Some)
    }

    pub(super) fn first_of(&mut self, node: Node<'t>, name: &str, held: &str) -> Outcome<Type> {
        let types = self.types_of(held);
        let Some((at, ty)) = types.first() else {
            if let Some(ty) = self.stands_outside(held) {
                return Ok(ty);
            }
            return Err(refusal(
                node,
                &format!("formal finds no type in this code that `{held}` is written for"),
            ));
        };
        let text = self.syntax.text(*at);
        self.chosen.push(format!("{name} = {text}"));
        Ok(ty.clone())
    }

    pub(super) fn of_trait(
        &mut self,
        node: Node<'t>,
        ty: &Type,
        name: &str,
    ) -> Outcome<Option<(Node<'t>, bool)>> {
        let head = self.types.head(ty);
        if !self.syntax.has_modules() || matches!(head, Type::Open(_) | Type::Never) {
            return Ok(None);
        }
        let plain = self.types.name(ty).is_none();
        let mut own = Vec::new();
        let mut given = Vec::new();
        for function in self.syntax.named("function", name) {
            if let Some(held) = self.default_of(function) {
                let types = self.types_of(held);
                if types.iter().any(|(_, held)| self.types.head(held) == head) {
                    given.push((function, true));
                }
            } else if self.is_blanket(function) {
                return Err(refusal(
                    node,
                    &format!("`{name}` is written for every type that a bound allows"),
                ));
            } else if plain && let Some(owner) = self.owner(function) {
                let from = std::mem::replace(&mut self.from, self.syntax.module_of(function));
                let owner = self.ty(owner);
                self.from = from;
                if owner.is_ok_and(|owner| self.types.head(&owner) == head) {
                    own.push((function, false));
                }
            }
        }
        let found = if own.is_empty() { given } else { own };
        match found.as_slice() {
            [] => Ok(None),
            _ if plain && self.syntax.language.has_in_library(name) => Err(refusal(
                node,
                &format!("the library of the language may have a `{name}` of its own"),
            )),
            [only] => Ok(Some(*only)),
            _ => Err(refusal(
                node,
                &format!("formal needs one plain function `{name}` in this file"),
            )),
        }
    }

    pub(super) fn own_method(&mut self, node: Node<'t>) -> Outcome<Option<Value>> {
        let syntax = self.syntax;
        let Some(form) = syntax.own_call(node).filter(|_| self.checked()) else {
            return Ok(None);
        };
        let (Some(receiver), Some(name)) = (form.part("receiver"), form.part("name")) else {
            return Ok(None);
        };
        let name = syntax.text(name);
        let functions = syntax.named("function", name);
        if !functions
            .iter()
            .any(|function| self.owner(*function).is_some())
        {
            return Ok(None);
        }
        let (lines, fresh) = (self.frame.lines.len(), self.fresh);
        let ty = self.value(receiver)?.ty;
        self.frame.lines.truncate(lines);
        self.fresh = fresh;
        let owner = self.types.name(&ty);
        let own = self.owned(owner.as_deref(), name);
        let ([function], Some(_)) = (own.as_slice(), owner) else {
            return Ok(None);
        };
        let followed = syntax.form(node).is_some_and(|form| form.kind == "update");
        if !followed && self.lent_names(*function).contains(&"self") {
            return Err(self.unknown(node));
        }
        self.call(node, form).map(Some)
    }

    pub(super) fn with_self(&mut self, function: Node<'t>, ty: &Type) -> Outcome<Instance<'t>> {
        let ty = self
            .types
            .kept(ty, self.integer)
            .ok_or_else(|| self.unknown(function))?;
        Ok(self.numbered(function, vec![("Self", ty)]))
    }

    pub(super) fn call_of_trait(
        &mut self,
        node: Node<'t>,
        name: &'t str,
        receiver: Node<'t>,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        let functions = self.syntax.named("function", name);
        let written = functions.into_iter().any(|function| {
            let owner = self.owner(function).map(|owner| self.syntax.text(owner));
            self.default_of(function).is_some()
                || owner.is_some_and(|owner| self.declaration(owner).is_empty())
        });
        if !written || !self.syntax.has_modules() {
            return Ok(None);
        }
        let (lines, fresh) = (self.frame.lines.len(), self.fresh);
        let own = self.value(receiver)?;
        let named = self.types.name(&own.ty).is_some();
        let found = if named && self.holds(&own.ty, name) {
            None
        } else {
            self.of_trait(node, &own.ty, name)?
        };
        let Some((function, default)) = found else {
            self.frame.lines.truncate(lines);
            self.fresh = fresh;
            return Ok(None);
        };
        let mut all = vec![receiver];
        all.extend(arguments);
        self.frame.lines.truncate(lines);
        self.fresh = fresh;
        let lent = self.inner_arguments(node, &mut all)?;
        let values = self.values(&all)?;
        let instance = if default {
            Some(self.with_self(function, &own.ty)?)
        } else {
            None
        };
        let done = match instance {
            Some(instance) => self.translated(node, name, function, Some(instance))?,
            None => self.copied_for(node, name, function, &values, Vec::new())?,
        };
        self.run(node, &done, &all, values, &lent, 0).map(Some)
    }
}
