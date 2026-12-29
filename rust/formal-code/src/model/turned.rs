//! A value turned into another type through the `From` that the code writes for the two types.

use tree_sitter::Node;

use super::{
    syntax::{
        Form,
        Syntax,
    },
    translate::{
        Outcome,
        Translator,
        Value,
    },
    types::{
        Type,
        width_of,
    },
};

pub(super) const UNFIT: &str = "TryFromIntError";

impl<'t> Translator<'_, 't> {
    fn is_from(&self, function: Node<'t>) -> bool {
        let around = self.around(function);
        let form = around.and_then(|held| self.syntax.form(held));
        form.filter(|form| form.part("generic").is_none())
            .and_then(|form| form.part("trait"))
            .is_some_and(|held| {
                let held = self.syntax.text(held);
                let held = held.split('<').next().unwrap_or(held).trim();
                held.rsplit("::").next() == Some("From")
            })
    }

    fn trait_text(&self, function: Node<'t>) -> Option<(&'t str, &'t str)> {
        let around = self.around(function);
        let form = around.and_then(|held| self.syntax.form(held))?;
        let held = self.syntax.text(form.part("trait")?);
        let (name, given) = held.split_once('<').unwrap_or((held, ""));
        let name = name.trim();
        Some((name.rsplit("::").next().unwrap_or(name), given))
    }

    /// What tells `function` from the other ones that the same trait gives the same type.
    pub(super) fn apart(&self, function: Node<'t>, name: &str) -> Option<String> {
        let (held, given) = self.trait_text(function)?;
        let owner = |function| self.owner(function).map(|owner| self.syntax.text(owner));
        let functions = self.syntax.named("function", name);
        let mut alike = functions.iter().filter(|other| {
            let other = **other;
            let same = self
                .trait_text(other)
                .is_some_and(|(other, _)| other == held);
            same && owner(other) == owner(function)
        });
        alike.nth(1)?;
        let given = given.trim_end_matches('>');
        let plain = |letter: char| {
            if letter.is_ascii_alphanumeric() {
                letter
            } else {
                '_'
            }
        };
        Some(given.chars().map(plain).collect()).filter(|given: &String| !given.is_empty())
    }

    pub(super) fn turning(&mut self, from: &Type, to: &Type) -> Option<Node<'t>> {
        let (from, to) = (
            self.types.kept(from, self.integer)?,
            self.types.kept(to, self.integer)?,
        );
        for function in self.syntax.named("function", "from") {
            if !self.is_from(function) {
                continue;
            }
            let Some(owner) = self.owner(function) else {
                continue;
            };
            let home = std::mem::replace(&mut self.from, self.syntax.module_of(function));
            let own = self.ty(owner);
            let held = own.as_ref().ok().cloned();
            let around = std::mem::replace(&mut self.frame.owner, held);
            let signature = self.signature(function);
            self.frame.owner = around;
            self.from = home;
            let (Ok(own), Ok(signature)) = (own, signature) else {
                continue;
            };
            if own == to
                && let [(_, Some(taken))] = signature.parameters.as_slice()
                && *taken == from
            {
                return Some(function);
            }
        }
        None
    }

    pub(super) fn turned_by(
        &mut self,
        node: Node<'t>,
        function: Node<'t>,
        value: Value,
    ) -> Outcome<Value> {
        let done = self.translated(node, "from", function, None)?;
        self.run(node, &done, &[], vec![value], &[], 0)
    }

    pub(super) fn turns(&mut self, result: &Type, bad: &Type) -> Option<Node<'t>> {
        let Type::Result(_, wanted) = self.types.head(result) else {
            return None;
        };
        let from = self.types.kept(bad, self.integer);
        let to = self.types.kept(&wanted, self.integer);
        if !self.checked() || from.is_none() || to.is_none() || from == to {
            return None;
        }
        self.turning(bad, &wanted)
    }

    pub(super) fn turned_to_aim(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        receiver: Node<'t>,
        name: &str,
    ) -> Outcome<Option<Value>> {
        let given = form
            .part("arguments")
            .map_or(0, |held| Syntax::children(held).len());
        let own = self.syntax.named("function", "into");
        if name != "into" || given > 0 || !self.checked() || !own.is_empty() {
            return Ok(None);
        }
        let Some(aim) = self.aim(node, form)? else {
            return Ok(None);
        };
        let value = self.value(receiver)?;
        self.turned(node, value, &aim).map(Some)
    }

    fn turned(&mut self, node: Node<'t>, value: Value, to: &Type) -> Outcome<Value> {
        let from = self.types.kept(&value.ty, self.integer);
        let wanted = self.types.kept(to, self.integer);
        let (Some(from), Some(wanted)) = (from, wanted) else {
            return Err(self.unknown(node));
        };
        if from == wanted {
            if matches!(self.types.head(&from), Type::List(_) | Type::Array(..)) {
                self.copied(node, &from)?;
            }
            return Ok(value);
        }
        if let Some(function) = self.turning(&from, &wanted) {
            return self.turned_by(node, function, value);
        }
        match (self.types.head(&from), self.types.head(&wanted)) {
            (Type::Int(_) | Type::Bool, Type::Int(_))
            | (Type::Char, Type::Int("u32" | "u64" | "u128")) => self.cast_to(node, value, wanted),
            (_, Type::Option(inner)) if self.types.kept(&inner, self.integer) == Some(from) => {
                Ok(Value {
                    text: format!("(some {})", value.text),
                    ty: wanted,
                })
            }
            _ => Err(self.unknown(node)),
        }
    }

    fn tried_from(
        &mut self,
        node: Node<'t>,
        ty: Node<'t>,
        argument: Node<'t>,
    ) -> Outcome<Option<Value>> {
        let functions = self.syntax.named("function", "try_from");
        let width = width_of(self.syntax.text(ty)).filter(|_| functions.is_empty());
        let Some(width) = width else {
            return Ok(None);
        };
        let value = self.value(argument)?;
        self.integer(node, &value)?;
        Ok(Some(Value {
            text: format!(
                "(Lang.fitting {} {} {})",
                width.low(),
                width.high(),
                value.text
            ),
            ty: Type::Result(
                Box::new(Type::Int(width.name)),
                Box::new(Type::Opaque(UNFIT)),
            ),
        }))
    }

    pub(super) fn made_from(
        &mut self,
        node: Node<'t>,
        ty: Node<'t>,
        name: &str,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        let ([argument], true) = (arguments, self.checked()) else {
            return Ok(None);
        };
        if name == "try_from" {
            return self.tried_from(node, ty, *argument);
        }
        if name != "from" {
            return self.of_bytes(node, ty, name, *argument);
        }
        let functions = self.syntax.named("function", "from");
        if !functions.iter().any(|function| self.is_from(*function)) {
            return Ok(None);
        }
        let Ok(to) = self.ty(ty) else {
            return Ok(None);
        };
        let (lines, fresh) = (self.frame.lines.len(), self.fresh);
        let value = self.value(*argument)?;
        if let Some(function) = self.turning(&value.ty, &to) {
            return self.turned_by(node, function, value).map(Some);
        }
        self.frame.lines.truncate(lines);
        self.fresh = fresh;
        Ok(None)
    }
}
