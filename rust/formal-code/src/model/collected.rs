//! `collect` into an `Option` or a `Result`, which ends at the first item that failed.

use tree_sitter::Node;

use super::{
    closures::LATE,
    syntax::Form,
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::Type,
};

impl<'t> Translator<'_, 't> {
    pub(super) fn all_of(&mut self, value: &Value, wanted: &Type) -> Option<Value> {
        let Type::List(item) = self.types.head(&value.ty) else {
            return None;
        };
        let (each, whole, helper, change) = match (self.types.head(&item), self.types.head(wanted))
        {
            (Type::Option(each), Type::Option(whole)) => (each, whole, "allHeld", "Lang.mapped"),
            (Type::Result(each, bad), Type::Result(whole, wrong)) => {
                if !self.types.unify(&bad, &wrong) {
                    return None;
                }
                (each, whole, "allGood", "Lang.mappedGood")
            }
            _ => return None,
        };
        let name = self.fresh();
        let inner = Value {
            text: name.clone(),
            ty: Type::List(each),
        };
        let own = self.lean_type(&inner.ty);
        let made = self.contained(inner, &whole)?;
        let all = format!("(Lang.{helper} {})", value.text);
        let text = if made.text == name {
            all
        } else {
            format!("({change} {all} (fun ({name} : {own}) => {}))", made.text)
        };
        Some(Value {
            text,
            ty: wanted.clone(),
        })
    }

    fn contained(&mut self, items: Value, wanted: &Type) -> Option<Value> {
        let made = if self.types.head(wanted) == Type::Unit {
            super::translate::unit()
        } else {
            self.coerced(items, wanted)
        };
        self.types.unify(&made.ty, wanted).then_some(made)
    }

    pub(super) fn aim(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Option<Type>> {
        if let Some(wanted) = form.part("wanted") {
            return self.ty(wanted).map(Some);
        }
        self.aim_at(node, false)
    }

    /// The type that the code around `node` gives it. With `wide`, also through `?` and a field.
    pub(super) fn aim_at(&mut self, node: Node<'t>, wide: bool) -> Outcome<Option<Type>> {
        let mut around = Vec::new();
        let Some(mut aim) = self.aim_around(node, &mut around, wide)? else {
            return Ok(None);
        };
        for kind in around.into_iter().rev() {
            aim = match (kind, self.types.head(&aim)) {
                ("some", Type::Option(inner))
                | ("good", Type::Result(inner, _))
                | ("bad", Type::Result(_, inner)) => *inner,
                ("attempt", _) => match self.types.head(&self.frame.result) {
                    Type::Option(_) => Type::Option(Box::new(aim)),
                    Type::Result(..) => Type::Result(Box::new(aim), Box::new(self.types.open())),
                    _ => return Ok(None),
                },
                _ => return Ok(None),
            };
        }
        Ok(Some(aim))
    }

    fn aim_around(
        &mut self,
        node: Node<'t>,
        around: &mut Vec<&'static str>,
        wide: bool,
    ) -> Outcome<Option<Type>> {
        let mut below = node;
        while let Some(above) = below.parent() {
            match self.syntax.form(above) {
                None if above.kind() == "arguments" => {}
                None => return Ok(None),
                Some(form) => match form.kind {
                    "group" => {}
                    kind @ ("some" | "good" | "bad") => around.push(kind),
                    "attempt" if wide => around.push("attempt"),
                    "entry" if wide => return Ok(self.field_type(above, form)),
                    "block" if Self::ends_with(above, below) => {}
                    "let" => return form.part("type").map(|ty| self.ty(ty)).transpose(),
                    "return" | "function" => return Ok(Some(self.frame.result.clone())),
                    _ => return Ok(None),
                },
            }
            below = above;
        }
        Ok(None)
    }

    fn field_type(&mut self, entry: Node<'t>, form: &Form<'t>) -> Option<Type> {
        let literal = self.syntax.form(entry.parent()?.parent()?)?;
        let owner = self.ty(literal.part("type")?).ok()?;
        let Type::Shape(shape) = self.types.head(&owner) else {
            return None;
        };
        let name = self.syntax.text(form.part("name")?);
        let mut fields = shape.fields().iter();
        let found = fields.find(|(held, _)| shape.record && held == name)?;
        Some(found.1.clone())
    }

    fn ends_with(block: Node<'t>, last: Node<'t>) -> bool {
        super::syntax::Syntax::children(block).last() == Some(&last)
    }

    fn may_end(&self, at: usize) -> bool {
        let lines = &self.frame.lines[at..];
        lines
            .iter()
            .any(|(_, line)| line.contains("OrStop") || line.starts_with("for "))
    }

    pub(super) fn collected(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        receiver: Node<'t>,
    ) -> Outcome<Option<Value>> {
        let aim = self.aim(node, form)?;
        let head = aim.as_ref().map(|aim| self.types.head(aim));
        let early = matches!(head, Some(Type::Option(_) | Type::Result(..)));
        if !early && !matches!(head, None | Some(Type::Open(_))) {
            return Ok(None);
        }
        let (at, fresh) = (self.frame.lines.len(), self.fresh);
        let value = self.value(receiver)?;
        let value = self.unrolled(value);
        let ends = self.may_end(at);
        if let (Some(aim), true, false) = (&aim, early, ends) {
            return Ok(self.all_of(&value, aim));
        }
        self.frame.lines.truncate(at);
        self.fresh = fresh;
        if let (Some(aim), true) = (&aim, early) {
            return self.up_to_failure(node, receiver, aim).map(Some);
        }
        let item = match self.types.head(&value.ty) {
            Type::List(item) => self.types.head(&item),
            other => other,
        };
        if ends && matches!(item, Type::Option(_) | Type::Result(..) | Type::Open(_)) {
            return Err(refusal(node, LATE));
        }
        Ok(None)
    }

    fn up_to_failure(&mut self, node: Node<'t>, receiver: Node<'t>, aim: &Type) -> Outcome<Value> {
        let mut steps = Vec::new();
        let base = self.steps_before(receiver, &mut steps);
        steps.reverse();
        if steps.is_empty() || !self.follows(node, base, &steps) {
            return Err(refusal(node, LATE));
        }
        let at = self.frame.lines.len();
        let items = self.value(base)?;
        let items = self.unrolled(items);
        let Type::List(item) = self.types.head(&items.ty) else {
            return Err(refusal(node, LATE));
        };
        if self.may_end(at)
            && self
                .syntax
                .form(base)
                .is_some_and(|form| form.kind == "call")
        {
            return Err(refusal(node, LATE));
        }
        let each = self.types.open();
        let (whole, bad, sign) = match self.types.head(aim) {
            Type::Option(whole) => (whole, Type::Unit, "Option.isNone"),
            Type::Result(whole, bad) => (whole, *bad, "Lang.isBad"),
            _ => return Err(self.unknown(node)),
        };
        let (out, failed, held) = (self.fresh(), self.fresh(), self.fresh());
        let start = self.frame.lines.len();
        self.line(String::new());
        self.line(String::new());
        let switched = self.starts(&held, &items.text);
        let mut value = Value {
            text: held,
            ty: *item,
        };
        for (step, closure) in &steps {
            value = self.staged(*closure, step, value)?;
        }
        let of_option = bad == Type::Unit && sign == "Option.isNone";
        let wanted = if of_option {
            Type::Option(Box::new(each.clone()))
        } else {
            Type::Result(Box::new(each.clone()), Box::new(bad.clone()))
        };
        self.same(node, &value.ty, &wanted)?;
        let (why, good) = if of_option {
            ("(some ())".to_string(), value.text.clone())
        } else {
            (
                format!("(Lang.bad {})", value.text),
                format!("(Lang.good {})", value.text),
            )
        };
        self.line(format!("if ({sign} {}) then", value.text));
        self.frame.depth += 1;
        self.stops_with(&format!("{failed} := {why}"));
        self.frame.depth -= 1;
        let one = self.fresh();
        self.line(format!("let some {one} := {good} | break"));
        self.line(format!("{out} := ({out} ++ [{one}])"));
        self.finishes(switched);
        let list = Type::List(Box::new(each));
        let (items, wrong) = (
            self.lean_type(&list),
            self.lean_type(&Type::Option(Box::new(bad))),
        );
        self.frame.lines[start].1 = format!("let mut {out} : {items} := []");
        self.frame.lines[start + 1].1 = format!("let mut {failed} : {wrong} := none");
        let made = Value {
            text: out,
            ty: list,
        };
        let made = self
            .contained(made, &whole)
            .ok_or_else(|| self.unknown(node))?;
        let text = if of_option {
            format!(
                "(if (Option.isSome {failed}) then none else (some {}))",
                made.text
            )
        } else {
            format!("(Lang.unlessBad {failed} {})", made.text)
        };
        Ok(Value {
            text,
            ty: aim.clone(),
        })
    }
}
