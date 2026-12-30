//! A result that is good or bad, and the early return of the bad one.

use tree_sitter::Node;

use super::{
    syntax::Form,
    translate::{
        Outcome,
        Translator,
        Value,
        WRITTEN,
        unit,
    },
    types::Type,
};

impl<'t> Translator<'_, 't> {
    pub(super) fn outcome(&mut self, form: &Form<'t>, inner: Node<'t>) -> Outcome<Value> {
        let node = self.syntax.plain(inner);
        let empty = self
            .syntax
            .form(node)
            .is_some_and(|form| form.kind == "skip");
        let inner = if empty { unit() } else { self.value(node)? };
        let mut types = Vec::new();
        for ty in form.all("type").collect::<Vec<_>>() {
            types.push(self.told(Some(ty))?);
        }
        let (own, other) = match (form.kind, types.as_slice()) {
            ("good", [own, other]) | (_, [other, own]) => (own.clone(), other.clone()),
            _ => (inner.ty.clone(), self.types.open()),
        };
        let inner = self.coerced(inner, &own);
        self.same(node, &inner.ty, &own)?;
        let (other, own) = (Box::new(other), Box::new(inner.ty));
        let (side, ty) = match form.kind {
            "good" => ("ok", Type::Result(own, other)),
            _ => ("error", Type::Result(other, own)),
        };
        Ok(Value {
            text: format!("(Lang.Result.{side} {})", inner.text),
            ty,
        })
    }

    /// The type that the code names in `node`, or an open one where it leaves the type out.
    pub(super) fn told(&mut self, node: Option<Node<'t>>) -> Outcome<Type> {
        match node.filter(|node| self.syntax.text(*node) != "_") {
            Some(node) => self.ty(node),
            None => Ok(self.types.open()),
        }
    }

    pub(super) fn side(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        subject: &Value,
        found: &mut Vec<(&'t str, Value)>,
    ) -> Outcome<Option<String>> {
        if self.hidden(node, form)?.is_some() {
            return Err(self.unknown(node));
        }
        self.builtin(node, form)?;
        let inner = form.part("value").ok_or_else(|| self.unknown(node))?;
        let whole = &subject.text;
        let (item, other) = (self.types.open(), Box::new(self.types.open()));
        let own = Box::new(item.clone());
        let (ty, test, held) = match form.kind {
            "some" => (
                Type::Option(own),
                format!("(Option.isSome {whole})"),
                whole.clone(),
            ),
            "good" => (
                Type::Result(own, other),
                format!("(Lang.isGood {whole})"),
                format!("(Lang.good {whole})"),
            ),
            _ => (
                Type::Result(other, own),
                format!("(Lang.isBad {whole})"),
                format!("(Lang.bad {whole})"),
            ),
        };
        self.same(node, &subject.ty, &ty)?;
        let value = Value {
            text: format!("(Option.getD {held} default)"),
            ty: item,
        };
        if self
            .syntax
            .form(inner)
            .is_some_and(|form| form.kind == "rest")
        {
            return Ok(Some(test));
        }
        Ok(Some(match self.pattern(inner, &value, found)? {
            Some(inner) => format!("({test} && {inner})"),
            None => test,
        }))
    }

    pub(super) fn attempt(&mut self, node: Node<'t>, value: Node<'t>) -> Outcome<Value> {
        let value = self.value(value)?;
        self.attempted(node, &value)
    }

    /// An unknown value that `?` reads, as the outcome that it stands for.
    fn branched(&mut self, node: Node<'t>, value: &Value, result: &Type) -> Outcome<Value> {
        let head = self.types.head(&value.ty);
        let asked = matches!(head, Type::Open(_)) && self.answered(&value.ty).is_some();
        let outside = matches!(head, Type::Outside(_));
        if !asked && !outside {
            return Ok(value.clone());
        }
        let good = Box::new(self.types.open());
        let ty = match self.types.head(result) {
            Type::Result(_, bad) => Type::Result(good, bad),
            Type::Option(_) => Type::Option(good),
            Type::Outside(name) => Type::Result(good, Box::new(self.fault_of(&name))),
            _ => return Ok(value.clone()),
        };
        if outside {
            return self.in_branches(node, value.clone(), ty);
        }
        self.same(node, &value.ty, &ty)?;
        Ok(value.clone())
    }

    pub(super) fn attempted(&mut self, node: Node<'t>, value: &Value) -> Outcome<Value> {
        let result = self.frame.result.clone();
        let other = Box::new(self.types.open());
        let value = &self.branched(node, value, &result)?;
        if let Type::Result(good, bad) = self.types.head(&value.ty) {
            let outside = matches!(self.types.head(&result), Type::Outside(_));
            let turned = self.turns(&result, &bad);
            let wrapped = self.wraps(&result, &bad);
            if turned.is_none() && wrapped.is_none() && !outside {
                self.same(node, &result, &Type::Result(other, bad.clone()))?;
            }
            if value.text == WRITTEN {
                return Ok(unit());
            }
            let value = self.fixed(value);
            self.line(format!("if (Lang.isBad {}) then", value.text));
            self.frame.depth += 1;
            let mut held = Value {
                text: format!("(Option.getD (Lang.bad {}) default)", value.text),
                ty: *bad,
            };
            if let Some(function) = turned {
                held = self.turned_by(node, function, held)?;
            } else if let Some(ty) = wrapped {
                held = self.asked_from(node, held, ty)?;
            }
            if outside {
                let whole = self.asked_from(node, held, result)?;
                self.answer(node, &whole.text)?;
            } else {
                self.answer(node, &format!("(Lang.Result.error {})", held.text))?;
            }
            self.frame.depth -= 1;
            return Ok(Value {
                text: format!("(Option.getD (Lang.good {}) default)", value.text),
                ty: *good,
            });
        }
        let item = self.types.open();
        self.same(node, &value.ty, &Type::Option(Box::new(item.clone())))?;
        self.same(node, &result, &Type::Option(other))?;
        let value = self.fixed(value);
        self.line(format!("if (Option.isNone {}) then", value.text));
        self.frame.depth += 1;
        self.answer(node, "none")?;
        self.frame.depth -= 1;
        Ok(Value {
            text: format!("(Option.getD {} default)", value.text),
            ty: item,
        })
    }
}
