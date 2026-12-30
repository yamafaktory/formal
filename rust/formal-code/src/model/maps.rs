//! Sets and maps, each held as a list in order without a repeated key.

use std::collections::BTreeSet;

use tree_sitter::Node;

use super::{
    lean::PAIR,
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
    /// Whether the model can hold keys of the type `ty`. The code sees their order when `same` holds.
    pub(super) fn key(&self, node: Node<'t>, ty: &Type, same: bool) -> Outcome<()> {
        let settled = self.types.settled(ty, self.integer);
        let outside = self.answered(ty).is_some();
        if !outside && settled.is_none_or(|ty| ty.ordered() || self.derives_order(&ty, same)) {
            Ok(())
        } else {
            Err(refusal(
                node,
                "formal does not know the order of the keys of this type",
            ))
        }
    }

    fn derives_order(&self, ty: &Type, same: bool) -> bool {
        let own = if same {
            [("Ord", "cmp"), ("PartialOrd", "partial_cmp")]
        } else {
            [("PartialEq", "eq"), ("Hash", "hash")]
        };
        let mut found = BTreeSet::new();
        let derives = self.checked()
            && ty.derives_order(same, &mut found)
            && (found.iter().all(|name| name == PAIR)
                || !own.iter().any(|(held, name)| self.redefines(held, name)));
        if derives {
            self.reach.keyed.borrow_mut().extend(found);
        }
        derives
    }

    pub(super) fn keyed_type(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Type> {
        let item = form.part("item").ok_or_else(|| self.unknown(node))?;
        let item = Box::new(self.ty(item)?);
        let order = form.setting("order").is_some();
        self.key(node, &item, order)?;
        Ok(match form.part("value") {
            Some(held) => Type::Map(item, Box::new(self.ty(held)?), order),
            None => Type::Set(item, order),
        })
    }

    pub(super) fn adapted(
        &mut self,
        node: Node<'t>,
        receiver: Node<'t>,
        name: &str,
        kind: &'static str,
        value: Value,
    ) -> Outcome<(&'static str, Value)> {
        let language = &self.syntax.language;
        let own = format!("{kind}.{name}");
        let own = language.library.contains_key(&own) || language.changing.contains_key(&own);
        let summed = matches!(name, "sum" | "product");
        if !summed && !language.library.contains_key(&format!("list.{name}")) {
            return Ok((kind, value));
        }
        if let ("option", false, Type::Option(item)) = (kind, own, self.types.head(&value.ty)) {
            return Ok((
                "list",
                Value {
                    text: format!("(Option.toList {})", value.text),
                    ty: Type::List(item),
                },
            ));
        }
        if matches!(kind, "set" | "map") {
            let mut inner = self.syntax.text(receiver);
            while let Some(rest) = inner
                .strip_suffix(".copied()")
                .or(inner.strip_suffix(".cloned()"))
            {
                inner = rest.trim_end();
            }
            if inner.ends_with("iter()")
                && let Some(value) = self.in_turn(node, &value)?
            {
                return Ok(("list", value));
            }
        }
        Ok((kind, value))
    }

    pub(super) fn in_turn(&mut self, node: Node<'t>, value: &Value) -> Outcome<Option<Value>> {
        let (item, order) = match self.types.head(&value.ty) {
            Type::Set(item, order) => (*item, order),
            Type::Map(key, held, order) => (Type::Tuple(vec![*key, *held]), order),
            _ => return Ok(None),
        };
        if !order {
            return Err(refusal(
                node,
                "the code reads a map or a set in an order that changes from run to run",
            ));
        }
        Ok(Some(Value {
            text: value.text.clone(),
            ty: Type::List(Box::new(item)),
        }))
    }

    pub(super) fn gathered(
        &mut self,
        node: Node<'t>,
        value: Value,
        wanted: &Type,
    ) -> Outcome<Value> {
        let made = match (self.types.head(&value.ty), self.types.head(wanted)) {
            (Type::List(held), Type::Set(item, order)) => {
                self.same(node, &held, &item)?;
                self.key(node, &item, order)?;
                "setOf"
            }
            (Type::List(held), Type::Map(key, item, order)) => {
                self.same(node, &held, &Type::Tuple(vec![(*key).clone(), *item]))?;
                self.key(node, &key, order)?;
                "mapOf"
            }
            _ => return Ok(value),
        };
        Ok(Value {
            text: format!("(Lang.{made} {})", value.text),
            ty: wanted.clone(),
        })
    }
}
