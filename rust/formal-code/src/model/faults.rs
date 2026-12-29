//! The errors that a function returns as a value.

use std::rc::Rc;

use tree_sitter::Node;

use super::{
    shapes::{
        Shape,
        Variant,
    },
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::{
        Type,
        Units,
    },
};

pub(super) const FAULT: &str = "Fault";

impl<'t> Translator<'_, 't> {
    pub(super) fn fault(&mut self) -> Type {
        let ty = Type::Shape(Rc::new(Shape {
            name: FAULT.to_string(),
            record: false,
            equal: true,
            ordered: false,
            variants: vec![Variant {
                name: "raised".to_string(),
                fields: Vec::new(),
            }],
            lends: Vec::new(),
            mark: '.',
            hidden: Vec::new(),
            parameters: Vec::new(),
            arguments: Vec::new(),
        }));
        if !self.shapes.iter().any(|(_, held)| *held == ty) {
            self.shapes.push((String::new(), ty.clone()));
        }
        Type::Option(Box::new(ty))
    }

    pub(super) fn raised(&mut self) -> Value {
        Value {
            text: format!("(some {FAULT}.raised)"),
            ty: self.fault(),
        }
    }

    pub(super) fn coerced(&mut self, value: Value, wanted: &Type) -> Value {
        if value.text == "none"
            && self.pointers()
            && matches!(self.types.head(wanted), Type::List(_))
        {
            return Value {
                text: "[]".to_string(),
                ty: wanted.clone(),
            };
        }
        if self.checked()
            && let Some(value) = self.all_of(&value, wanted)
        {
            return value;
        }
        if let (Type::List(_), Type::Set(..) | Type::Map(..)) =
            (self.types.head(&value.ty), self.types.head(wanted))
        {
            let held = self.gathered(self.syntax.root, value.clone(), wanted);
            return held.unwrap_or(value);
        }
        if self.checked() && self.types.head(wanted) == Type::Text(Units::Characters) {
            let item = match self.types.head(&value.ty) {
                Type::List(item) => self.types.head(&item),
                _ => Type::Unit,
            };
            let text = match item {
                Type::Char => value.text.clone(),
                Type::Text(_) => format!("(Lang.flat {})", value.text),
                _ => return value,
            };
            return Value {
                text,
                ty: wanted.clone(),
            };
        }
        let named = |ty: &Type| match ty {
            Type::Shape(shape) => Some(shape.name == FAULT),
            _ => None,
        };
        let wants = match self.types.head(wanted) {
            Type::Option(inner) => named(&self.types.head(&inner)),
            _ => None,
        };
        let held = match self.types.head(&value.ty) {
            Type::Option(inner) => named(&self.types.head(&inner)),
            other => named(&other),
        };
        if wants == Some(true) && held == Some(false) {
            self.raised()
        } else {
            value
        }
    }

    pub(super) fn expected(&mut self, node: Node<'t>, wanted: &Type) -> Outcome<Value> {
        self.heads_for(node, wanted);
        let node = self.syntax.plain(node);
        let items: Vec<Node<'t>> = match self.syntax.form(node) {
            Some(form) if form.kind == "tuple" => form.all("item").collect(),
            _ => Vec::new(),
        };
        match self.types.head(wanted) {
            Type::Tuple(types) if types.len() == items.len() => {
                let values = self.values(&items)?;
                let values = values.into_iter().zip(&types);
                let values: Vec<Value> =
                    values.map(|(value, ty)| self.coerced(value, ty)).collect();
                let texts: Vec<&str> = values.iter().map(|value| value.text.as_str()).collect();
                Ok(Value {
                    text: format!("({})", texts.join(", ")),
                    ty: Type::Tuple(values.iter().map(|value| value.ty.clone()).collect()),
                })
            }
            _ => {
                let value = self.value(node)?;
                Ok(self.coerced(value, wanted))
            }
        }
    }

    pub(super) fn sentinel(&mut self, node: Node<'t>, name: &str) -> Outcome<Option<Value>> {
        let found = self.syntax.named("sentinel", name);
        if found.is_empty() {
            return Ok(None);
        }
        let mut changed = found.len() > 1;
        self.syntax.within(self.syntax.root, &mut |form| {
            changed |= form.kind == "assign" && self.assigned(form).contains(&name);
        });
        if changed {
            return Err(refusal(
                node,
                &format!("the file changes the error `{name}`"),
            ));
        }
        Ok(Some(self.raised()))
    }
}
