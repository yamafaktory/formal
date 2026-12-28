//! The functions that take a value out of its place, and the default value of a type.

use tree_sitter::Node;

use super::{
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
        unit,
    },
    types::Type,
};

const MEMORY: [&str; 3] = ["mem", "std::mem", "core::mem"];

impl<'t> Translator<'_, 't> {
    pub(super) fn of_memory(
        &mut self,
        node: Node<'t>,
        ty: Node<'t>,
        name: &str,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        let from = self.syntax.text(ty);
        if !self.checked() || !MEMORY.contains(&from) || self.declares(from) {
            return Ok(None);
        }
        let mut arguments = arguments.to_vec();
        let lent = self.inner_arguments(node, &mut arguments)?;
        let known = match name {
            "take" => arguments.len() == 1,
            "replace" | "swap" => arguments.len() == 2,
            _ => false,
        };
        if !known || lent.len() != arguments.len() - usize::from(name == "replace") {
            return Err(self.unknown(node));
        }
        let first = arguments[0];
        let new = if let Some(second) = arguments.get(1) {
            let value = self.value(*second)?;
            self.fixed(&value)
        } else {
            let held = self.value(first)?;
            self.blank(node, &held.ty)?
        };
        let old = self.value(first)?;
        let old = self.fixed(&old);
        self.put(node, first, &new)?;
        if name == "swap" {
            self.put(node, arguments[1], &old)?;
            return Ok(Some(unit()));
        }
        Ok(Some(old))
    }

    fn put(&mut self, node: Node<'t>, at: Node<'t>, value: &Value) -> Outcome<()> {
        let place = self.place(at)?;
        self.changeable(node, place.name)?;
        self.same(node, &value.ty, &place.value.ty)?;
        let root = self.variable(node, place.name)?.text;
        self.line(format!("{root} := {}", place.with(&root, &value.text)));
        Ok(())
    }

    pub(super) fn blank(&mut self, node: Node<'t>, ty: &Type) -> Outcome<Value> {
        let text = self
            .blank_text(ty)
            .ok_or_else(|| refusal(node, "formal does not know the default value of this type"))?;
        Ok(Value {
            text: format!("({text} : {})", self.lean_type(ty)),
            ty: ty.clone(),
        })
    }

    pub(super) fn or_blank(
        &mut self,
        node: Node<'t>,
        held: Value,
        arguments: &[Node<'t>],
    ) -> Outcome<Value> {
        let held = self.library(node, "option.map", &[held, unit()], arguments)?;
        let held = held.ok_or_else(|| self.unknown(node))?;
        let item = self.types.open();
        self.same(node, &held.ty, &Type::Option(Box::new(item.clone())))?;
        let blank = self.blank(node, &item)?;
        Ok(Value {
            text: format!("(Option.getD {} {})", held.text, blank.text),
            ty: item,
        })
    }

    fn blank_text(&self, ty: &Type) -> Option<String> {
        Some(match self.types.head(ty) {
            Type::Int(_) => "0".to_string(),
            Type::Bool => "false".to_string(),
            Type::List(_) if self.types.size(ty).is_none() => "[]".to_string(),
            Type::Text(_) | Type::Set(..) | Type::Map(..) => "[]".to_string(),
            Type::Option(_) => "none".to_string(),
            Type::Tuple(parts) => {
                let parts: Option<Vec<String>> =
                    parts.iter().map(|part| self.blank_text(part)).collect();
                format!("({})", parts?.join(", "))
            }
            Type::Shape(shape) if shape.record && shape.hidden.is_empty() => {
                let [own] = self.syntax.named("record", &shape.name)[..] else {
                    return None;
                };
                let derived = self.syntax.beside(own).any(|held| {
                    let mut words = self
                        .syntax
                        .text(held)
                        .split(|letter: char| !letter.is_alphanumeric());
                    words.any(|word| word == "derive") && words.any(|word| word == "Default")
                });
                if !derived || !self.owned(Some(&shape.name), "default").is_empty() {
                    return None;
                }
                let fields: Option<Vec<String>> = shape
                    .fields()
                    .iter()
                    .map(|(_, ty)| self.blank_text(ty))
                    .collect();
                format!("⟨{}⟩", fields?.join(", "))
            }
            _ => return None,
        })
    }

    pub(super) fn default_value(
        &mut self,
        node: Node<'t>,
        ty: Node<'t>,
        name: &str,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        let from = self.syntax.text(ty);
        if !self.checked() || name != "default" || !arguments.is_empty() || from == "Default" {
            return Ok(None);
        }
        let owner = self.known(ty, from).ok();
        let Some(owner) = owner else {
            return Ok(None);
        };
        let own = self.types.name(&owner);
        if !self.owned(own.as_deref(), name).is_empty() {
            return Ok(None);
        }
        self.blank(node, &owner).map(Some)
    }
}
