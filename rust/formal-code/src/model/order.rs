//! The order of two values as a value, and the sum of a list.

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
    },
    types::Type,
};

pub(super) const ORDER: &str = "Ordering";

impl<'t> Translator<'_, 't> {
    pub(super) fn order(&mut self, node: Node<'t>) -> Outcome<Type> {
        let kinds = ["record", "choice", "alias", "shortened", "unlike"];
        let own = kinds
            .iter()
            .any(|kind| !self.syntax.named(kind, ORDER).is_empty());
        if own || self.syntax.imports_from("atomic") {
            return Err(self.unknown(node));
        }
        let variant = |name: &str| Variant {
            name: name.to_string(),
            fields: Vec::new(),
        };
        let ty = Type::Shape(Rc::new(Shape {
            name: ORDER.to_string(),
            record: false,
            equal: true,
            ordered: false,
            variants: ["Less", "Equal", "Greater"].map(variant).into(),
            lends: Vec::new(),
            mark: '.',
            hidden: Vec::new(),
            parameters: Vec::new(),
            arguments: Vec::new(),
        }));
        if !self.shapes.iter().any(|(_, held)| *held == ty) {
            self.shapes.push((ORDER.to_string(), ty.clone()));
        }
        Ok(ty)
    }

    /// Whether nothing here tells what a value of `ty` holds.
    fn is_unknown(&self, ty: &Type) -> bool {
        match self.types.head(ty) {
            Type::Outside(_) => true,
            Type::Open(_) => !self.types.is_number(ty),
            _ => false,
        }
    }

    pub(super) fn reckoned(
        &mut self,
        node: Node<'t>,
        value: &Value,
        name: &str,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        let head = self.types.head(&value.ty);
        match (name, arguments, head) {
            ("sum" | "product", [], Type::List(item)) => {
                let (sign, start) = if name == "sum" { ("+", 0) } else { ("*", 1) };
                let number = self.types.number();
                self.same(node, &item, &number)?;
                let width = self.width(&item);
                let text = format!(
                    "(Lang.foldOrStop {} {start} (fun a b => ({width} (a {sign} b))))",
                    value.text
                );
                Ok(Some(self.bind(&text, *item)))
            }
            ("unwrap_or_default", [], Type::Option(item) | Type::Result(item, _))
                if self.reach.open && self.is_unknown(&item) =>
            {
                let made = Value {
                    text: value.text.clone(),
                    ty: (*item).clone(),
                };
                let owner = match self.types.head(&item) {
                    Type::Outside(_) => self.outer_owner(node, &made)?,
                    _ => None,
                };
                let whole = format!("{} or default", owner.as_deref().unwrap_or("value"));
                self.asked(node, whole, std::slice::from_ref(value), Some(*item), true)
                    .map(Some)
            }
            ("unwrap_or_default", [], Type::Option(item))
                if self.checked()
                    && (self.types.name(&item).is_some()
                        || matches!(self.types.head(&item), Type::Tuple(_))) =>
            {
                let blank = self.blank(node, &item)?;
                let text = format!("(Option.getD {} {})", value.text, blank.text);
                Ok(Some(Value { text, ty: *item }))
            }
            ("unwrap_or_default", [], Type::Result(item, _)) if self.checked() => {
                let blank = self.blank(node, &item)?;
                let text = format!("(Lang.goodOr {} {})", value.text, blank.text);
                Ok(Some(Value { text, ty: *item }))
            }
            ("map_or_default", [_], Type::Option(_)) if self.checked() => {
                self.or_blank(node, value.clone(), arguments).map(Some)
            }
            ("cmp" | "partial_cmp", [other], _) if self.checked() => {
                let ty = self.order(node)?;
                let first = self.held(value.clone());
                let at = self.frame.lines.len();
                let other = self.value(*other)?;
                let first = self.keep(first, at);
                let other = self.held(other);
                self.same(node, &first.ty, &other.ty)?;
                let less = self.operate(node, "less", "none", &first, &other)?.text;
                let more = self.operate(node, "greater", "none", &first, &other)?.text;
                let text = format!(
                    "(if {less} then {ORDER}.Less else if {more} then {ORDER}.Greater else {ORDER}.Equal)"
                );
                Ok(Some(if name == "cmp" {
                    Value { text, ty }
                } else {
                    Value {
                        text: format!("(some {text})"),
                        ty: Type::Option(Box::new(ty)),
                    }
                }))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn of_order(
        &mut self,
        node: Node<'t>,
        value: &Value,
        name: &str,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        if !matches!(self.types.head(&value.ty), Type::Shape(shape) if shape.name == ORDER) {
            let owner = self.types.name(&value.ty);
            if name != "cmp" || !self.owned(owner.as_deref(), name).is_empty() {
                return Ok(None);
            }
            return self.reckoned(node, value, name, arguments);
        }
        let held = self.held(value.clone());
        let is = |variant: &str| format!("({ORDER}.is{variant} {})", held.text);
        let truth = |text: String| Value {
            text,
            ty: Type::Bool,
        };
        let text = match (name, arguments) {
            ("is_lt", []) => return Ok(Some(truth(is("Less")))),
            ("is_eq", []) => return Ok(Some(truth(is("Equal")))),
            ("is_gt", []) => return Ok(Some(truth(is("Greater")))),
            ("is_le", []) => return Ok(Some(truth(format!("(!{})", is("Greater"))))),
            ("is_ne", []) => return Ok(Some(truth(format!("(!{})", is("Equal"))))),
            ("is_ge", []) => return Ok(Some(truth(format!("(!{})", is("Less"))))),
            ("reverse", []) => format!(
                "(if {} then {ORDER}.Greater else if {} then {ORDER}.Less else {})",
                is("Less"),
                is("Greater"),
                held.text
            ),
            ("then", [other]) => {
                let other = self.value(*other)?;
                self.same(node, &held.ty, &other.ty)?;
                format!(
                    "(if {} then {} else {})",
                    is("Equal"),
                    other.text,
                    held.text
                )
            }
            _ => return Err(self.unknown(node)),
        };
        Ok(Some(Value {
            text,
            ty: held.ty.clone(),
        }))
    }
}
