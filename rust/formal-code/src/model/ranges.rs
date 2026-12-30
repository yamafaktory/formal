//! A range that the code keeps as a value: where it starts and where it ends.

use std::rc::Rc;

use tree_sitter::Node;

use super::{
    shapes::{
        Shape,
        Variant,
    },
    syntax::Syntax,
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::Type,
};

const RANGE: &str = "Range";
const RANGES: [&str; 4] = [RANGE, "ops::Range", "std::ops::Range", "core::ops::Range"];
const PARAMETER: &str = "T";

impl<'t> Translator<'_, 't> {
    pub(super) fn is_range(&self, name: &str) -> bool {
        self.checked()
            && RANGES.contains(&name)
            && self.look(&["record", "choice"], name).is_empty()
    }

    pub(super) fn range_of(&mut self, node: Node<'t>, item: &Type) -> Outcome<Type> {
        let kinds = ["record", "choice", "alias", "shortened", "unlike"];
        if kinds
            .iter()
            .any(|kind| !self.syntax.named(kind, RANGE).is_empty())
        {
            return Err(refusal(
                node,
                &format!("the file gives `{RANGE}` a meaning of its own"),
            ));
        }
        self.integer(
            node,
            &Value {
                text: String::new(),
                ty: item.clone(),
            },
        )?;
        let held = Type::Parameter(PARAMETER.into());
        let ty = Type::Shape(Rc::new(Shape {
            name: RANGE.to_string(),
            record: true,
            equal: true,
            ordered: false,
            variants: vec![Variant {
                name: RANGE.to_string(),
                fields: vec![
                    ("start".to_string(), held.clone()),
                    ("end".to_string(), held.clone()),
                ],
            }],
            lends: Vec::new(),
            mark: '.',
            hidden: Vec::new(),
            parameters: vec![PARAMETER.to_string()],
            arguments: vec![held],
        }));
        if !self.shapes.iter().any(|(_, held)| *held == ty) {
            self.shapes.push((RANGE.to_string(), ty.clone()));
        }
        Ok(ty.filled(&[PARAMETER.to_string()], std::slice::from_ref(item)))
    }

    pub(super) fn is_kept(&self, range: Node<'t>) -> bool {
        let mut node = range;
        while let Some(above) = node.parent() {
            match above.kind() {
                "parenthesized_expression"
                | "if_expression"
                | "else_clause"
                | "match_arm"
                | "match_block"
                | "match_expression" => node = above,
                "block" => {
                    if Syntax::children(above).last() != Some(&node) {
                        return false;
                    }
                    node = above;
                }
                "let_declaration" => {
                    let mut cursor = above.walk();
                    let mut parts = above.children(&mut cursor);
                    return !parts.any(|part| part.kind() == "mutable_specifier");
                }
                "closure_expression" | "function_item" | "return_expression"
                | "field_initializer" | "tuple_expression" => return true,
                "arguments" => return !self.takes_items(above),
                "assignment_expression" => {
                    let left = above.child_by_field_name("left");
                    return left.is_some_and(|left| left.kind() == "field_expression");
                }
                _ => return false,
            }
        }
        false
    }

    fn takes_items(&self, arguments: Node<'t>) -> bool {
        let form = arguments.parent().and_then(|call| self.syntax.form(call));
        let name = form.and_then(|form| form.part("name"));
        name.is_some_and(|name| {
            let name = self.syntax.text(name);
            matches!(
                name,
                "get" | "zip" | "chain" | "extend" | "eq" | "from_iter"
            )
        })
    }

    pub(super) fn kept_range(
        &mut self,
        node: Node<'t>,
        from: Node<'t>,
        to: Node<'t>,
    ) -> Outcome<Value> {
        let mut values = self.values(&[from, to])?.into_iter();
        let (Some(low), Some(high)) = (values.next(), values.next()) else {
            return Err(self.unknown(node));
        };
        self.same(node, &low.ty, &high.ty)?;
        let ty = self.range_of(node, &low.ty)?;
        let held = self.lean_type(&ty);
        Ok(Value {
            text: format!("({RANGE}.mk {} {} : {held})", low.text, high.text),
            ty,
        })
    }

    pub(super) fn ends(&mut self, value: &Value) -> Option<(Value, Type)> {
        match self.types.head(&value.ty) {
            Type::Shape(shape) if shape.name == RANGE && shape.parameters == [PARAMETER] => {
                let item = shape.arguments.first()?.clone();
                Some((self.held(value.clone()), item))
            }
            _ => None,
        }
    }

    /// The type of the range `value`, when `name` calls it by the name that the library gives it.
    pub(super) fn range_held(&mut self, name: Node<'t>, value: &Value) -> Option<Type> {
        let named = self.is_range(self.syntax.text(name));
        named
            .then(|| self.ends(value))?
            .map(|_| self.types.head(&value.ty))
    }

    pub(super) fn unrolled(&mut self, value: Value) -> Value {
        match self.ends(&value) {
            Some((held, item)) => Value {
                text: format!("(Lang.range {0}.start {0}.end)", held.text),
                ty: Type::List(Box::new(item)),
            },
            None => value,
        }
    }

    pub(super) fn cut_by(
        &mut self,
        node: Node<'t>,
        whole: &Value,
        range: &Value,
    ) -> Outcome<Option<Value>> {
        let Some((held, item)) = self.ends(range) else {
            return Ok(None);
        };
        self.same(node, &item, &Type::Int("usize"))?;
        let helper = match self.types.head(&whole.ty) {
            Type::Text(_) => "cutText",
            Type::List(_) => "cut",
            _ => return Err(self.unknown(node)),
        };
        Ok(Some(Value {
            text: format!(
                "(Lang.{helper} {} {1}.start {1}.end)",
                whole.text, held.text
            ),
            ty: whole.ty.clone(),
        }))
    }

    pub(super) fn of_range(
        &mut self,
        node: Node<'t>,
        value: &Value,
        name: &str,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        let Some((held, item)) = self.ends(value) else {
            return Ok(None);
        };
        let held = held.text;
        Ok(match (name, arguments) {
            ("is_empty", []) => Some(Value {
                text: format!("(decide ({held}.end ≤ {held}.start))"),
                ty: Type::Bool,
            }),
            ("contains", [at]) => {
                let at = self.value(*at)?;
                let at = self.held(at);
                self.same(node, &at.ty, &item)?;
                Some(Value {
                    text: format!(
                        "(decide ({held}.start ≤ {0}) && decide ({0} < {held}.end))",
                        at.text
                    ),
                    ty: Type::Bool,
                })
            }
            ("len", []) => {
                self.same(node, &item, &Type::Int("usize"))?;
                Some(Value {
                    text: format!("(max 0 ({held}.end - {held}.start))"),
                    ty: item,
                })
            }
            _ => None,
        })
    }
}
