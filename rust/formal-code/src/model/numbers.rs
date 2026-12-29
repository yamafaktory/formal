//! Numbers: a conversion, a division, and an operator that can leave the range of its type.

use tree_sitter::Node;

use super::{
    lean::escaped,
    syntax::Form,
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::{
        Type,
        Units,
        projection,
        width_of,
    },
};

impl<'t> Translator<'_, 't> {
    pub(super) fn cast_to(&mut self, node: Node<'t>, value: Value, ty: Type) -> Outcome<Value> {
        let head = self.types.head(&value.ty);
        if matches!(ty, Type::Text(_) | Type::List(_) | Type::Char) {
            return self.converted(node, &value, &ty);
        }
        let value = if head == Type::Char {
            Value {
                text: format!("(Lang.code {})", value.text),
                ty: self.types.number(),
            }
        } else {
            value
        };
        let text = if head == Type::Bool {
            format!("(if {} then 1 else 0)", value.text)
        } else {
            self.integer(node, &value)?;
            format!("({}.wrap {})", self.width(&ty), value.text)
        };
        Ok(Value { text, ty })
    }

    fn converted(&mut self, node: Node<'t>, value: &Value, ty: &Type) -> Outcome<Value> {
        let bytes = Type::List(Box::new(Type::Int("u8")));
        let runes = Type::List(Box::new(Type::Int("i32")));
        let head = self.types.head(&value.ty);
        let text = match (ty, &head) {
            (Type::Char, Type::Int("u8")) => format!("(Char.ofNat (Int.toNat {}))", value.text),
            (Type::Text(_), Type::Text(_)) => value.text.clone(),
            (Type::Text(Units::Bytes), _) if self.types.unify(&value.ty, &bytes) => {
                value.text.clone()
            }
            (_, Type::Text(Units::Bytes)) if *ty == bytes => value.text.clone(),
            (_, Type::Text(Units::Bytes)) if *ty == runes => {
                format!("((Lang.runes {}).map (·.2))", value.text)
            }
            (Type::List(_), Type::Option(_)) if value.text == "none" && self.pointers() => {
                "[]".to_string()
            }
            _ => return Err(self.unknown(node)),
        };
        if matches!(ty, Type::List(_)) != matches!(head, Type::List(_)) {
            self.new.push(node.id());
        }
        Ok(Value {
            text,
            ty: ty.clone(),
        })
    }

    pub(super) fn cast_type(&mut self, node: Node<'t>) -> Outcome<Type> {
        let form = self.syntax.form(node);
        if form.is_some_and(|form| matches!(form.kind, "type" | "list_type")) {
            return self.ty(node);
        }
        let name = self.syntax.text(node);
        if self.declares(name) {
            return Err(self.unknown(node));
        }
        let meaning = self.language.setting(name);
        match meaning {
            Some("text") => return Ok(Type::Text(self.units())),
            Some("char") => return Ok(Type::Char),
            _ => {}
        }
        meaning
            .or(Some(name))
            .and_then(width_of)
            .map(|width| Type::Int(width.name))
            .ok_or_else(|| self.unknown(node))
    }

    pub(super) fn number(&mut self, node: Node<'t>) -> Outcome<Value> {
        let text = self
            .syntax
            .text(node)
            .replace(['_', '\''], "")
            .to_ascii_lowercase();
        let (radix, digits) = [("0x", 16), ("0o", 8), ("0b", 2)]
            .iter()
            .find_map(|(prefix, radix)| Some((*radix, text.strip_prefix(prefix)?)))
            .unwrap_or((10, text.as_str()));
        let end = digits
            .find(|digit: char| !digit.is_digit(radix))
            .unwrap_or(digits.len());
        let (digits, suffix) = digits.split_at(end);
        let value = u128::from_str_radix(digits, radix).map_err(|_| self.unknown(node))?;
        self.read.extend(i128::try_from(value));
        let old = radix == 10 && digits.len() > 1 && digits.starts_with('0');
        let ty = match width_of(suffix) {
            Some(width) => Type::Int(width.name),
            None if suffix.is_empty() && !old => self.types.number(),
            None => return Err(self.unknown(node)),
        };
        Ok(Value {
            text: value.to_string(),
            ty,
        })
    }

    pub(super) fn negate(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let inner = form.part("value").ok_or_else(|| self.unknown(node))?;
        let value = self.value(inner)?;
        if let Some(value) = self.own_sign(node, form.kind, &value)? {
            return Ok(value);
        }
        self.integer(node, &value)?;
        let raw = format!("(-{})", value.text);
        let literal = self
            .syntax
            .form(self.syntax.plain(inner))
            .is_some_and(|form| form.kind == "number");
        if literal {
            return Ok(Value {
                text: raw,
                ty: value.ty,
            });
        }
        Ok(self.fitted(self.overflows(node, form), &raw, &value.ty))
    }

    pub(super) fn before(
        &mut self,
        node: Node<'t>,
        first: &Value,
        second: &Value,
    ) -> Outcome<String> {
        let parts: Vec<(String, Type)> = match self.types.head(&first.ty) {
            Type::Tuple(types) => {
                let count = types.len();
                let types = types.into_iter().enumerate();
                types
                    .map(|(at, ty)| (projection("", at, count), ty))
                    .collect()
            }
            Type::Shape(shape) if shape.record && shape.ordered && shape.hidden.is_empty() => {
                let fields = shape.fields().iter();
                fields
                    .map(|(name, ty)| (format!(".{}", escaped(name)), ty.clone()))
                    .collect()
            }
            _ => return Err(self.unknown(node)),
        };
        let mut text = String::new();
        for (at, ty) in parts.iter().rev() {
            if !matches!(
                self.types.settled(ty, self.integer),
                Some(Type::Int(_) | Type::Char | Type::Text(Units::Characters))
            ) {
                return Err(self.unknown(node));
            }
            let (a, b) = (
                format!("{}{at}", first.text),
                format!("{}{at}", second.text),
            );
            let less = format!("decide ({a} < {b})");
            text = if text.is_empty() {
                format!("({less})")
            } else {
                format!("({less} || ({a} == {b} && {text}))")
            };
        }
        if text.is_empty() {
            return Err(self.unknown(node));
        }
        Ok(text)
    }

    fn divided(
        &mut self,
        node: Node<'t>,
        operator: &str,
        overflow: &str,
        left: &Value,
        right: &Value,
    ) -> Outcome<Value> {
        let (a, b) = (&left.text, &right.text);
        let plain = |text: String| Value {
            text,
            ty: left.ty.clone(),
        };
        let (kind, way) = operator.split_once('.').ok_or_else(|| self.unknown(node))?;
        let (divide, remain) = match way {
            "truncate" => ("Int.tdiv", "Int.tmod"),
            "floor" => ("Int.fdiv", "Int.fmod"),
            _ => return Err(self.unknown(node)),
        };
        let constant = b.parse::<u128>().is_ok_and(|value| value > 0);
        let by = if constant {
            right.clone()
        } else {
            self.bind(&format!("(Lang.nonzero {b})"), right.ty.clone())
        };
        let quotient = format!("({divide} {a} {})", by.text);
        let quotient = if constant {
            plain(quotient)
        } else {
            self.fitted(overflow, &quotient, &left.ty)
        };
        match kind {
            "divide" => Ok(quotient),
            "remainder" => Ok(plain(format!("({remain} {a} {})", by.text))),
            _ => Err(self.unknown(node)),
        }
    }

    pub(super) fn operate(
        &mut self,
        node: Node<'t>,
        operator: &str,
        overflow: &str,
        left: &Value,
        right: &Value,
    ) -> Outcome<Value> {
        if operator == "power" {
            self.integer(node, left)?;
            self.same(node, &right.ty, &Type::Int("u32"))?;
            let text = format!("(Lang.power {} {})", left.text, right.text);
            let raw = self.bind(&text, left.ty.clone()).text;
            return Ok(self.fitted(overflow, &raw, &left.ty));
        }
        if operator.starts_with("shift.") {
            return self.shift(node, operator, overflow, left, right);
        }
        if let Some(value) = self.joined(node, operator, left, right)? {
            return Ok(value);
        }
        let head = self.types.head(&left.ty);
        if operator.starts_with("bits.") {
            return self.bits(node, operator, left, right);
        }
        let (a, b) = (&left.text, &right.text);
        let truth = |text: String| Value {
            text,
            ty: Type::Bool,
        };
        match operator {
            "equal" | "different"
                if self.pointers() && matches!(self.types.head(&left.ty), Type::Option(_)) =>
            {
                let ((pointer, "none") | ("none", pointer)) = (a.as_str(), b.as_str()) else {
                    return Err(refusal(node, "formal does not compare two pointers"));
                };
                let test = if operator == "equal" {
                    "isNone"
                } else {
                    "isSome"
                };
                return Ok(truth(format!("(Option.{test} {pointer})")));
            }
            "equal" | "different" => {
                self.equal(node, &left.ty)?;
                let sign = if operator == "equal" { "==" } else { "!=" };
                return Ok(truth(format!("({a} {sign} {b})")));
            }
            "less" | "atMost" | "greater" | "atLeast"
                if matches!(head, Type::Text(_) | Type::Char) => {}
            "less" | "atMost" | "greater" | "atLeast"
                if matches!(head, Type::Shape(_) | Type::Tuple(_)) =>
            {
                let (left, right) = (self.held(left.clone()), self.held(right.clone()));
                let (first, second) = if matches!(operator, "less" | "atLeast") {
                    (left, right)
                } else {
                    (right, left)
                };
                let before = self.before(node, &first, &second)?;
                let strict = matches!(operator, "less" | "greater");
                return Ok(truth(if strict {
                    before
                } else {
                    format!("(!{before})")
                }));
            }
            _ => self.integer(node, left)?,
        }
        let plain = |text: String| Value {
            text,
            ty: left.ty.clone(),
        };
        Ok(match operator {
            "less" => truth(format!("(decide ({a} < {b}))")),
            "atMost" => truth(format!("(decide ({a} ≤ {b}))")),
            "greater" => truth(format!("(decide ({a} > {b}))")),
            "atLeast" => truth(format!("(decide ({a} ≥ {b}))")),
            "min" => plain(format!("(min {a} {b})")),
            "max" => plain(format!("(max {a} {b})")),
            "add" => self.fitted(overflow, &format!("({a} + {b})"), &left.ty),
            "subtract" => self.fitted(overflow, &format!("({a} - {b})"), &left.ty),
            "multiply" => self.fitted(overflow, &format!("({a} * {b})"), &left.ty),
            _ => {
                return self.divided(node, operator, overflow, left, right);
            }
        })
    }

    pub(super) fn lazy(
        &mut self,
        operator: &str,
        left: Node<'t>,
        right: Node<'t>,
    ) -> Outcome<Value> {
        let first = self.value(left)?;
        self.same(left, &first.ty, &Type::Bool)?;
        let at = self.frame.lines.len();
        self.frame.depth += 1;
        let second = self.value(right)?;
        self.frame.depth -= 1;
        self.same(right, &second.ty, &Type::Bool)?;
        let and = operator == "and";
        if self.frame.lines.len() == at {
            let sign = if and { "&&" } else { "||" };
            return Ok(Value {
                text: format!("({} {sign} {})", first.text, second.text),
                ty: Type::Bool,
            });
        }
        self.fresh += 1;
        let name = format!("v'{}", self.fresh);
        let test = if and {
            first.text
        } else {
            format!("(!{})", first.text)
        };
        self.frame.lines.insert(
            at,
            (self.frame.depth, format!("let {name} ← if {test} then")),
        );
        self.frame
            .lines
            .push((self.frame.depth + 1, format!("pure {}", second.text)));
        self.line("else".to_string());
        self.frame
            .lines
            .push((self.frame.depth + 1, format!("pure {}", !and)));
        Ok(Value {
            text: name,
            ty: Type::Bool,
        })
    }
}
