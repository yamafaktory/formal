//! How formal translates an expression: numbers, operators, casts and calls.

use tree_sitter::Node;

use super::{
    lean::escaped,
    syntax::{
        Form,
        Syntax,
    },
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::{
        Type,
        projection,
        width_of,
    },
};

impl<'t> Translator<'_, 't> {
    pub(super) fn values(&mut self, nodes: &[Node<'t>]) -> Outcome<Vec<Value>> {
        let mut held: Vec<Value> = Vec::new();
        for node in nodes {
            let at = self.frame.lines.len();
            let value = self.value(*node)?;
            held = held
                .into_iter()
                .rev()
                .map(|before| self.keep(before, at))
                .collect();
            held.reverse();
            held.push(value);
        }
        Ok(held)
    }

    pub(super) fn builtin(&self, node: Node<'t>, form: &Form<'t>) -> Outcome<()> {
        let word = matches!(form.kind, "position" | "true" | "false" | "none").then_some(node);
        let defined = |name: &str| {
            let mut found = Vec::new();
            self.named("constant", self.syntax.root, name, &mut found);
            !found.is_empty()
        };
        match form
            .part("builtin")
            .or(word)
            .map(|name| self.syntax.text(name))
        {
            Some(name)
                if !self.functions(name).is_empty()
                    || defined(name)
                    || self.find(name).is_some()
                    || self.frame.locals.contains(&name) =>
            {
                Err(refusal(
                    node,
                    &format!("the file gives `{name}` a meaning of its own"),
                ))
            }
            Some(name) => match self.syntax.rebound(name, None) {
                Some(why) => Err(refusal(node, &why)),
                None => Ok(()),
            },
            None => Ok(()),
        }
    }

    #[expect(clippy::too_many_lines, reason = "one arm for each form")]
    pub(super) fn value(&mut self, node: Node<'t>) -> Outcome<Value> {
        let node = self.syntax.plain(node);
        let Some(form) = self.syntax.form(node) else {
            return Err(self.unknown(node));
        };
        self.builtin(node, form)?;
        let part = |name: &str| form.part(name).ok_or_else(|| self.unknown(node));
        match form.kind {
            "number" => self.number(node),
            "true" | "false" => Ok(Value {
                text: form.kind.to_string(),
                ty: Type::Bool,
            }),
            "none" => Ok(Value {
                text: "none".to_string(),
                ty: Type::Option(Box::new(self.types.open())),
            }),
            "some" => {
                let inner = self.value(part("value")?)?;
                Ok(Value {
                    text: format!("(some {})", inner.text),
                    ty: Type::Option(Box::new(inner.ty)),
                })
            }
            "name" => self.named_value(node),
            "tuple" => {
                let items: Vec<Node<'t>> = form.all("item").collect();
                let values = self.values(&items)?;
                let texts: Vec<&str> = values.iter().map(|value| value.text.as_str()).collect();
                Ok(Value {
                    text: format!("({})", texts.join(", ")),
                    ty: Type::Tuple(values.iter().map(|value| value.ty.clone()).collect()),
                })
            }
            "part" => {
                let at = self.syntax.text(part("at")?).parse::<usize>();
                let value = self.value(part("value")?)?;
                match (self.types.head(&value.ty), at) {
                    (Type::Shape(_), Ok(at)) => self.at(node, &value, at),
                    (Type::Tuple(parts), Ok(at)) if at < parts.len() => Ok(Value {
                        text: projection(&value.text, at, parts.len()),
                        ty: parts[at].clone(),
                    }),
                    _ => Err(self.unknown(node)),
                }
            }
            "attempt" => {
                let value = self.value(part("value")?)?;
                let item = self.types.open();
                self.same(node, &value.ty, &Type::Option(Box::new(item.clone())))?;
                let other = self.types.open();
                let result = self.frame.result.clone();
                self.same(node, &result, &Type::Option(Box::new(other)))?;
                let value = self.fixed(&value);
                self.line(format!("if (Option.isNone {}) then", value.text));
                self.frame
                    .lines
                    .push((self.frame.depth + 1, "return none".to_string()));
                Ok(Value {
                    text: format!("(Option.getD {} default)", value.text),
                    ty: item,
                })
            }
            "bound" => {
                let ty = self.cast_type(part("type")?)?;
                let Type::Int(name) = ty else {
                    return Err(self.unknown(node));
                };
                let width = width_of(name).ok_or_else(|| self.unknown(node))?;
                let text = if form.setting("is") == Some("high") {
                    width.high()
                } else {
                    width.low()
                };
                Ok(Value { text, ty })
            }
            "negate" => self.negate(node, form),
            "flip" => {
                let value = self.value(part("value")?)?;
                self.flip(node, &value)
            }
            "position" => {
                let at = self
                    .position
                    .ok_or_else(|| refusal(node, "formal reads this word only in a constant"))?;
                self.read.push(at);
                Ok(Value {
                    text: at.to_string(),
                    ty: self.types.number(),
                })
            }
            "not" => {
                let value = self.value(part("value")?)?;
                if self.language.setting("flip") == Some(form.kind)
                    && self.types.head(&value.ty) != Type::Bool
                {
                    return self.flip(node, &value);
                }
                self.same(node, &value.ty, &Type::Bool)?;
                Ok(Value {
                    text: format!("(!{})", value.text),
                    ty: Type::Bool,
                })
            }
            "binary" => {
                let (left, right) = (part("left")?, part("right")?);
                let operator = match form.part("operator") {
                    Some(operator) => self.meaning(node, self.syntax.text(operator))?,
                    None => form.setting("operator").ok_or_else(|| self.unknown(node))?,
                };
                if matches!(operator, "and" | "or") {
                    return self.lazy(operator, left, right);
                }
                let values = self.values(&[left, right])?;
                self.operate(
                    node,
                    operator,
                    self.overflows(node, form),
                    &values[0],
                    &values[1],
                )
            }
            "cast" => {
                let (value, wanted) = (part("value")?, part("type")?);
                let value = self.value(value)?;
                let ty = self.cast_type(wanted)?;
                let text = if self.types.head(&value.ty) == Type::Bool {
                    format!("(if {} then 1 else 0)", value.text)
                } else {
                    self.integer(node, &value)?;
                    format!("({}.wrap {})", self.width(&ty), value.text)
                };
                Ok(Value { text, ty })
            }
            "absolute" => {
                let value = self.value(part("value")?)?;
                self.integer(node, &value)?;
                let raw = format!("(Int.ofNat (Int.natAbs {}))", value.text);
                Ok(self.fitted(self.overflow(form), &raw, &value.ty))
            }
            "length" => {
                let value = self.value(part("value")?)?;
                let item = self.types.open();
                self.same(node, &value.ty, &Type::List(Box::new(item)))?;
                Ok(Value {
                    text: format!("(Int.ofNat (List.length {}))", value.text),
                    ty: Type::Int(self.language.setting("length").unwrap_or(self.integer)),
                })
            }
            "item" => {
                let values = self.values(&[part("value")?, part("at")?])?;
                let item = self.types.open();
                self.same(node, &values[0].ty, &Type::List(Box::new(item.clone())))?;
                self.integer(node, &values[1])?;
                let (list, at) = (&values[0].text, &values[1].text);
                let at = if self.language.setting("index") == Some("end") {
                    format!("(if {at} < 0 then {at} + Int.ofNat (List.length {list}) else {at})")
                } else {
                    at.clone()
                };
                Ok(self.bind(&format!("(item {list} {at})"), item))
            }
            "unwrap" => {
                let value = self.value(part("value")?)?;
                let item = self.types.open();
                self.same(node, &value.ty, &Type::Option(Box::new(item.clone())))?;
                if self.pointers() {
                    return Ok(self.pointed(value));
                }
                Ok(self.bind(&value.text, item))
            }
            "call" => self.call(node, form),
            "get" => self.get(node, form),
            "make" => self.made(node, form),
            "case" => {
                let (ty, name) = (part("type")?, part("name")?);
                self.build(
                    node,
                    self.syntax.text(ty),
                    Some(self.syntax.text(name)),
                    &[],
                )
            }
            "if" | "match" | "block" => self
                .last(node, true)?
                .ok_or_else(|| refusal(node, "formal needs a value here")),
            _ => Err(self.unknown(node)),
        }
    }

    fn cast_type(&mut self, node: Node<'t>) -> Outcome<Type> {
        let form = self.syntax.form(node);
        if form.is_some_and(|form| form.kind == "type") {
            return self.ty(node);
        }
        let name = self.syntax.text(node);
        self.language
            .setting(name)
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

    fn named_value(&mut self, node: Node<'t>) -> Outcome<Value> {
        let name = self.syntax.text(node);
        if let Some(held) = self.find(name) {
            return Ok(held);
        }
        if self.frame.locals.contains(&name) {
            return Err(refusal(
                node,
                &format!("`{name}` may have no value yet here"),
            ));
        }
        let mut found = Vec::new();
        self.named("constant", self.syntax.root, name, &mut found);
        let [constant] = found.as_slice() else {
            return Err(refusal(
                node,
                &format!("formal does not know what `{name}` holds here"),
            ));
        };
        if self.open.iter().any(|held| held == name) {
            return Err(self.unknown(node));
        }
        if let Some(why) = self.syntax.altered(name, *constant) {
            return Err(refusal(node, &why));
        }
        let at = Self::place_of(*constant);
        let constant = self.written(*constant).ok_or_else(|| self.unknown(node))?;
        let form = self
            .syntax
            .form(constant)
            .ok_or_else(|| self.unknown(node))?;
        let ty = form.part("type").map(|ty| self.ty(ty)).transpose()?;
        let scope = std::mem::take(&mut self.frame.scope);
        self.open.push(name.to_string());
        let position = self.position.replace(at);
        let value = self.value(form.part("value").ok_or_else(|| self.unknown(node))?);
        self.position = position;
        self.open.pop();
        self.frame.scope = scope;
        let value = value?;
        if let Some(ty) = ty {
            self.same(constant, &value.ty, &ty)?;
        }
        if self.syntax.dynamic()
            && let Some(Type::List(_)) = self.types.settled(&value.ty, self.integer)
        {
            return Err(refusal(
                node,
                &format!("other code can change the list that `{name}` holds"),
            ));
        }
        Ok(value)
    }

    fn negate(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let inner = form.part("value").ok_or_else(|| self.unknown(node))?;
        let value = self.value(inner)?;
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

    fn fitted(&mut self, overflow: &str, raw: &str, ty: &Type) -> Value {
        match overflow {
            "stop" => {
                let action = format!("({} {raw})", self.width(ty));
                self.bind(&action, ty.clone())
            }
            "option" => Value {
                text: format!("({} {raw})", self.width(ty)),
                ty: Type::Option(Box::new(ty.clone())),
            },
            "wrap" | "clamp" => Value {
                text: format!("({}.{overflow} {raw})", self.width(ty)),
                ty: ty.clone(),
            },
            _ => Value {
                text: raw.to_string(),
                ty: ty.clone(),
            },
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
        if operator.starts_with("shift.") {
            return self.shift(node, operator, overflow, left, right);
        }
        self.same(node, &left.ty, &right.ty)?;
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
                    self.bind(&format!("(nonzero {b})"), right.ty.clone())
                };
                let quotient =
                    self.fitted(overflow, &format!("({divide} {a} {})", by.text), &left.ty);
                match kind {
                    "divide" => quotient,
                    "remainder" => plain(format!("({remain} {a} {})", by.text)),
                    _ => return Err(self.unknown(node)),
                }
            }
        })
    }

    fn lazy(&mut self, operator: &str, left: Node<'t>, right: Node<'t>) -> Outcome<Value> {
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

    fn call(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let (Some(name), Some(arguments)) = (form.part("name"), form.part("arguments")) else {
            return Err(self.unknown(node));
        };
        let name = self.syntax.text(name);
        let mut arguments = Syntax::children(arguments);
        let owner = if let Some(ty) = form.part("type") {
            let text = self.syntax.text(ty);
            let ty = self.known(ty, text)?;
            if let Type::Shape(shape) = &ty
                && shape
                    .variants
                    .iter()
                    .any(|held| !shape.record && held.name == name)
            {
                return self.build(node, text, Some(name), &arguments);
            }
            Some(ty.lean())
        } else if let Some(receiver) = form.part("receiver") {
            let value = self.value(receiver)?;
            arguments.insert(0, receiver);
            match self.types.head(&value.ty) {
                ty @ Type::Shape(_) => Some(ty.lean()),
                Type::Option(item) if self.pointers() => Some(self.types.head(&item).lean()),
                _ => return Err(self.unknown(node)),
            }
        } else {
            if self.find(name).is_some() || self.frame.locals.contains(&name) {
                return Err(self.unknown(node));
            }
            if self.functions(name).is_empty() && self.declares(name) {
                return match (self.known(node, name)?, arguments.as_slice()) {
                    (Type::Shape(_), _) => self.build(node, name, None, &arguments),
                    (ty @ Type::Int(_), [value]) => {
                        let value = self.value(*value)?;
                        self.integer(node, &value)?;
                        let text = format!("({}.wrap {})", self.width(&ty), value.text);
                        Ok(Value { text, ty })
                    }
                    _ => Err(self.unknown(node)),
                };
            }
            None
        };
        let functions = self.owned(owner.as_deref(), name);
        let [function] = functions.as_slice() else {
            return Err(refusal(
                node,
                &format!("formal needs one plain function `{name}` in this file"),
            ));
        };
        let mut values = self.values(&arguments)?;
        let lean = self.whole(*function, name).replace('.', "_");
        if !self.done.iter().any(|(held, _, _)| *held == lean) {
            self.function(name, *function)?;
        }
        let Some((_, parameters, result)) =
            self.done.iter().find(|(held, _, _)| *held == lean).cloned()
        else {
            return Err(self.unknown(node));
        };
        if parameters.len() != values.len() {
            return Err(self.unknown(node));
        }
        if form.part("receiver").is_some() && self.pointers() {
            let own = values.remove(0);
            let wanted = matches!(parameters[0], Type::Option(_));
            let held = matches!(self.types.head(&own.ty), Type::Option(_));
            let own = match (held, wanted) {
                (true, false) => self.pointed(own),
                (false, true) => Value {
                    text: format!("(some {})", own.text),
                    ty: Type::Option(Box::new(own.ty)),
                },
                _ => own,
            };
            values.insert(0, own);
        }
        for (value, ty) in values.iter().zip(&parameters) {
            self.same(node, &value.ty, ty)?;
        }
        let texts: Vec<&str> = values.iter().map(|value| value.text.as_str()).collect();
        Ok(self.bind(
            &format!("{} ({})", escaped(&lean), texts.join(", ")),
            result,
        ))
    }
}
