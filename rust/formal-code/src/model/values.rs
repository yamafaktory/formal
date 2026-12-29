//! How formal translates an expression: numbers, operators, casts and calls.

use std::rc::Rc;

use tree_sitter::Node;

use super::{
    closures::LATE,
    generic::Instance,
    lazy::reaches,
    lean::{
        Table,
        defined,
        escaped,
    },
    lent::Done,
    syntax::{
        Form,
        Syntax,
    },
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
        unit,
    },
    types::{
        Type,
        Units,
        projection,
        width_of,
    },
};

const TABLE: usize = 2000;
const DEEP: usize = 60;

impl<'t> Translator<'_, 't> {
    pub(super) fn values(&mut self, nodes: &[Node<'t>]) -> Outcome<Vec<Value>> {
        let mut held: Vec<Value> = Vec::new();
        for node in nodes {
            let at = self.frame.lines.len();
            let value = self.read(*node)?;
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

    pub(super) fn index(&self, list: &str, at: &str) -> String {
        if self.language.setting("index") == Some("end") {
            format!("(if {at} < 0 then {at} + Int.ofNat (List.length {list}) else {at})")
        } else {
            at.to_string()
        }
    }

    pub(super) fn builtin(&self, node: Node<'t>, form: &Form<'t>) -> Outcome<()> {
        let word = matches!(form.kind, "position" | "true" | "false" | "none").then_some(node);
        match form
            .part("builtin")
            .or(word)
            .map(|name| self.syntax.text(name))
        {
            Some(name)
                if !self.owned(None, name).is_empty()
                    || self.defines(name)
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

    pub(super) fn value(&mut self, node: Node<'t>) -> Outcome<Value> {
        let node = self.syntax.plain(node);
        if !self.reach.open {
            return self.own_value(node);
        }
        let value = self.open_value(node)?;
        self.aimed(node, value)
    }

    fn open_value(&mut self, node: Node<'t>) -> Outcome<Value> {
        if let Some(value) = self.given.get(&node.id()) {
            return Ok(value.clone());
        }
        let blank = self.reach.blanks.borrow().get(&node.id()).cloned();
        if let Some(why) = blank
            && !self.reach.hopeless.borrow().contains(&node.id())
        {
            let found = self.left_blank(node, &why, true)?;
            return found.ok_or(why);
        }
        let place = (node.id(), self.frame.scope.len(), self.given.len());
        if let Some(why) = self.hopeless.get(&place) {
            return Err(why.clone());
        }
        let form = self.syntax.form(node);
        let nested = form.is_some_and(|form| matches!(form.kind, "binary" | "get" | "part"));
        let saved = nested.then(|| self.clone());
        self.own_value(node).or_else(|why| {
            if let Some(saved) = saved {
                self.back_to(saved);
            }
            let found = self.outside_value(node).ok().flatten().ok_or(why);
            if let Err(why) = &found {
                self.blamed_on(node, why);
                self.hopeless.insert(place, why.clone());
            }
            found
        })
    }

    pub(super) fn back_to(&mut self, saved: Self) {
        let hopeless = std::mem::take(&mut self.hopeless);
        let blamed = self.blamed.take();
        *self = Self {
            blamed,
            hopeless,
            ..saved
        };
    }

    #[expect(clippy::too_many_lines, reason = "one arm for each form")]
    fn own_value(&mut self, node: Node<'t>) -> Outcome<Value> {
        let Some(form) = self.syntax.form(node) else {
            return Err(self.unknown(node));
        };
        if let Some(value) = self.own_method(node)? {
            return Ok(value);
        }
        self.builtin(node, form)?;
        let part = |name: &str| form.part(name).ok_or_else(|| self.unknown(node));
        match form.kind {
            "group" => {
                let saved = self.clone();
                let value = self.value(part("value")?)?;
                if self.copied(node, &value.ty).is_ok() {
                    return Ok(value);
                }
                self.back_to(saved);
                let call = self.syntax.own_call(node);
                self.call(node, call.ok_or_else(|| self.unknown(node))?)
            }
            "number" => self.number(node),
            "true" | "false" => Ok(Value {
                text: form.kind.to_string(),
                ty: Type::Bool,
            }),
            "unwritten" => Ok(Value {
                text: "()".to_string(),
                ty: super::translate::unwritten(),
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
            "good" | "bad" => self.outcome(form, part("value")?),
            "name" => self.of_name(node, self.syntax.text(node)),
            "written" => self.formatted(node, form),
            "parsed" => self.parsed(node, form),
            "writes" => self.writes(node, form),
            "within" => {
                let values = self.values(&[part("from")?, part("to")?, part("value")?])?;
                let [from, to, value] = values.as_slice() else {
                    return Err(self.unknown(node));
                };
                let end = form.setting("end").unwrap_or("atMost");
                let low = self.operate(node, "atLeast", "none", value, from)?;
                let high = self.operate(node, end, "none", value, to)?;
                Ok(Value {
                    text: format!("({} && {})", low.text, high.text),
                    ty: Type::Bool,
                })
            }
            "range" => {
                self.builtin(node, form)?;
                if self.checked()
                    && self.is_kept(node)
                    && let (Some(from), Some(to)) = (form.part("from"), form.part("to"))
                {
                    return self.kept_range(node, from, to);
                }
                let (text, ty) = self.range(node, form.part("from"), part("to")?)?;
                Ok(Value {
                    text,
                    ty: Type::List(Box::new(ty)),
                })
            }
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
                let name = at
                    .as_ref()
                    .map_or_else(|_| String::new(), |at| format!("x{at}"));
                let value = match self.types.head(&value.ty) {
                    Type::Shape(_) => self.promoted(node, value, &name)?,
                    _ => value,
                };
                match (self.types.head(&value.ty), at) {
                    (Type::Shape(_), Ok(at)) => self.at(node, &value, at),
                    (Type::Tuple(parts), Ok(at)) if at < parts.len() => Ok(Value {
                        text: projection(&value.text, at, parts.len()),
                        ty: parts[at].clone(),
                    }),
                    _ => Err(self.unknown(node)),
                }
            }
            "attempt" => self.attempt(node, part("value")?),
            "bound" => {
                let ty = self.cast_type(part("type")?)?;
                let Type::Int(name) = self.types.head(&ty) else {
                    return Err(self.unknown(node));
                };
                let width = width_of(name).ok_or_else(|| self.unknown(node))?;
                let text = match form.setting("is") {
                    Some("bits") => {
                        let ty = Type::Int("u32");
                        let text = width.bits.to_string();
                        return Ok(Value { text, ty });
                    }
                    Some("high") => width.high(),
                    _ => width.low(),
                };
                Ok(Value { text, ty })
            }
            "await" => {
                let call = self.syntax.started(part("value")?);
                let value = self.value(call)?;
                let kept = self.syntax.future(call);
                let kept = kept.filter(|_| call.kind() == "identifier");
                if !self.awaited.contains(&kept.unwrap_or(call).id()) {
                    return Err(refusal(
                        node,
                        "formal follows a future only where the code awaits it at once",
                    ));
                }
                Ok(value)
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
                if let Some(value) = self.own_sign(node, form.kind, &value)? {
                    return Ok(value);
                }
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
                if matches!(operator, "in" | "outside")
                    && let Some(mut value) = self.one_of(node, left, right)?
                {
                    if operator == "outside" {
                        value.text = format!("(!{})", value.text);
                    }
                    return Ok(value);
                }
                let values = self.values(&[left, right])?;
                if let Some(value) = self.own_operator(node, form, &values)? {
                    return Ok(value);
                }
                if values
                    .iter()
                    .all(|value| self.answered(&value.ty).is_some())
                {
                    return Err(self.unknown(node));
                }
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
                if form.setting("is") == Some("from")
                    && let Some(function) = self.turning(&value.ty, &ty)
                {
                    return self.turned_by(node, function, value);
                }
                self.cast_to(node, value, ty)
            }
            "absolute" => {
                let value = self.value(part("value")?)?;
                self.integer(node, &value)?;
                let raw = format!("(Int.ofNat (Int.natAbs {}))", value.text);
                Ok(self.fitted(self.overflow(form), &raw, &value.ty))
            }
            "length" => {
                let value = self.value(part("value")?)?;
                self.length(node, &value)
            }
            "text" => self.text(node, form),
            "list" => self.list(node, form),
            "extend" => self.extend(node, form),
            "filled" => self.filled(node, form),
            "size_of" => self.size_of(node, form),
            "character" => self.character(node),
            "slice" => self.slice(node, form),
            "item" => {
                let values = self.values(&[part("value")?, part("at")?])?;
                if let Some(value) = self.own_index(node, &values)? {
                    return Ok(value);
                }
                if let Some(cut) = self.cut_by(node, &values[0], &values[1])? {
                    return Ok(self.bind(&cut.text, cut.ty));
                }
                let item = self.types.open();
                let head = self.types.head(&values[0].ty);
                if let Type::Map(key, held, _) = head {
                    self.same(node, &values[1].ty, &key)?;
                    let found = format!("(Lang.lookup {} {})", values[0].text, values[1].text);
                    return Ok(self.bind(&found, *held));
                }
                match head {
                    Type::Text(Units::Bytes) => self.same(node, &item, &Type::Int("u8"))?,
                    Type::Text(Units::Characters) => {}
                    _ => self.same(node, &values[0].ty, &Type::List(Box::new(item.clone())))?,
                }
                self.integer(node, &values[1])?;
                let (list, at) = (&values[0].text, &values[1].text);
                let at = self.index(list, at);
                let found = format!("(Lang.item {list} {at})");
                if head == Type::Text(Units::Characters) {
                    let letter = self.bind(&found, Type::Char);
                    return Ok(Value {
                        text: format!("[{}]", letter.text),
                        ty: head,
                    });
                }
                Ok(self.bind(&found, item))
            }
            "unwrap" => {
                let value = self.value(part("value")?)?;
                if let Type::Result(good, _) = self.types.head(&value.ty) {
                    return Ok(self.bind(&format!("Lang.good {}", value.text), *good));
                }
                let item = self.types.open();
                self.same(node, &value.ty, &Type::Option(Box::new(item.clone())))?;
                if self.pointers() {
                    return Ok(self.pointed(value));
                }
                Ok(self.bind(&value.text, item))
            }
            "call" => match self.lent_whole(node, form) {
                Some(list) => self.value(list),
                None => self.call(node, form),
            },
            "lent" => self.placed(node, form),
            "get" => self.get(node, form),
            "make" => self.made(node, form),
            "skip" if self.syntax.text(node) == "()" => Ok(unit()),
            "case" => {
                let (ty, name) = (part("type")?, part("name")?);
                let owner = self.syntax.text(ty);
                let path = format!("{owner}::{}", self.syntax.text(name));
                if let [constant] = self.look(&["constant"], &path).as_slice()
                    && self.syntax.has_modules()
                    && self.owner(*constant).is_none()
                {
                    return self.constant_value(node, self.syntax.text(name), *constant);
                }
                if let Some((owner, case)) = self.lone_case(node, &path)? {
                    return self.build(node, &owner, Some(&case), &[]);
                }
                if let Some(constant) = self.owned_constant(owner, self.syntax.text(name)) {
                    let ty = self.known(ty, owner)?;
                    let before = self.frame.owner.replace(ty);
                    let value = self.constant_value(node, self.syntax.text(name), constant);
                    self.frame.owner = before;
                    return value;
                }
                self.build(
                    node,
                    self.syntax.text(ty),
                    Some(self.syntax.text(name)),
                    &[],
                )
            }
            "if" | "match" | "block" | "forever" | "once" => self
                .last(node, true)?
                .ok_or_else(|| refusal(node, "formal needs a value here")),
            _ => Err(self.unknown(node)),
        }
    }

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

    fn cast_type(&mut self, node: Node<'t>) -> Outcome<Type> {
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

    pub(super) fn of_name(&mut self, node: Node<'t>, name: &str) -> Outcome<Value> {
        if let Some(held) = self.find(name) {
            if matches!(held.ty, Type::Function(_)) {
                return Err(self.unknown(node));
            }
            return Ok(held);
        }
        if self.frame.locals.contains(&name) {
            return Err(refusal(
                node,
                &format!("`{name}` may have no value yet here"),
            ));
        }
        if let Some((owner, case)) = self.lone_case(node, name)? {
            return self.build(node, &owner, Some(&case), &[]);
        }
        let found = self.look(&["constant"], name);
        if found.is_empty()
            && let Some(value) = self.sentinel(node, name)?
        {
            return Ok(value);
        }
        let found: Vec<Node<'t>> = found
            .into_iter()
            .filter(|node| !self.syntax.has_modules() || self.owner(*node).is_none())
            .collect();
        let records = self.look(&["record"], name);
        if let ([], [record]) = (found.as_slice(), records.as_slice())
            && record.child_by_field_name("body").is_none()
        {
            return self.build(node, name, None, &[]);
        }
        let [constant] = found.as_slice() else {
            return Err(refusal(
                node,
                &format!("formal does not know what `{name}` holds here"),
            ));
        };
        self.constant_value(node, name, *constant)
    }

    fn owned_constant(&self, owner: &str, name: &str) -> Option<Node<'t>> {
        let own = self.frame.owner.as_ref();
        let own = own.and_then(|own| self.types.name(own));
        let owner = match own {
            Some(own) if self.language.setting("self") == Some(owner) => own,
            _ => owner.to_string(),
        };
        let mut found = self.syntax.named("constant", name).into_iter();
        let mut found = found.by_ref().filter(|node| {
            let held = self.owner(*node).map(|held| self.syntax.text(held));
            held == Some(owner.as_str())
        });
        let first = found.next()?;
        found.next().is_none().then_some(first)
    }

    fn constant_value(&mut self, node: Node<'t>, name: &str, constant: Node<'t>) -> Outcome<Value> {
        if self.open.iter().any(|held| held == name) {
            return Err(self.unknown(node));
        }
        if let Some(why) = self.syntax.altered(name, constant) {
            return Err(refusal(node, &why));
        }
        let at = Self::place_of(constant);
        let constant = self.written(constant).ok_or_else(|| self.unknown(node))?;
        let form = self
            .syntax
            .form(constant)
            .ok_or_else(|| self.unknown(node))?;
        let ty = form.part("type").map(|ty| self.ty(ty)).transpose()?;
        let scope = std::mem::take(&mut self.frame.scope);
        let covered = self.frame.covered.len();
        let texts = scope.iter().map(|held| held.text.clone());
        self.frame.covered.extend(texts);
        self.open.push(name.to_string());
        let position = self.position.replace(at);
        let value = self.value(form.part("value").ok_or_else(|| self.unknown(node))?);
        self.position = position;
        self.open.pop();
        self.frame.scope = scope;
        self.frame.covered.truncate(covered);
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
        Ok(if value.text.starts_with('[') && value.text.len() > TABLE {
            self.table(constant, name, value)
        } else {
            value
        })
    }

    fn table(&mut self, constant: Node<'t>, name: &str, value: Value) -> Value {
        let held = self
            .tables
            .iter()
            .position(|table| table.node == constant.id());
        let at = held.unwrap_or(self.tables.len());
        if held.is_none() {
            let plain = |letter: char| {
                if letter.is_ascii_alphanumeric() {
                    letter
                } else {
                    '_'
                }
            };
            let name: String = name.chars().map(plain).collect();
            let ty = self.lean_type(&value.ty);
            self.tables.push(Table {
                node: constant.id(),
                name: format!("table'{at}'{name}"),
                ty,
                text: value.text,
            });
        }
        Value {
            text: self.tables[at].name.clone(),
            ty: value.ty,
        }
    }

    fn negate(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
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

    pub(super) fn received(
        &mut self,
        value: Value,
        (kind, name): (&str, &str),
        arguments: &[Node<'t>],
    ) -> Outcome<Vec<Value>> {
        let mut values = vec![value];
        for argument in arguments {
            if self.is_closure(*argument) {
                values.push(super::translate::unit());
                continue;
            }
            let at = self.frame.lines.len();
            let mut value = self.value(*argument)?;
            if kind == "list" && name != "get" {
                value = self.unrolled(value);
            }
            values = values
                .into_iter()
                .rev()
                .map(|before| self.keep(before, at))
                .collect();
            values.reverse();
            values.push(value);
        }
        Ok(values)
    }

    fn called_on_type(
        &mut self,
        node: Node<'t>,
        ty: Node<'t>,
        name: &'t str,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        if self.syntax.has_modules() && self.syntax.is_own_module(&self.from, self.syntax.text(ty))
        {
            return Ok(None);
        }
        if let Some(value) = self.of_written_type(node, ty, name, arguments)? {
            return Ok(Some(value));
        }
        if let Some(value) = self.of_memory(node, ty, name, arguments)? {
            return Ok(Some(value));
        }
        if let Some(value) = self.default_value(node, ty, name, arguments)? {
            return Ok(Some(value));
        }
        if let Some(value) = self.made_from(node, ty, name, arguments)? {
            return Ok(Some(value));
        }
        let whole = self.syntax.text(ty);
        let plain = whole.split_once('<').map_or(whole, |(plain, _)| plain);
        let plain = plain.trim_end_matches("::");
        let mut key = format!("{plain}::{name}");
        if !self.knows(&key) {
            let roots = self.syntax.language.standard.iter();
            let mut roots = roots.filter_map(|root| key.strip_prefix(&format!("{root}::")));
            let short = roots.next().unwrap_or(&key);
            key = short
                .strip_prefix("collections::")
                .unwrap_or(short)
                .to_string();
        }
        if self.declares(plain) || !self.knows(&key) {
            return Ok(None);
        }
        let values = self.values(arguments)?;
        let answer = self.library(node, &key, &values, arguments)?;
        if let Some(answer) = answer.as_ref().filter(|_| plain != whole) {
            let wanted = self.ty(ty)?;
            self.same(node, &answer.ty, &wanted)?;
        }
        Ok(answer)
    }

    fn called(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        name: &'t str,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        if let Some(ty) = form.part("type") {
            return self.called_on_type(node, ty, name, arguments);
        }
        let Some(receiver) = form.part("receiver") else {
            let own = !self.functions(name).is_empty()
                || self.find(name).is_some()
                || self.frame.locals.contains(&name);
            if own || self.declares(name) || !self.knows(name) {
                return Ok(None);
            }
            if let Some(why) = self.syntax.rebound(name, None) {
                return Err(refusal(node, &why));
            }
            let values = self.values(arguments)?;
            return self.library(node, name, &values, arguments);
        };
        if let Some(key) = self.of_import(node, receiver, name)? {
            let values = self.values(arguments)?;
            return self.library(node, &key, &values, arguments);
        }
        if let Some(value) = self.before_library(node, form, receiver, name, arguments)? {
            return Ok(Some(value));
        }
        let (lines, fresh) = (self.frame.lines.len(), self.fresh);
        let open = self.open.len();
        let value = match self.read(receiver) {
            Err(why) if why.what == LATE && self.open.len() == open && reaches(name) => {
                self.frame.lines.truncate(lines);
                self.fresh = fresh;
                return self.reached(node, receiver, name, arguments).map(Some);
            }
            value => value?,
        };
        if let Some(answer) = self.of_range(node, &value, name, arguments)? {
            return Ok(Some(answer));
        }
        let value = self.unrolled(value);
        let named = self.types.name(&value.ty).is_some();
        let Some(kind) = self.kind_of(&value).filter(|_| !named) else {
            if let Some(answer) = self.of_order(node, &value, name, arguments)? {
                return Ok(Some(answer));
            }
            self.frame.lines.truncate(lines);
            self.fresh = fresh;
            return Ok(None);
        };
        let (kind, value) = self.adapted(node, receiver, name, kind, value)?;
        let key = format!("{kind}.{name}");
        if self.is_changing(form) && self.syntax.language.changing.contains_key(&key) {
            self.frame.lines.truncate(lines);
            self.fresh = fresh;
            return self.change(node, receiver, &key, arguments).map(Some);
        }
        let shared = format!("integer.{name}");
        let key =
            if super::types::width_of(kind).is_some() && !self.knows(&key) && self.knows(&shared) {
                shared
            } else {
                key
            };
        if let ("list" | "text", "get", [range]) = (kind, name, arguments)
            && self
                .syntax
                .form(*range)
                .is_some_and(|form| form.kind == "range")
        {
            return self.part_of(*range, value).map(Some);
        }
        if let Some(value) = self.reckoned(node, &value, name, arguments)? {
            return Ok(Some(value));
        }
        if !self.knows(&key) {
            return Err(refusal(node, &format!("formal does not know `{key}`")));
        }
        if kind == "list" && self.moves(receiver, name) {
            return Err(refusal(
                node,
                "formal does not follow an iterator that a call moves forward",
            ));
        }
        let values = self.received(value, (kind, name), arguments)?;
        if let ("get", [whole, range]) = (name, values.as_slice())
            && let Some(cut) = self.cut_by(node, whole, range)?
        {
            return Ok(Some(Value {
                text: cut.text,
                ty: Type::Option(Box::new(cut.ty)),
            }));
        }
        let answer = self.library(node, &key, &values, arguments)?;
        if let Some(answer) = &answer
            && matches!(self.types.head(&answer.ty), Type::List(_))
        {
            self.in_turn(node, &values[0])?;
        }
        Ok(answer)
    }

    fn of_import(&self, node: Node<'t>, receiver: Node<'t>, name: &str) -> Outcome<Option<String>> {
        let held = self.syntax.text(receiver);
        if self.find(held).is_some() || self.frame.locals.contains(&held) {
            return Ok(None);
        }
        let Some(path) = self.imported(node, held) else {
            return Ok(None);
        };
        let key = format!("{path}.{name}");
        if !self.knows(&key) {
            return Err(refusal(node, &format!("formal does not know `{key}`")));
        }
        Ok(Some(key))
    }

    pub(super) fn knows(&self, key: &str) -> bool {
        self.syntax.language.library.contains_key(key)
    }

    fn receiver(
        &mut self,
        node: Node<'t>,
        receiver: Node<'t>,
        name: &str,
    ) -> Outcome<(String, Option<Value>)> {
        let (lines, fresh) = (self.frame.lines.len(), self.fresh);
        let value = self.value(receiver)?;
        let held = match self.types.head(&value.ty) {
            Type::Option(item) if self.pointers() => *item,
            _ => value.ty.clone(),
        };
        let (ty, own) = if self.holds(&held, name) {
            self.frame.lines.truncate(lines);
            self.fresh = fresh;
            (held, None)
        } else {
            let value = self.pointed(value);
            let own = self.promoted(node, value, name)?;
            (own.ty.clone(), Some(own))
        };
        let owner = self.types.name(&ty).ok_or_else(|| self.unknown(node))?;
        Ok((owner, own))
    }

    fn of_type(&mut self, node: Node<'t>, name: &str, arguments: &[Node<'t>]) -> Outcome<Value> {
        let ty = self.known(node, name)?;
        let head = self.types.head(&ty);
        let named = matches!(ty, Type::Named(..));
        match (&head, arguments) {
            (Type::Int(_), [value]) => {
                let value = self.value(*value)?;
                self.integer(node, &value)?;
                let text = format!("({}.wrap {})", self.width(&head), value.text);
                Ok(Value { text, ty })
            }
            (_, [value]) if named => {
                let value = self.value(*value)?;
                self.same(node, &value.ty, &ty)?;
                Ok(Value { ty, ..value })
            }
            (Type::Shape(_), _) => self.build(node, name, None, arguments),
            _ => Err(self.unknown(node)),
        }
    }

    fn as_receiver(&mut self, own: Value, parameter: &Type) -> Value {
        let wanted = matches!(self.types.head(parameter), Type::Option(_));
        let held = matches!(self.types.head(&own.ty), Type::Option(_));
        match (held, wanted) {
            (true, false) => self.pointed(own),
            (false, true) => Value {
                text: format!("(some {})", own.text),
                ty: Type::Option(Box::new(own.ty)),
            },
            _ => own,
        }
    }

    fn in_module(&self, form: &Form<'t>, name: &str) -> Option<Vec<Node<'t>>> {
        let path = self.syntax.text(form.part("type")?);
        let found = self.look(&["function"], &format!("{path}::{name}"));
        (self.syntax.has_modules() && !found.is_empty()).then_some(found)
    }

    pub(super) fn translated(
        &mut self,
        node: Node<'t>,
        name: &'t str,
        function: Node<'t>,
        instance: Option<Instance<'t>>,
    ) -> Outcome<Rc<Done>> {
        if self.syntax.is_later(function) {
            if !self.syntax.is_awaited(node) {
                return Err(refusal(
                    node,
                    "formal follows a future only where the code awaits it at once",
                ));
            }
            self.awaited.push(node.id());
        }
        if self.lends_answer(function) && !self.is_placed(node) {
            return Err(self.unknown(node));
        }
        let lean = self.lean_name(name, function, instance.as_ref());
        self.settled_home(function, &format!("{lean} "))?;
        if let Some(running) = self.frame.running.clone()
            && running.name == lean
        {
            if !self.recursive.contains(&lean) {
                self.recursive.push(lean);
            }
            return Ok(running);
        }
        if !self.done.iter().any(|held| held.name == lean) {
            let saved = self.reach.open.then(|| self.clone());
            let known = self.reach.size();
            if let Err(why) = self.function(name, function, instance.clone()) {
                let blamed = self.blamed.as_ref().filter(|(_, held)| *held == why);
                let narrower = self.reach.size() < DEEP
                    && blamed
                        .is_some_and(|(node, _)| !self.reach.blanks.borrow().contains_key(node));
                let grown = narrower || self.reach.size() > known;
                let Some(saved) = saved.filter(|_| !grown) else {
                    return Err(why);
                };
                self.back_to(saved);
                self.hole(name, function, instance, why)?;
            }
        }
        let done = self.done.iter().find(|held| held.name == lean);
        done.map(Rc::clone).ok_or_else(|| self.unknown(node))
    }

    pub(super) fn run(
        &mut self,
        node: Node<'t>,
        done: &Done,
        arguments: &[Node<'t>],
        values: Vec<Value>,
        lent: &[Node<'t>],
        skipped: usize,
    ) -> Outcome<Value> {
        let parameters = &done.parameters;
        let given = |at: &usize| arguments.get(*at).copied();
        let wanted: Vec<Node<'t>> = done.lent.iter().filter_map(given).collect();
        if let Some(extra) = lent.iter().find(|node| !wanted.contains(node)) {
            return Err(self.unknown(*extra));
        }
        let mut values = values;
        if done.counts {
            values.push(self.counted(node)?);
        }
        if parameters.len() != values.len() {
            return Err(self.unknown(node));
        }
        for at in done.longer.clone() {
            let list = at.checked_sub(skipped).and_then(|at| arguments.get(at));
            let list = *list.ok_or_else(|| self.unknown(node))?;
            self.extendable(node, list)?;
            self.extending.push((node.id(), list));
        }
        let mut texts = Vec::new();
        for (at, (value, ty)) in values.into_iter().zip(parameters).enumerate() {
            let argument = at.checked_sub(skipped).and_then(|at| arguments.get(at));
            let value = self.behind(argument.copied().unwrap_or(node), value, ty)?;
            let value = self.coerced(value, ty);
            self.same(node, &value.ty, ty)?;
            texts.push(value.text);
        }
        let action = format!("{} ({})", defined(&done.name), texts.join(", "));
        let answer = self.bind(&action, done.gives());
        self.give_back(node, done, arguments, &answer)
    }

    pub(super) fn call(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let link = form
            .part("receiver")
            .and_then(|held| self.outside_link(held));
        let value = self.call_here(node, form);
        if let Some(link) = link {
            self.given.remove(&link);
        }
        value
    }

    fn outside_link(&mut self, receiver: Node<'t>) -> Option<usize> {
        let receiver = self.syntax.plain(receiver);
        let id = receiver.id();
        let known = self.links.borrow().get(&id).copied();
        let form = self.syntax.form(receiver)?;
        if !self.reach.open
            || form.part("receiver").is_none()
            || known == Some(false)
            || self.given.contains_key(&id)
        {
            return None;
        }
        let saved = self.clone();
        let value = self.value(receiver);
        let outside = value.ok().filter(|value| {
            let head = self.types.head(&value.ty);
            matches!(head, Type::Outside(_) | Type::Open(_))
        });
        self.links.borrow_mut().insert(id, outside.is_some());
        let Some(value) = outside else {
            self.back_to(saved);
            return None;
        };
        self.given.insert(id, value);
        Some(id)
    }

    pub(super) fn call_here(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let saved = self.reach.open.then(|| self.clone());
        let value = match (self.call_made(node, form), saved) {
            (Err(why), Some(saved)) => {
                self.back_to(saved);
                return self.outside_call(node, form)?.ok_or(why);
            }
            (value, _) => value?,
        };
        if let Some(ty) = form.part("type")
            && self.is_applied(ty)
        {
            let ty = self.ty(ty)?;
            let same = self.types.name(&ty) == self.types.name(&value.ty);
            if !same || !self.types.unify(&value.ty, &ty) {
                return Err(self.unknown(node));
            }
        }
        Ok(value)
    }

    fn no_unread(&mut self, node: Node<'t>, receiver: Node<'t>, name: &str) -> Outcome<()> {
        if !self.unread_impl(None, name) {
            return Ok(());
        }
        let (lines, fresh) = (self.frame.lines.len(), self.fresh);
        let ty = self.value(receiver)?.ty;
        self.frame.lines.truncate(lines);
        self.fresh = fresh;
        let owner = self.types.name(&ty);
        if self.unread_impl(owner.as_deref(), name) {
            return Err(refusal(
                node,
                &format!("the code writes `{name}` for a type that formal cannot read"),
            ));
        }
        Ok(())
    }

    fn on_receiver(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        name: &'t str,
        receiver: Node<'t>,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        if let Some(value) = self.call_of_trait(node, name, receiver, arguments)? {
            return Ok(Some(value));
        }
        if let Some(value) = self.made_text(node, name, receiver, arguments)? {
            return Ok(Some(value));
        }
        if name == "collect" && self.checked() {
            return self.collected(node, form, receiver);
        }
        Ok(None)
    }

    fn call_made(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let (Some(name), Some(arguments)) = (form.part("name"), form.part("arguments")) else {
            return Err(self.unknown(node));
        };
        let name = self.reading(node, form, self.syntax.text(name));
        let mut arguments = Syntax::children(arguments);
        if form.part("type").is_none()
            && form.part("receiver").is_none()
            && let Some(Type::Function(at)) = self.find(name).map(|held| held.ty)
        {
            return self.run_closure(node, at, &arguments);
        }
        if let Some(receiver) = form.part("receiver") {
            self.no_unread(node, receiver, name)?;
        }
        if let Some(receiver) = form.part("receiver")
            && let Some(value) = self.on_receiver(node, form, name, receiver, &arguments)?
        {
            return Ok(value);
        }
        if let Some(value) = self.called(node, form, name, &arguments)? {
            if form.part("given").is_some() {
                return Err(self.unknown(node));
            }
            let Some(wanted) = form.part("wanted") else {
                return Ok(value);
            };
            let ty = self.ty(wanted)?;
            let value = self.coerced(value, &ty);
            self.same(node, &value.ty, &ty)?;
            return Ok(value);
        }
        let lent = self.inner_arguments(node, &mut arguments)?;
        let mut own = None;
        let module = self.in_module(form, name);
        let owner = if module.is_some() {
            None
        } else if let Some(ty) = form.part("type") {
            let text = self.syntax.text(ty);
            let ty = self.named_type(ty)?;
            if let Type::Shape(shape) = &ty
                && shape
                    .variants
                    .iter()
                    .any(|held| !shape.record && held.name == name)
            {
                return self.build(node, text, Some(name), &arguments);
            }
            Some(self.types.name(&ty).unwrap_or_default())
        } else if let Some(receiver) = form.part("receiver") {
            let (owner, value) = self.receiver(node, receiver, name)?;
            if value.is_none() {
                arguments.insert(0, receiver);
            }
            own = value;
            Some(owner)
        } else {
            if self.find(name).is_some() || self.frame.locals.contains(&name) {
                return Err(self.unknown(node));
            }
            if let Some((owner, case)) = self.lone_case(node, name)? {
                return self.build(node, &owner, Some(&case), &arguments);
            }
            let own_type = self.language.setting("self") == Some(name);
            if own_type && form.part("given").is_some() {
                return Err(self.unknown(node));
            }
            if own_type || self.functions(name).is_empty() && self.declares(name) {
                return self.of_type(node, name, &arguments);
            }
            None
        };
        let functions = match module {
            Some(functions) => functions,
            None => self.owned(owner.as_deref(), name),
        };
        let [function] = functions.as_slice() else {
            return Err(refusal(
                node,
                &format!("formal needs one plain function `{name}` in this file"),
            ));
        };
        let skipped = usize::from(own.is_some());
        let passed = self.passed_to(node, *function, &mut arguments, skipped)?;
        let mut values = self.values(&arguments)?;
        if let Some(own) = own {
            values.insert(0, own);
        }
        let done = self.copied_for(node, name, *function, &values, passed.functions)?;
        values.extend(passed.extras);
        if form.part("receiver").is_some() && self.pointers() {
            let own = values.remove(0);
            values.insert(0, self.as_receiver(own, &done.parameters[0]));
        }
        self.run(node, &done, &arguments, values, &lent, skipped)
    }
}
