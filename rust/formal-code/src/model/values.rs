//! How formal translates an expression: numbers, operators, casts and calls.

use tree_sitter::Node;

use super::{
    lean::Table,
    needed::LEFT_OUT,
    syntax::{
        Form,
        Syntax,
    },
    together::Together,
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
pub(super) const DEEP: usize = 60;

/// Whether Rust would warn about a variable of this name, so that it names a constant.
fn is_constant_name(name: &str) -> bool {
    let plain =
        |letter: char| letter.is_ascii_uppercase() || letter.is_ascii_digit() || letter == '_';
    name.len() > 1
        && name.starts_with(|letter: char| letter.is_ascii_uppercase())
        && name.chars().all(plain)
}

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

    /// An index is a number. When the language has one type for each index, it has that type.
    pub(super) fn indexes(&mut self, node: Node<'t>, at: &Value) -> Outcome<()> {
        if !self.checked() {
            return self.integer(node, at);
        }
        if self.can_be_range(node, at) {
            return Err(refusal(
                node,
                "formal cannot tell whether this index is a range",
            ));
        }
        self.same(node, &at.ty, &Type::Int("usize"))
    }

    /// Whether nothing tells that the index `at` of `node` is a number.
    fn can_be_range(&self, node: Node<'t>, at: &Value) -> bool {
        let open = matches!(self.types.head(&at.ty), Type::Open(_));
        open && !self.types.is_number(&at.ty) && !Self::has_size(node)
    }

    /// Whether the code needs the size of the value of `node`, which a slice does not have.
    fn has_size(node: Node<'t>) -> bool {
        let Some(above) = node.parent() else {
            return false;
        };
        match above.kind() {
            "let_declaration"
            | "arguments"
            | "return_expression"
            | "type_cast_expression"
            | "assignment_expression"
            | "compound_assignment_expr"
            | "field_initializer"
            | "array_expression"
            | "tuple_expression"
            | "unary_expression" => true,
            "binary_expression" => {
                let mark = above.child_by_field_name("operator");
                mark.is_some_and(|mark| {
                    !matches!(mark.kind(), "==" | "!=" | "<" | "<=" | ">" | ">=")
                })
            }
            _ => false,
        }
    }

    pub(super) fn index(&self, list: &str, at: &str) -> String {
        if self.language.setting("index") == Some("end") {
            format!("(if {at} < 0 then {at} + Int.ofNat (List.length {list}) else {at})")
        } else {
            at.to_string()
        }
    }

    pub(super) fn builtin(&self, node: Node<'t>, form: &Form<'t>) -> Outcome<()> {
        let word =
            matches!(form.kind, "position" | "true" | "false" | "none" | "empty").then_some(node);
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

    /// The variant of the code that `node` means where the code gives `None`, `Some`, `Ok` or `Err`
    /// a meaning of its own.
    pub(super) fn hidden(
        &self,
        node: Node<'t>,
        form: &Form<'t>,
    ) -> Outcome<Option<(String, String)>> {
        if !matches!(form.kind, "none" | "some" | "good" | "bad") {
            return Ok(None);
        }
        let named = node.child_by_field_name("function");
        let named = named.or_else(|| node.child_by_field_name("type"));
        self.lone_case(node, self.syntax.text(named.unwrap_or(node)))
    }

    pub(super) fn value(&mut self, node: Node<'t>) -> Outcome<Value> {
        let value = self.value_at(node)?;
        self.starred(node, &value.ty);
        Ok(value)
    }

    /// Remembers which type the code reads at `node`, when it writes a `*` there.
    pub(super) fn starred(&mut self, node: Node<'t>, ty: &Type) {
        let mut node = node;
        while matches!(node.kind(), "unary_expression" | "parenthesized_expression") {
            if node.kind() == "unary_expression" {
                if node.child(0).is_none_or(|sign| sign.kind() != "*") {
                    return;
                }
                let held = self.stars.entry(node.id()).or_default();
                held.push(ty.clone());
            }
            let Some(inner) = node.named_child(0) else {
                return;
            };
            node = inner;
        }
    }

    fn value_at(&mut self, node: Node<'t>) -> Outcome<Value> {
        if self.giving != Some(self.syntax.plain(node).id())
            && let Some((value, place)) = self.given_place(node)?
        {
            self.kept.insert(self.syntax.plain(node).id(), place);
            return Ok(value);
        }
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
        let mut saved = self.clone();
        saved.hopeless = Together::default();
        self.own_value(node).or_else(|why| {
            self.back_to(saved);
            let found = self.outside_value(node).ok().flatten().ok_or(why);
            if let Err(why) = &found {
                self.blamed_on(node, why);
                self.hopeless.insert(place, why.clone());
            }
            found
        })
    }

    fn negated(&mut self, node: Node<'t>, form: &Form<'t>, value: &Value) -> Outcome<Value> {
        if let Some(value) = self.own_sign(node, form.kind, value)? {
            return Ok(value);
        }
        if self.reach.open && matches!(self.types.head(&value.ty), Type::Open(_)) {
            if !self.is_truth(node) {
                let owner = self.outer_owner(node, value)?;
                let owner = owner.ok_or_else(|| self.unknown(node))?;
                return self.asked(
                    node,
                    format!("{owner}::not"),
                    std::slice::from_ref(value),
                    None,
                    true,
                );
            }
            self.types.unify(&value.ty, &Type::Bool);
        }
        if self.language.setting("flip") == Some(form.kind)
            && self.types.head(&value.ty) != Type::Bool
        {
            return self.flip(node, value);
        }
        self.same(node, &value.ty, &Type::Bool)?;
        Ok(Value {
            text: format!("(!{})", value.text),
            ty: Type::Bool,
        })
    }

    /// Whether the code around `node` takes only a truth there.
    fn is_truth(&self, node: Node<'t>) -> bool {
        const TESTS: [&str; 7] = [
            "all",
            "any",
            "filter",
            "is_some_and",
            "map_or",
            "position",
            "retain",
        ];
        let Some(above) = node.parent() else {
            return false;
        };
        let part = |name: &str| above.child_by_field_name(name);
        match above.kind() {
            "parenthesized_expression" => self.is_truth(above),
            "binary_expression" => {
                let mark = part("operator").map(|mark| self.syntax.text(mark));
                matches!(mark, Some("&&" | "||"))
            }
            "if_expression" | "while_expression" => part("condition") == Some(node),
            "let_chain" | "match_pattern" => true,
            "unary_expression" => self.syntax.text(above).starts_with('!') && self.is_truth(above),
            "let_declaration" => part("type").is_some_and(|ty| self.syntax.text(ty) == "bool"),
            "return_expression" => self.types.head(&self.frame.result) == Type::Bool,
            "closure_expression" => {
                let call = above.parent().and_then(|given| given.parent());
                let method = call.and_then(|call| call.child_by_field_name("function"));
                let name = method.and_then(|method| method.child_by_field_name("field"));
                name.is_some_and(|name| TESTS.contains(&self.syntax.text(name)))
            }
            "block" => {
                let last = Syntax::children(above).last() == Some(&node);
                let function = above.parent().map(|held| held.kind());
                last && match function {
                    Some("function_item") => self.types.head(&self.frame.result) == Type::Bool,
                    Some("closure_expression") => above.parent().is_some_and(|held| {
                        held.child_by_field_name("body") == Some(above) && self.is_truth(above)
                    }),
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// The answer of an operator. An operator that the code does not hold takes the sides that
    /// are already translated, because a second translation doubles the time at each level.
    fn with_sides(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        operator: &str,
        sides: [Node<'t>; 2],
    ) -> Outcome<Value> {
        let values = self.values(&sides)?;
        let saved = self.reach.open.then(|| self.clone());
        self.operated(node, form, operator, &values).or_else(|why| {
            let Some(saved) = saved else {
                return Err(why);
            };
            self.back_to(saved);
            let found = self.outside_operator(node, form, &values);
            found.ok().flatten().ok_or(why)
        })
    }

    fn operated(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        operator: &str,
        values: &[Value],
    ) -> Outcome<Value> {
        if let Some(value) = self.own_operator(node, form, values)? {
            return Ok(value);
        }
        if values
            .iter()
            .all(|value| self.answered(&value.ty).is_some())
        {
            return Err(self.unknown(node));
        }
        let overflow = self.overflows(node, form);
        self.operate(node, operator, overflow, &values[0], &values[1])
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
        if let Some((owner, case)) = self.hidden(node, form)? {
            let given: Vec<Node<'t>> = form.part("value").into_iter().collect();
            return self.build(node, &owner, Some(&case), &given);
        }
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
            "none" => {
                let item = form.part("item");
                let Some(item) = item.filter(|item| self.syntax.text(*item) != "_") else {
                    return Ok(Value {
                        text: "none".to_string(),
                        ty: Type::Option(Box::new(self.types.open())),
                    });
                };
                let ty = Type::Option(Box::new(self.ty(item)?));
                Ok(Value {
                    text: format!("(none : {})", self.lean_type(&ty)),
                    ty,
                })
            }
            "some" => {
                let inner = self.value(part("value")?)?;
                let own = self.told(form.part("type"))?;
                let inner = self.coerced(inner, &own);
                self.same(node, &inner.ty, &own)?;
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
                    if form.setting("last") == Some("in") {
                        return Err(self.unknown(node));
                    }
                    return self.kept_range(node, from, to);
                }
                let (text, ty) = self.range(node, form, form.part("from"), part("to")?)?;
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
                self.negated(node, form, &value)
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
                self.with_sides(node, form, operator, [left, right])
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
                if let Some(value) = self.outside_index(node, &values[0], &values[1], "index")? {
                    return Ok(value);
                }
                let item = self.types.open();
                let head = self.types.head(&values[0].ty);
                let listed = matches!(head, Type::List(_));
                if self.reach.open && listed && self.can_be_range(node, &values[1]) {
                    let list = form.part("value").map_or("", |list| self.syntax.text(list));
                    let whole = format!("{list}::index");
                    return self.asked(node, whole, &values, None, true);
                }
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
                self.indexes(node, &values[1])?;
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
            "empty" => Ok(unit()),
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
                if let Some(value) = self.constant_of_type(node, owner, self.syntax.text(name))? {
                    return Ok(value);
                }
                if let Some(path) = self.record_in(ty, self.syntax.text(name)) {
                    return self.build(node, &path, None, &[]);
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

    pub(super) fn is_global(&self, name: &str) -> bool {
        self.reach.open
            && self.find(name).is_none()
            && !self.frame.locals.contains(&name)
            && self.look(&["global"], name).len() == 1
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
        if self.is_global(name) {
            let ty = self.look(&["global"], name)[0].child_by_field_name("type");
            let ty = ty.map(|ty| self.ty(ty)).transpose()?;
            return self.asked(node, self.whole_path(name), &[], ty, false);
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
        let missing = || {
            let what = format!("formal does not know what `{name}` holds here");
            refusal(node, &what)
        };
        match found.as_slice() {
            [constant] => self.constant_or_unknown(node, name, *constant),
            [] if self.reach.open && self.checked() && is_constant_name(name) => {
                let whole = self.whole_path(name);
                self.asked(node, whole, &[], None, false)
            }
            _ => Err(missing()),
        }
    }

    /// What a constant holds. When formal cannot read that, it is an unknown value of its type.
    fn constant_or_unknown(
        &mut self,
        node: Node<'t>,
        name: &str,
        constant: Node<'t>,
    ) -> Outcome<Value> {
        let before = self.reach.open.then(|| (self.clone(), self.reach.size()));
        let (why, before, known) = match (self.constant_value(node, name, constant), before) {
            (Err(why), Some((before, known))) => (why, before, known),
            (value, _) => return value,
        };
        let is_left_out = why.what.contains(LEFT_OUT);
        if is_left_out || self.reach.size() != known || !self.checked() {
            return Err(why);
        }
        self.back_to(before);
        let ty = constant.child_by_field_name("type");
        let ty = ty.map(|ty| self.ty(ty)).transpose()?;
        let whole = self.whole_path(name);
        self.asked(node, whole, &[], ty, false)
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

    pub(super) fn constant_value(
        &mut self,
        node: Node<'t>,
        name: &str,
        constant: Node<'t>,
    ) -> Outcome<Value> {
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
        let changed = self.frame.changed.len();
        let held = form.part("value").ok_or_else(|| self.unknown(node))?;
        self.frame.changed.extend(self.changes_in(held));
        let value = self.value(held);
        self.frame.changed.truncate(changed);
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

    pub(super) fn fitted(&mut self, overflow: &str, raw: &str, ty: &Type) -> Value {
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
}
