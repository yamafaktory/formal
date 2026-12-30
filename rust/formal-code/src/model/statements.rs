//! How formal translates a statement: a block, a variable, a branch and a loop.

use tree_sitter::Node;

use super::{
    lean::escaped,
    lists::Change,
    places::Place,
    syntax::{
        Form,
        Syntax,
    },
    translate::{
        Held,
        Outcome,
        Translator,
        Value,
        Way,
        never,
        refusal,
        unit,
    },
    types::{
        Type,
        Units,
    },
};

impl<'s, 't> Translator<'s, 't> {
    fn block(&mut self, node: Node<'t>, wanted: bool) -> Outcome<Option<Value>> {
        let kept = self.frame.scope.len();
        let value = self.inside(node, wanted)?;
        self.end_scope(kept);
        Ok(value)
    }

    pub(super) fn body(&mut self, node: Node<'t>) -> Outcome<Option<Value>> {
        let tail =
            self.language.setting("tail") == Some("value") && self.frame.result != Type::Unit;
        self.block(node, tail)
    }

    pub(super) fn inside(&mut self, node: Node<'t>, wanted: bool) -> Outcome<Option<Value>> {
        let node = self.syntax.plain(node);
        match self.syntax.form(node) {
            Some(form) if form.kind == "block" => self.statements(node, wanted),
            None if node.kind() != "macro_invocation" => Err(self.unknown(node)),
            _ => self.last(node, wanted),
        }
    }

    /// The answer of the body of a closure. A body that ends in `;` or in a `for` answers nothing, and
    /// so does an empty one.
    pub(super) fn body_answer(&mut self, body: Node<'t>) -> Outcome<Option<Value>> {
        let block = self.syntax.plain(body);
        let last = Syntax::children(block).last().copied();
        let empty = last.is_none_or(|last| {
            let text = self.syntax.text(last);
            let statement = last.kind() == "expression_statement" && text.trim_end().ends_with(';');
            statement
                || ["for_expression", "let_declaration", "while_expression"].contains(&last.kind())
        });
        if block.kind() != "block" || !empty {
            return self.inside(body, true);
        }
        Ok(Some(self.inside(body, false)?.unwrap_or_else(unit)))
    }

    pub(super) fn statements(&mut self, node: Node<'t>, wanted: bool) -> Outcome<Option<Value>> {
        let mut children = Syntax::children(node);
        children.retain(|child| child.kind() != "label");
        let asked = self.is_asked_body(node);
        for (at, child) in children.iter().enumerate() {
            if asked && self.starts_rest(at, &children[at..])? {
                return Ok(Some(never()));
            }
            if at + 1 == children.len() {
                return self.last(*child, wanted);
            }
            if self.last(*child, false)?.is_some() {
                return Ok(Some(never()));
            }
        }
        Ok(None)
    }

    pub(super) fn last(&mut self, node: Node<'t>, wanted: bool) -> Outcome<Option<Value>> {
        let node = self.syntax.plain(node);
        if !self.reach.open {
            return self.own_last(node, wanted);
        }
        if let Err(why) = self.refresh(node) {
            self.blamed_on(node, &why);
            return Err(why);
        }
        let blank = self.reach.blanks.borrow().get(&node.id()).cloned();
        if let Some(why) = blank
            && !self.reach.hopeless.borrow().contains(&node.id())
        {
            return self.left_blank(node, &why, wanted);
        }
        let found = self.last_here(node, wanted);
        if let Err(why) = &found {
            self.blamed_on(node, why);
        }
        found
    }

    fn last_here(&mut self, node: Node<'t>, wanted: bool) -> Outcome<Option<Value>> {
        let form = self.syntax.form(node);
        let known = form.is_some_and(|form| !matches!(form.kind, "update" | "assign"));
        if wanted && form.is_none() {
            return self.value(node).map(Some);
        }
        if wanted || known {
            return self.own_last(node, wanted);
        }
        let saved = self.clone();
        self.own_last(node, wanted).or_else(|why| {
            self.back_to(saved);
            match self.outside_step(node) {
                Ok(true) => Ok(None),
                _ => Err(why),
            }
        })
    }

    fn own_last(&mut self, node: Node<'t>, wanted: bool) -> Outcome<Option<Value>> {
        let Some(form) = self.syntax.form(node) else {
            let language = self.syntax.language;
            if language.harmless(node.kind(), self.syntax.text(node)) {
                return Ok(None);
            }
            return Err(self.unknown(node));
        };
        match form.kind {
            "skip" | "constant" | "function" | "uses" | "record" | "choice" | "alias"
            | "global" | "unlike" | "owner" => Ok(None),
            "block" => self.block(node, wanted),
            "let" => self.declare(node, form).map(|()| None),
            "assign" => self.assign(node, form).map(|()| None),
            "update" => match self.own_method(node)? {
                Some(value) => Ok(wanted.then_some(value)),
                None if self.own_update(node, form)? => Ok(None),
                None => self.update_inside(node, form).map(|()| None),
            },
            "discard" => {
                let value = form.part("value").ok_or_else(|| self.unknown(node))?;
                self.last(value, false)
            }
            "if" => self.branch(node, form, wanted),
            "match" => self.matched(node, form, wanted),
            "each" => self.each(node, form).map(|()| None),
            "forever" => self.forever(node, form),
            "once" => self.once(node, form, wanted),
            "return" => {
                let result = self.frame.result.clone();
                let value = match form.part("value") {
                    Some(value) => self.expected(value, &result)?,
                    None if self.frame.results.is_empty() => unit(),
                    None => {
                        let mut texts = Vec::new();
                        for name in self.frame.results.clone() {
                            texts.push(self.variable(node, name)?.text);
                        }
                        let text = match texts.as_slice() {
                            [only] => only.clone(),
                            _ => format!("({})", texts.join(", ")),
                        };
                        let ty = result.clone();
                        Value { text, ty }
                    }
                };
                self.same(node, &value.ty, &result)?;
                self.answer(node, &value.text)?;
                Ok(Some(never()))
            }
            "check" => {
                self.builtin(node, form)?;
                let test = match (
                    form.part("condition"),
                    form.part("left"),
                    form.part("right"),
                ) {
                    (Some(condition), ..) => self.value(condition)?,
                    (_, Some(left), Some(right)) => {
                        let values = self.values(&[left, right])?;
                        let operator = form.setting("operator").unwrap_or("equal");
                        self.operate(node, operator, "none", &values[0], &values[1])?
                    }
                    _ => return Err(self.unknown(node)),
                };
                self.same(node, &test.ty, &Type::Bool)?;
                self.line(format!("if (!{}) then", test.text));
                self.frame.depth += 1;
                self.line("none".to_string());
                self.frame.depth -= 1;
                Ok(None)
            }
            "stop" => {
                self.builtin(node, form)?;
                self.line("none".to_string());
                Ok(Some(never()))
            }
            "break" | "continue"
                if self.frame.loops > 0 && !(self.frame.switched && form.kind == "break") =>
            {
                self.jump(node, form)
            }
            _ => {
                let value = self.value(node)?;
                if value.ty == Type::Never {
                    self.line("none".to_string());
                    return Ok(Some(never()));
                }
                Ok(wanted.then_some(value))
            }
        }
    }

    /// Changes a place, or the value inside it that the `DerefMut` of the code gives.
    fn update_inside(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<()> {
        let place = form.part("name").or(form.part("place"));
        let place = place.filter(|_| form.part("operator").is_none());
        let Some(place) = place.filter(|_| self.redefines("DerefMut", "deref_mut")) else {
            return self.update(node, form);
        };
        let before = self.clone();
        let inner = self
            .place(place)
            .and_then(|held| self.through_own(node, held, ["DerefMut", "deref_mut"], None));
        let Some(inner) = inner? else {
            self.back_to(before);
            return self.update(node, form);
        };
        let id = self.syntax.plain(place).id();
        self.given.insert(id, inner.value.clone());
        self.given_at.insert(id, inner);
        let done = self.update(node, form);
        self.given.remove(&id);
        self.given_at.remove(&id);
        done
    }

    /// The type that a `&mut` points at, or the type itself.
    fn behind_mut(ty: Node<'t>) -> Node<'t> {
        let inner = ty.child_by_field_name("type");
        let inner =
            inner.filter(|_| ty.kind() == "reference_type" && Self::is_mutable_reference(ty));
        inner.unwrap_or(ty)
    }

    fn declare(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<()> {
        if let (Some(name), Some(value)) = (form.part("name"), form.part("value"))
            && self
                .syntax
                .form(value)
                .is_some_and(|form| form.kind == "closure")
        {
            let typed = form.part("type").is_some();
            return self.name_closure(node, self.syntax.text(name), value, typed);
        }
        if form.setting("is") == Some("later") {
            let name = form.part("name").ok_or_else(|| self.unknown(node))?;
            let name = self.syntax.text(name);
            let ty = match form.part("type") {
                Some(ty) => self.ty(ty)?,
                None => self.types.open(),
            };
            let text = "default".to_string();
            self.introduce(name, &Value { text, ty });
            self.loosen(name);
            return Ok(());
        }
        let wanted = form.part("type").map(Self::behind_mut);
        if let (true, Some(value), Some(ty)) = (self.reach.open, form.part("value"), wanted) {
            let ty = self.ty(ty)?;
            self.heads_for(value, &ty);
        }
        let value = match (form.part("value"), form.part("type")) {
            (Some(value), _) if form.part("pattern").is_some() => self.split_value(value)?,
            (Some(value), _) => self.pointed_value(value)?,
            (None, Some(ty)) if self.language.setting("missing") == Some("zero") => {
                let ty = self.ty(ty)?;
                let text = ty.zero().ok_or_else(|| self.unknown(node))?;
                Value { text, ty }
            }
            _ => return Err(self.unknown(node)),
        };
        let mut value = value;
        if let Some(ty) = wanted
            .filter(|_| form.part("value").is_some())
            .or(form.part("type"))
        {
            let ty = self.ty(ty)?;
            value = self.coerced(value, &ty);
            self.same(node, &value.ty, &ty)?;
        } else if form.part("value").is_some_and(|value| self.is_rune(value)) {
            self.same(node, &value.ty, &Type::Int("i32"))?;
        }
        match (form.part("name"), form.part("pattern")) {
            (Some(name), None) => {
                self.introduce(self.syntax.text(name), &value);
                if form.part("changes").is_some() {
                    if form.part("value").is_some_and(|value| self.aliases(value)) {
                        return Err(self.unknown(node));
                    }
                    self.loosen(self.syntax.text(name));
                }
                self.guards_from(node);
                Ok(())
            }
            (None, Some(pattern)) => {
                let names = self.mutable(pattern);
                if !names.is_empty() && form.part("value").is_some_and(|value| self.aliases(value))
                {
                    return Err(self.unknown(node));
                }
                self.unpack(node, pattern, value, form.part("else"))?;
                for name in names {
                    self.loosen(name);
                }
                Ok(())
            }
            _ => Err(self.unknown(node)),
        }
    }

    pub(super) fn introduce(&mut self, name: &'t str, value: &Value) {
        let ty = self.lean_type(&value.ty);
        let points = self.reference_of(&value.text);
        let refers = self.refers(&value.ty);
        let word = if points.is_some() || refers || self.frame.changed.contains(&name) {
            "let mut"
        } else {
            "let"
        };
        let hides = self.frame.covered.contains(&escaped(name));
        let hides = hides || self.hides_variable(&escaped(name));
        let text = if hides || self.frame.scope.iter().any(|held| held.name == name) {
            self.fresh += 1;
            let plain = escaped(if name == "v" { "v_" } else { name });
            match plain.strip_suffix('»') {
                Some(inner) => format!("{inner}'{}»", self.fresh),
                None => format!("{plain}'{}", self.fresh),
            }
        } else {
            escaped(name)
        };
        self.line(format!("{word} {text} : {ty} := {}", value.text));
        let fixed = self.checked() && points.is_none() && !refers && !self.is_given(&value.text);
        self.point(&text, points);
        self.frame.scope.push(Held {
            name,
            ty: value.ty.clone(),
            text,
            fixed,
        });
    }

    /// Whether a block that ended before this line left a variable `text` that can change. Lean allows
    /// no second one of that name.
    fn hides_variable(&self, text: &str) -> bool {
        let start = format!("let mut {text} ");
        let mut least = self.frame.depth;
        self.frame.lines.iter().rev().any(|(depth, line)| {
            least = least.min(*depth);
            *depth == least && line.starts_with(&start)
        })
    }

    pub(super) fn loosen(&mut self, name: &str) {
        let mut held = self.frame.scope.iter_mut().rev();
        if let Some(held) = held.find(|held| held.name == name) {
            held.fixed = false;
        }
    }

    /// Whether `form` writes a variable of the whole program. Any code can read or write it, so the
    /// write is a step of unknown code, and so is each read.
    fn writes_global(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<bool> {
        let Some(name) = form.part("name").map(|name| self.syntax.text(name)) else {
            return Ok(false);
        };
        if !self.is_global(name) {
            return Ok(false);
        }
        let value = form.part("value").ok_or_else(|| self.unknown(node))?;
        let value = self.value(value)?;
        let operator = form.part("operator");
        let operator = operator.map_or("=", |operator| self.syntax.text(operator));
        let whole = match operator {
            "=" => format!("set {}", self.whole_path(name)),
            _ => format!("update {} {operator}", self.whole_path(name)),
        };
        self.asked(node, whole, &[value], Some(Type::Unit), operator != "=")?;
        Ok(true)
    }

    fn assign(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<()> {
        if self.writes_global(node, form)? {
            return Ok(());
        }
        let value = self.value(form.part("value").ok_or_else(|| self.unknown(node))?)?;
        if let Some(ty) = form.part("type") {
            let ty = self.ty(ty)?;
            self.same(node, &value.ty, &ty)?;
        }
        if let Some(place) = form.part("place") {
            let through = self.syntax.text(node).starts_with('*');
            let at = self.frame.lines.len();
            let place = self.place(place)?;
            let value = self.kept_over(value, at);
            if through && matches!(self.types.head(&place.value.ty), Type::Outside(_)) {
                return Err(self.unknown(node));
            }
            self.changeable(node, place.name)?;
            let value = self.coerced(value, &place.value.ty);
            self.same(node, &value.ty, &place.value.ty)?;
            if place.in_list() {
                self.owes(node, place.name, Change::Items);
            }
            self.replaces(node, &place.value.ty);
            let root = self.variable(node, place.name)?;
            self.store_in(&place, &root.text, &value.text);
            return Ok(());
        }
        match (form.part("name"), form.part("pattern")) {
            (Some(name), None) => {
                let name = self.syntax.text(name);
                let from = form.part("value").filter(|_| self.checked());
                let second = !self.syntax.text(node).starts_with('*')
                    && (self.is_pointer(name)
                        || from.is_some_and(|from| self.makes_second(from, &value.ty))
                            && !self.is_given(&value.text));
                if second {
                    return Err(self.unknown(node));
                }
                self.set(node, name, &value)
            }
            (None, Some(pattern)) => {
                let value = self.fixed(&value);
                let mut found = Vec::new();
                if self.pattern(pattern, &value, &mut found)?.is_some() {
                    return Err(self.unknown(node));
                }
                found
                    .into_iter()
                    .try_for_each(|(name, value)| self.set(node, name, &value))
            }
            _ => Err(self.unknown(node)),
        }
    }

    /// Gives the variable of a loop its next value. A language whose functions are one scope keeps
    /// it after the loop.
    pub(super) fn bring(&mut self, node: Node<'t>, name: &'t str, value: &Value) -> Outcome<()> {
        if self.hoists() && self.find(name).is_some() {
            return self.set(node, name, value);
        }
        self.introduce(name, value);
        Ok(())
    }

    fn set(&mut self, node: Node<'t>, name: &'t str, value: &Value) -> Outcome<()> {
        if name == "_" && !self.hoists() {
            return Ok(());
        }
        if self.hoists() && self.find(name).is_none() {
            self.introduce(name, value);
            return Ok(());
        }
        self.changeable(node, name)?;
        let held = self.variable(node, name)?;
        let value = self.coerced(value.clone(), &held.ty);
        self.same(node, &value.ty, &held.ty)?;
        self.replaces(node, &held.ty);
        self.store(&held.text, &value.text);
        Ok(())
    }

    /// Whether an update runs its right side before it reads the place, as Rust does when the place
    /// holds a number or a truth value.
    fn reads_late(&mut self, place: Node<'t>) -> Outcome<bool> {
        if !self.checked() {
            return Ok(false);
        }
        let saved = self.clone();
        let ty = self.place(place).map(|place| place.value.ty);
        let head = ty.map(|ty| self.types.head(&ty));
        self.back_to(saved);
        Ok(matches!(
            head?,
            Type::Int(_) | Type::Bool | Type::Open(_) | Type::Outside(_)
        ))
    }

    fn update(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<()> {
        if self.writes_global(node, form)? {
            return Ok(());
        }
        let place = form.part("name").or(form.part("place"));
        let place = place.ok_or_else(|| self.unknown(node))?;
        let early = match form.part("value") {
            Some(value) if self.points(place) => {
                let value = self.value(value)?;
                Some(self.fixed(&value))
            }
            Some(value) if self.reads_late(place)? => Some(self.value(value)?),
            _ => None,
        };
        let at = self.frame.lines.len();
        let place = self.place(place)?;
        let early = early.map(|early| self.kept_over(early, at));
        self.changeable(node, place.name)?;
        let left = place.value.clone();
        let list = matches!(self.types.head(&left.ty), Type::List(_));
        if list && place.in_list() && self.language.setting("lists").is_some() {
            return Err(refusal(
                node,
                "another name can hold the list that this line changes",
            ));
        }
        if list || place.in_list() {
            self.owes(node, place.name, Change::Items);
        }
        let right = match form.part("value") {
            _ if let Some(early) = early => early,
            Some(value) => self.value(value)?,
            None => Value {
                text: form.setting("value").unwrap_or("1").to_string(),
                ty: self.types.number(),
            },
        };
        let operator = match form.part("operator") {
            Some(operator) => {
                self.meaning(node, self.syntax.text(operator).trim_end_matches('='))?
            }
            None => form.setting("operator").ok_or_else(|| self.unknown(node))?,
        };
        let value = match self.outside_update(node, form, &left, &right)? {
            Some(value) => value,
            None => self.operate(node, operator, self.overflow(form), &left, &right)?,
        };
        self.same(node, &value.ty, &left.ty)?;
        let root = self.variable(node, place.name)?;
        self.store_in(&place, &root.text, &value.text);
        Ok(())
    }

    fn branch(&mut self, node: Node<'t>, form: &Form<'t>, wanted: bool) -> Outcome<Option<Value>> {
        let (Some(condition), Some(then)) = (form.part("condition"), form.part("then")) else {
            return Err(self.unknown(node));
        };
        let others: Vec<Node<'t>> = form.all("else").collect();
        if wanted && others.is_empty() && self.checked() {
            self.branch(node, form, false)?;
            return Ok(Some(unit()));
        }
        if !wanted && self.hoists() {
            self.hoist(then, &others);
        }
        let kept = self.frame.scope.len();
        if let Some(first) = form.part("first") {
            self.last(first, false)?;
        }
        let value = self.choose(node, condition, then, &others, wanted)?;
        self.end_scope(kept);
        Ok(value)
    }

    fn hoist(&mut self, then: Node<'t>, others: &[Node<'t>]) {
        let ends = |node: &Node<'t>| {
            self.syntax
                .form(self.syntax.plain(*node))
                .map(|form| form.kind)
        };
        let Some(last) = others.last() else { return };
        if ends(last) == Some("elif") {
            return;
        }
        let sets = |node: Node<'t>| {
            let node = match self.syntax.form(self.syntax.plain(node)) {
                Some(form) if form.kind == "elif" => form.part("then").unwrap_or(node),
                _ => node,
            };
            let mut names = Vec::new();
            let mut stops = false;
            for child in Syntax::children(self.syntax.plain(node)) {
                let child = self.syntax.plain(child);
                match self.syntax.form(child) {
                    Some(form) if form.kind == "assign" => names.extend(self.assigned(form)),
                    Some(form) => stops |= matches!(form.kind, "return" | "stop"),
                    None => {}
                }
            }
            (!stops).then_some(names)
        };
        let mut all: Option<Vec<&'t str>> = None;
        for names in std::iter::once(then)
            .chain(others.iter().copied())
            .filter_map(sets)
        {
            all = Some(match all {
                None => names,
                Some(held) => held
                    .into_iter()
                    .filter(|name| names.contains(name))
                    .collect(),
            });
        }
        for name in all.unwrap_or_default() {
            if self.find(name).is_none() {
                let value = Value {
                    text: "default".to_string(),
                    ty: self.types.open(),
                };
                self.introduce(name, &value);
            }
        }
    }

    fn choose(
        &mut self,
        node: Node<'t>,
        condition: Node<'t>,
        then: Node<'t>,
        others: &[Node<'t>],
        wanted: bool,
    ) -> Outcome<Option<Value>> {
        let mut steps = self.steps(condition)?;
        let test = self.test(&mut steps)?.unwrap_or_else(|| "true".to_string());
        let mut first = |own: &mut Self| own.after(&steps, Some(then), wanted);
        let Some((next, rest)) = others.split_first() else {
            return self.fork(node, &test, &mut first, None, wanted);
        };
        let plain = self.syntax.plain(*next);
        let mut second = |own: &mut Self| match own.syntax.form(plain) {
            Some(form) if form.kind == "elif" => {
                let (Some(condition), Some(then)) = (form.part("condition"), form.part("then"))
                else {
                    return Err(own.unknown(plain));
                };
                own.choose(plain, condition, then, rest, wanted)
            }
            _ => own.block(*next, wanted),
        };
        self.fork(node, &test, &mut first, Some(&mut second), wanted)
    }

    pub(super) fn fork(
        &mut self,
        node: Node<'t>,
        test: &str,
        first: Way<'_, 's, 't>,
        second: Option<Way<'_, 's, 't>>,
        wanted: bool,
    ) -> Outcome<Option<Value>> {
        let head = self.frame.lines.len();
        self.line(format!("if {test} then"));
        self.frame.depth += 1;
        let first = first(self)?;
        self.close(first.as_ref(), wanted);
        self.frame.depth -= 1;
        let second = if let Some(second) = second {
            self.line("else".to_string());
            self.frame.depth += 1;
            let second = second(self)?;
            self.close(second.as_ref(), wanted);
            self.frame.depth -= 1;
            second
        } else {
            None
        };
        let stops = |value: &Option<Value>| matches!(value, Some(value) if value.ty == Type::Never);
        if stops(&first) && stops(&second) {
            return Ok(Some(never()));
        }
        if !wanted {
            return Ok(None);
        }
        let (Some(first), Some(second)) = (first, second) else {
            return Err(refusal(node, "a branch here has no value"));
        };
        self.same(node, &first.ty, &second.ty)?;
        let name = self.fresh();
        let ty = if first.ty == Type::Never {
            second.ty
        } else {
            first.ty
        };
        let own = self.lean_type(&ty);
        self.frame.lines[head].1 = format!("let {name} : {own} ← if {test} then");
        Ok(Some(Value { text: name, ty }))
    }

    pub(super) fn close(&mut self, value: Option<&Value>, wanted: bool) {
        match value {
            Some(value) if value.ty == Type::Never => {}
            Some(value) if wanted => self.line(format!("pure {}", value.text)),
            _ => self.line("pure ()".to_string()),
        }
    }

    fn each(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<()> {
        if let Some(value) = form.part("value")
            && let Some(own) = self.own_iterator(value)?
        {
            return self.each_own(node, form, own);
        }
        self.each_listed(node, form)
    }

    fn each_listed(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<()> {
        let Some(body) = form.part("body") else {
            return Err(self.unknown(node));
        };
        let pattern = form.part("pattern");
        let name = match form.part("name") {
            Some(name) => self.syntax.text(name),
            None if pattern.is_some() => "_",
            None => return Err(self.unknown(node)),
        };
        let index = form.part("index").map(|index| self.syntax.text(index));
        self.builtin(node, form)?;
        let drained = self.drained(form)?;
        let walked = if drained.is_some() {
            None
        } else {
            self.walked(form)?
        };
        let (items, ty) = match (form.part("from"), form.part("to"), form.part("value")) {
            _ if let Some(place) = &drained => match self.types.head(&place.value.ty) {
                Type::List(item) => (place.value.text.clone(), *item),
                _ => return Err(self.unknown(node)),
            },
            _ if let Some(walked) = &walked => (walked.places.clone(), walked.ty.clone()),
            (from, Some(to), _) => {
                self.steady(node, name, to, body)?;
                self.range(node, form, from, to)?
            }
            (_, _, Some(value)) => {
                let value = self.syntax.plain(value);
                match self.syntax.form(value) {
                    Some(range) if range.kind == "range" => {
                        self.builtin(value, range)?;
                        let to = range.part("to").ok_or_else(|| self.unknown(value))?;
                        self.range(value, range, range.part("from"), to)?
                    }
                    _ => {
                        let list = match self.lent_items(value)? {
                            Some(list) => list,
                            None => self.value(value)?,
                        };
                        let list = self.outside_items(value, list)?;
                        self.items(value, form, &list)?
                    }
                }
            }
            _ => return Err(self.unknown(node)),
        };
        self.fresh += 1;
        let mut held = format!("v'{}", self.fresh);
        self.enter(node, form, body)?;
        self.line(format!("for {held} in {items} do"));
        self.frame.depth += 1;
        if let Some(place) = drained {
            let place = self.renewed(node, place)?;
            let root = self.variable(node, place.name)?.text;
            let rest = format!("(List.tail {})", place.value.text);
            self.store_in(&place, &root, &rest);
        }
        if let Some(walked) = walked {
            held = self.item_walked(node, walked, &held)?;
        }
        let switched = std::mem::take(&mut self.frame.switched);
        let kept = self.frame.scope.len();
        let index = index.or((form.setting("over") == Some("index")).then_some("_"));
        if let Some(index) = index {
            let at = Value {
                text: format!("{held}.1"),
                ty: Type::Int(self.language.setting("position").unwrap_or(self.integer)),
            };
            let item = Value {
                text: format!("{held}.2"),
                ty,
            };
            if form.setting("over") == Some("index") {
                self.bring(node, name, &at)?;
            } else {
                for (name, value) in [(index, at), (name, item)] {
                    if name != "_" {
                        self.bring(node, name, &value)?;
                    }
                }
            }
        } else if let Some(pattern) = pattern {
            if !self.mutable(pattern).is_empty() {
                return Err(self.unknown(pattern));
            }
            self.unpack(node, pattern, Value { text: held, ty }, None)?;
        } else if name != "_" {
            self.bring(node, name, &Value { text: held, ty })?;
        }
        let value = self.inside(body, false)?;
        self.end_scope(kept);
        self.close(value.as_ref(), false);
        self.frame.switched = switched;
        self.frame.depth -= 1;
        self.leave(body);
        Ok(())
    }

    /// The lent iterator that a loop takes its items from.
    fn drained(&mut self, form: &Form<'t>) -> Outcome<Option<Place<'t>>> {
        let Some(value) = form.part("value").filter(|_| self.checked()) else {
            return Ok(None);
        };
        let value = self.syntax.plain(value);
        let inner = self.syntax.form(value).filter(|form| form.kind == "lent");
        let inner = inner.and_then(|form| form.part("value"));
        let held = self.held_by(inner.unwrap_or(value));
        let lent = inner.is_some_and(|_| self.can_write(value)) || held.lent;
        if !lent || held.turns == Some(false) {
            return Ok(None);
        }
        let place = self.place(inner.unwrap_or(value))?;
        if held.turns.is_none() || form.part("index").is_some() {
            return match self.types.head(&place.value.ty) {
                Type::List(_) => Err(refusal(
                    value,
                    "formal does not follow an iterator that a call moves forward",
                )),
                _ => Ok(None),
            };
        }
        self.changeable(value, place.name)?;
        Ok(Some(place))
    }

    fn items(&mut self, node: Node<'t>, form: &Form<'t>, list: &Value) -> Outcome<(String, Type)> {
        let list = &self.unrolled(list.clone());
        let plain = list;
        if form.setting("over") == Some("index")
            && matches!(self.types.head(&list.ty), Type::Int(_) | Type::Open(_))
        {
            if form.setting("numbers").is_none() {
                return Err(self.unknown(node));
            }
            self.same(node, &list.ty, &Type::Int(self.integer))?;
            let text = format!("((Lang.range 0 {}).map fun n => (n, ()))", list.text);
            return Ok((text, Type::Unit));
        }
        let pairs = form.part("index").is_some() || form.setting("over") == Some("index");
        if self.types.head(&list.ty) == Type::Text(Units::Bytes) && pairs {
            return Ok((format!("(Lang.runes {})", list.text), Type::Int("i32")));
        }
        let entries = self.in_turn(node, list)?;
        let list = entries.or_else(|| self.letters(list));
        let list = list.unwrap_or_else(|| plain.clone());
        let item = self.types.open();
        self.same(node, &list.ty, &Type::List(Box::new(item.clone())))?;
        let text = if pairs {
            format!("(Lang.numbered {})", list.text)
        } else {
            list.text
        };
        Ok((text, item))
    }

    fn steady(&self, node: Node<'t>, name: &'t str, to: Node<'t>, body: Node<'t>) -> Outcome<()> {
        let mut read = vec![name];
        self.syntax.within(to, &mut |form| {
            read.extend(form.part("value").map(|part| self.syntax.text(part)));
        });
        read.push(self.syntax.text(to));
        let mut changed = None;
        self.syntax.within(body, &mut |form| {
            changed = changed.or(self
                .assigned(form)
                .into_iter()
                .find(|held| read.contains(held)));
        });
        let mut simple = true;
        self.syntax.within(to, &mut |form| {
            simple &= matches!(form.kind, "name" | "number" | "length" | "group");
        });
        match changed {
            Some(held) => Err(refusal(
                node,
                &format!("the loop changes `{held}`, which decides when it ends"),
            )),
            None if !simple => Err(refusal(
                to,
                "formal needs a name, a number or a length as the end of this loop",
            )),
            None => Ok(()),
        }
    }

    pub(super) fn range(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        from: Option<Node<'t>>,
        to: Node<'t>,
    ) -> Outcome<(String, Type)> {
        let low = match from {
            Some(from) => self.value(from)?,
            None => Value {
                text: "0".to_string(),
                ty: self.types.number(),
            },
        };
        self.integer(node, &low)?;
        let at = self.frame.lines.len();
        let high = self.value(to)?;
        let low = self.keep(low, at);
        if let Some(found) = self.range_outside(node, form, &low, &high)? {
            return Ok(found);
        }
        self.same(node, &low.ty, &high.ty)?;
        let high = Self::ended(form, high.text);
        Ok((format!("(Lang.range {} {high})", low.text), low.ty))
    }

    /// The steps between two ends, when one of them has a type that formal does not know.
    fn range_outside(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        low: &Value,
        high: &Value,
    ) -> Outcome<Option<(String, Type)>> {
        let outside = |end: &&Value| matches!(self.types.head(&end.ty), Type::Outside(_));
        let Some(end) = [low, high].into_iter().find(outside) else {
            return Ok(None);
        };
        let ty = end.ty.clone();
        let owner = self.outer_owner(node, end)?.unwrap_or_default();
        let last = form.setting("last").map_or("", |_| " and its end");
        let whole = format!("{owner} steps{last}");
        let gives = Type::List(Box::new(ty.clone()));
        let values = [low.clone(), high.clone()];
        let steps = self.asked(node, whole, &values, Some(gives), true)?;
        Ok(Some((steps.text, ty)))
    }

    /// The value before the lines from `at` on, when one of them can change a variable.
    fn kept_over(&mut self, value: Value, at: usize) -> Value {
        let writes = |(_, line): &(usize, String)| !line.trim_start().starts_with("let ");
        if self.frame.lines[at..].iter().any(writes) {
            self.keep(value, at)
        } else {
            value
        }
    }

    pub(super) fn keep(&mut self, value: Value, at: usize) -> Value {
        let fixed = value.text.parse::<i128>().is_ok() || value.text.starts_with("v'");
        if self.frame.lines.len() == at || fixed {
            return value;
        }
        self.fresh += 1;
        let name = format!("v'{}", self.fresh);
        let ty = self.lean_type(&value.ty);
        self.frame.lines.insert(
            at,
            (
                self.frame.depth,
                format!("let {name} : {ty} := {}", value.text),
            ),
        );
        Value {
            text: name,
            ty: value.ty,
        }
    }
}
