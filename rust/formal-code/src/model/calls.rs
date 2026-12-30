//! A call, and the function that it runs.

use std::rc::Rc;

use tree_sitter::Node;

use super::{
    ROOM,
    Refusal,
    closures::LATE,
    generic::Instance,
    lazy::reaches,
    lean::defined,
    lent::Done,
    outside::Reach,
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
    types::Type,
    values::DEEP,
};

/// The methods of a list or a map whose answer refers to a part of it that no code can change.
/// An iterator has none of them.
const SHOWN: [&str; 3] = ["first", "get", "get_unchecked"];

impl<'t> Translator<'_, 't> {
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
        self.only_shows(node, kind, name);
        if let ("list" | "text", "get", [range]) = (kind, name, arguments)
            && self
                .syntax
                .form(*range)
                .is_some_and(|form| form.kind == "range")
        {
            return self.part_of(*range, value).map(Some);
        }
        if let ("map" | "set", "range", [range]) = (kind, name, arguments)
            && let Some(form) = self.syntax.form(*range)
            && form.kind == "range"
        {
            return self.entries_within(node, form, &value).map(Some);
        }
        if let Some(value) = self.reckoned(node, &value, name, arguments)? {
            return Ok(Some(value));
        }
        if !self.knows(&key) {
            return Err(refusal(node, &format!("formal does not know `{key}`")));
        }
        if kind == "list" && !matches!(name, "len" | "clone" | "is_empty") {
            self.uses_up(node, receiver)?;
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

    /// Refuses a call that a `Vec` and a `VecDeque` answer in two ways, because a model has one list.
    pub(super) fn is_of_one_type(&self, node: Node<'t>, key: &str) -> Outcome<()> {
        if key == "list.remove" && self.syntax.source.contains("VecDeque") {
            return Err(refusal(
                node,
                "`remove` of a `VecDeque` stops at no index, and formal cannot tell it from the one of a `Vec`",
            ));
        }
        Ok(())
    }

    fn only_shows(&self, node: Node<'t>, kind: &str, name: &str) {
        if SHOWN.contains(&name) && ["list", "map", "text"].contains(&kind) {
            self.plain.borrow_mut().insert(node.id());
        }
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

    pub(super) fn in_module(&self, form: &Form<'t>, name: &str) -> Option<Vec<Node<'t>>> {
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
            self.putting(node, function, instance.as_ref())?;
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
            let mut known = self.reach.size();
            let before = self.reach.uncounted.borrow().len();
            let ends = |reach: &Reach| reach.endings.borrow().len() + reach.handles.borrow().len();
            let ended = ends(&self.reach);
            if self.reach.open {
                self.blamed = None;
            }
            let mut written = self.function(name, function, instance.clone());
            while let (Err(why), Some(saved)) = (&written, &saved)
                && self.reach.size() < ROOM
                && !self.is_stale(before)
                && ends(&self.reach) == ended
                && (self.reach.size() > known || self.leaves_blamed(why))
            {
                known = self.reach.size();
                *self = saved.clone();
                self.reach.uncounted.borrow_mut().truncate(before);
                self.blamed = None;
                written = self.function(name, function, instance.clone());
            }
            if let Err(why) = written {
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

    /// Leaves the part that `why` blames unknown. It fails when formal tried that before.
    fn leaves_blamed(&self, why: &Refusal) -> bool {
        let blamed = self.blamed.as_ref().filter(|(_, held)| held == why);
        self.reach.size() < DEEP
            && blamed.is_some_and(|(node, held)| {
                let mut blanks = self.reach.blanks.borrow_mut();
                blanks.insert(*node, held.clone()).is_none()
            })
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
        let carried = std::mem::take(&mut self.carrying);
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
        let puts = self.puts_with(node, done, &mut texts)?;
        let action = format!("{} ({})", defined(&done.name), texts.join(", "));
        let answer = self.bind(&action, done.gives());
        if puts.is_some() {
            self.given_now = puts;
        }
        let answer = self.give_back(node, done, arguments, &answer, &carried)?;
        self.owns(node, &answer.ty);
        Ok(answer)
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

    /// The call of a method that the type of its receiver does not have itself, on the value that
    /// the `Deref` of the code gives for it.
    fn through_deref(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Option<Value>> {
        let (Some(receiver), Some(name)) = (form.part("receiver"), form.part("name")) else {
            return Ok(None);
        };
        let id = self.syntax.plain(receiver).id();
        if !self.redefines("Deref", "deref") || self.given.contains_key(&id) {
            return Ok(None);
        }
        let before = self.clone();
        let value = self.value(receiver)?;
        let owner = self.types.name(&value.ty);
        if owner.is_some_and(|owner| self.is_unwritten(&owner, self.syntax.text(name)))
            && let Ok(Some(held)) = self.dereferenced(node, &value)
        {
            let held = self.fixed(&held);
            self.given.insert(id, held);
            let answer = self.call_made(node, form);
            self.given.remove(&id);
            if let Ok(answer) = answer {
                return Ok(Some(answer));
            }
            self.back_to(before.clone());
            if let Some(answer) = self.changing_deref(node, form, receiver)? {
                return Ok(Some(answer));
            }
        }
        self.back_to(before);
        Ok(None)
    }

    /// The same call where it changes the value that the `DerefMut` of the code gives.
    fn changing_deref(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        receiver: Node<'t>,
    ) -> Outcome<Option<Value>> {
        let known = self.reach.size();
        let inner = self
            .place(receiver)
            .and_then(|place| self.through_own(node, place, ["DerefMut", "deref_mut"], None));
        if inner.is_err() && self.reach.size() > known {
            return Err(self.unknown(node));
        }
        let Ok(Some(place)) = inner else {
            return Ok(None);
        };
        let id = self.syntax.plain(receiver).id();
        self.given.insert(id, place.value.clone());
        self.given_at.insert(id, place);
        let answer = self.call_made(node, form);
        self.given.remove(&id);
        self.given_at.remove(&id);
        Ok(answer.ok())
    }

    pub(super) fn call_here(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let saved = self.reach.open.then(|| self.clone());
        let value = match (self.call_made(node, form), saved) {
            (Err(why), Some(saved)) => {
                self.back_to(saved);
                if let Some(value) = self.through_deref(node, form)? {
                    return Ok(value);
                }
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

    /// Whether `name` is a case of the type `ty`. An open model does not hold the cases of an outside
    /// type, and the first letter tells then.
    fn has_case(&self, ty: &Type, name: &str) -> bool {
        match ty {
            Type::Shape(shape) => {
                let mut cases = shape.variants.iter();
                !shape.record && cases.any(|held| held.name == name)
            }
            Type::Outside(_) => {
                name.starts_with(char::is_uppercase) && self.functions(name).is_empty()
            }
            _ => false,
        }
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
        let mut lent = self.inner_arguments(node, &mut arguments)?;
        let mut own = None;
        let module = self.in_module(form, name);
        let owner = if module.is_some() {
            None
        } else if let Some(ty) = form.part("type") {
            let text = self.syntax.text(ty);
            if let Some(path) = self.record_in(ty, name) {
                return self.build(node, &path, None, &arguments);
            }
            let ty = self.named_type(ty)?;
            if self.has_case(&ty, name) {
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
            None => self.without_traits(node, name, self.owned(owner.as_deref(), name)),
        };
        let [function] = functions.as_slice() else {
            return Err(refusal(
                node,
                &format!("formal needs one plain function `{name}` in this file"),
            ));
        };
        let skipped = usize::from(own.is_some());
        let passed = self.passed_to(node, *function, &mut arguments, skipped)?;
        lent.retain(|held| arguments.contains(held));
        let mut values = self.values(&arguments)?;
        if let Some(own) = own {
            values.insert(0, own);
        }
        let done = self.copied_for(node, name, *function, &values, passed.functions)?;
        let mut carried = Vec::new();
        for extra in passed.extras {
            if extra.changed.is_some() {
                carried.push((values.len(), extra.value.text.clone()));
            }
            values.push(extra.value);
        }
        if form.part("receiver").is_some() && self.pointers() {
            let own = values.remove(0);
            values.insert(0, self.as_receiver(own, &done.parameters[0]));
        }
        self.carrying = carried;
        self.run(node, &done, &arguments, values, &lent, skipped)
    }
}
