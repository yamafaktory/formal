//! A loop that ends only when its own code says so, and the calls that change what a name holds.

use tree_sitter::Node;

use super::{
    labels::Slot,
    lean::defined,
    outside::COUNT,
    places::Place,
    syntax::{
        Form,
        Syntax,
    },
    translate::{
        Outcome,
        Translator,
        Value,
        WRITTEN,
        never,
        unit,
    },
    types::{
        Type,
        projection,
    },
};

/// A value whose type has a `next` in the code, and where the loop finds it.
pub(super) struct OwnIterator<'t> {
    next: Node<'t>,
    value: Value,
    place: Option<Place<'t>>,
}

pub(super) const FOREVER: &str = "Lang.Forever.forever";

impl<'t> Translator<'_, 't> {
    pub(super) fn forever(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Option<Value>> {
        let body = form.part("body").ok_or_else(|| self.unknown(node))?;
        let slot = self.loop_slot(form, body);
        self.enter(node, form, body)?;
        if let (Some(slot), Some(last)) = (&slot, self.frame.slots.last_mut()) {
            *last = Slot::Loop(slot.clone());
        }
        self.line(format!("for _ in {FOREVER} do"));
        self.frame.depth += 1;
        let switched = std::mem::take(&mut self.frame.switched);
        let kept = self.frame.scope.len();
        let condition = form.part("condition");
        let value = if let Some(condition) = condition {
            self.refresh(condition)?;
            let mut steps = self.steps(condition)?;
            let test = self.test(&mut steps)?.unwrap_or_else(|| "true".to_string());
            let mut first = |own: &mut Self| own.after(&steps, Some(body), false);
            let mut second = |own: &mut Self| {
                own.line("break".to_string());
                Ok(Some(never()))
            };
            self.fork(node, &test, &mut first, Some(&mut second), false)?
        } else {
            self.inside(body, false)?
        };
        self.frame.scope.truncate(kept);
        self.close(value.as_ref(), false);
        self.frame.switched = switched;
        self.frame.depth -= 1;
        self.leave(body);
        let mut ends = condition.is_some();
        self.syntax.within(body, &mut |form| {
            ends |= form.kind == "break" || form.part("label").is_some();
        });
        if slot.is_some() {
            return Ok(slot);
        }
        if ends || self.can_turn(body) && self.goes_past(node)? {
            return Ok(None);
        }
        self.line("none".to_string());
        Ok(Some(never()))
    }

    /// The place that a loop over `node` walks, when its type has a `next` in the code. The place
    /// is `None` when the loop takes the value away.
    pub(super) fn own_iterator(&mut self, node: Node<'t>) -> Outcome<Option<OwnIterator<'t>>> {
        if !self.checked() {
            return Ok(None);
        }
        let lent = node.kind() == "reference_expression";
        let changing = lent && Self::is_mutable_reference(node);
        if lent && !changing {
            return Ok(None);
        }
        let given = node.child_by_field_name("value").filter(|_| changing);
        let node = self.syntax.plain(node);
        let form = self.syntax.form(node);
        let named = |name: &str| form.and_then(|form| form.part(name));
        let by_ref = named("name").is_some_and(|name| self.syntax.text(name) == "by_ref");
        let inner = match form.map(|form| form.kind) {
            _ if given.is_some() => given,
            Some("call") if by_ref => named("receiver"),
            Some("name") if self.is_lent_whole(node) => Some(node),
            _ => None,
        };
        let before = self.clone();
        let Ok(value) = self.value(inner.unwrap_or(node)) else {
            self.back_to(before);
            return Ok(None);
        };
        let name = match self.types.head(&value.ty) {
            Type::Shape(_) => self.types.name(&value.ty),
            _ => None,
        };
        let functions = name.map_or_else(Vec::new, |name| self.owned(Some(&name), "next"));
        let [next] = functions.as_slice() else {
            self.back_to(before);
            return Ok(None);
        };
        if self.trait_of(*next).as_deref() != Some("Iterator") {
            self.back_to(before);
            return Ok(None);
        }
        let place = if let Some(inner) = inner {
            self.back_to(before);
            let place = self.place(inner)?;
            self.changeable(node, place.name)?;
            Some(place)
        } else {
            None
        };
        Ok(Some(OwnIterator {
            next: *next,
            value,
            place,
        }))
    }

    /// A loop that calls the `next` of the code until it answers nothing.
    pub(super) fn each_own(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        own: OwnIterator<'t>,
    ) -> Outcome<()> {
        let body = form.part("body").filter(|_| form.part("index").is_none());
        let body = body.ok_or_else(|| self.unknown(node))?;
        let walked = self.fresh();
        if own.place.is_none() {
            let ty = self.lean_type(&own.value.ty);
            self.line(format!("let mut {walked} : {ty} := {}", own.value.text));
        }
        self.enter(node, form, body)?;
        self.line(format!("for _ in {FOREVER} do"));
        self.frame.depth += 1;
        let switched = std::mem::take(&mut self.frame.switched);
        let kept = self.frame.scope.len();
        let item = self.next_of(node, own, &walked)?;
        if let Some(pattern) = form.part("pattern") {
            if !self.mutable(pattern).is_empty() {
                return Err(self.unknown(pattern));
            }
            self.unpack(node, pattern, item, None)?;
        } else if let Some(name) = form.part("name").map(|name| self.syntax.text(name))
            && name != "_"
        {
            self.bring(node, name, &item)?;
        }
        let value = self.inside(body, false)?;
        self.frame.scope.truncate(kept);
        self.close(value.as_ref(), false);
        self.frame.switched = switched;
        self.frame.depth -= 1;
        self.leave(body);
        Ok(())
    }

    /// What `next` answers for one turn of a loop, which ends when that is nothing.
    fn next_of(&mut self, node: Node<'t>, own: OwnIterator<'t>, walked: &str) -> Outcome<Value> {
        let place = own.place.map(|place| self.renewed(node, place));
        let place = place.transpose()?;
        let current = place.as_ref().map_or_else(
            || Value {
                text: walked.to_string(),
                ty: own.value.ty.clone(),
            },
            |place| place.value.clone(),
        );
        let mut values = vec![current];
        let done = self.copied_for(node, "next", own.next, &values, Vec::new())?;
        if done.counts {
            values.push(self.counted(node)?);
        }
        let Type::Option(item) = done.result.clone() else {
            return Err(self.unknown(node));
        };
        if done.lent.first() != Some(&0) || values.len() != done.parameters.len() {
            return Err(self.unknown(node));
        }
        self.same(node, &values[0].ty, &done.parameters[0])?;
        let texts: Vec<&str> = values.iter().map(|value| value.text.as_str()).collect();
        let action = format!("{} ({})", defined(&done.name), texts.join(", "));
        let answer = self.bind(&action, done.gives());
        let count = done.lent.len() + 1;
        let rest = projection(&answer.text, 1, count);
        if let Some(place) = place {
            let root = self.variable(node, place.name)?.text;
            self.store_in(&place, &root, &rest);
        } else {
            self.line(format!("{walked} := {rest}"));
        }
        if done.counts {
            self.line(format!("{COUNT} := {}", projection(&answer.text, 2, count)));
        }
        let found = self.fixed(&Value {
            text: projection(&answer.text, 0, count),
            ty: done.result.clone(),
        });
        self.line(format!("if (Option.isNone {}) then", found.text));
        self.frame.depth += 1;
        self.line("break".to_string());
        self.frame.depth -= 1;
        Ok(Value {
            text: format!("(Option.getD {} default)", found.text),
            ty: *item,
        })
    }

    pub(super) fn is_changing(&self, form: &Form<'t>) -> bool {
        let receiver = form.part("receiver");
        let name = form.part("name").map(|name| self.syntax.text(name));
        let held = self.syntax.language.changing.iter();
        let given = form.part("arguments").map(Syntax::children);
        let given = given.map(|held| match held.as_slice() {
            [only] if range_form(self.syntax, *only).is_some() => 2,
            held => held.len(),
        });
        let mut held = held.filter(|(_, entries)| takes(entries) == given);
        form.kind == "call"
            && receiver.is_some_and(|node| {
                self.points(node)
                    || self.is_slice(node)
                    || self.syntax.form(node).is_some_and(Form::is_place)
            })
            && held.any(|(key, _)| key.rsplit('.').next() == name)
    }

    /// `whole`, and where `range` starts and ends in it.
    pub(super) fn with_ends(
        &mut self,
        node: Node<'t>,
        whole: Value,
        range: Node<'t>,
    ) -> Outcome<Vec<Value>> {
        let form = range_form(self.syntax, range).ok_or_else(|| self.unknown(node))?;
        let whole = self.held(whole);
        let mut ends = Vec::new();
        for end in ["from", "to"] {
            let end = form.part(end).map(|end| self.value(end)).transpose()?;
            ends.push(end.map(|end| self.held(end)));
        }
        let place = |text: String| Value {
            text,
            ty: Type::Int("usize"),
        };
        let high = match ends.pop().flatten() {
            Some(high) => Value {
                text: Self::ended(form, high.text),
                ty: high.ty,
            },
            None => self.length(node, &whole)?,
        };
        let low = ends.pop().flatten();
        Ok(vec![whole, low.unwrap_or_else(|| place("0".into())), high])
    }

    pub(super) fn change(
        &mut self,
        node: Node<'t>,
        receiver: Node<'t>,
        key: &str,
        arguments: &[Node<'t>],
    ) -> Outcome<Value> {
        let entries = self.syntax.language.changing.get(key);
        let [change, answer @ ..] = entries.map_or(&[][..], Vec::as_slice) else {
            return Err(self.unknown(node));
        };
        let place = self.place(receiver)?;
        self.replaces(node, &place.value.ty);
        if let ("list.retain", [step], Type::List(item)) =
            (key, arguments, self.types.head(&place.value.ty))
            && self.checked()
            && self.changes_around(*step)
            && self.follows(node, receiver, &[("filter", *step)])
        {
            self.changeable(node, place.name)?;
            let held = self.fixed(&place.value);
            let kept = self.in_a_loop(node, "filter", &held.text, *item, &[("filter", *step)])?;
            let root = self.variable(node, place.name)?.text;
            self.store_in(&place, &root, &kept.text);
            return Ok(unit());
        }
        let mut arguments = arguments.to_vec();
        let emptied = if key == "list.append" {
            let lent = self.lent_arguments(node, &mut arguments)?;
            Some(*lent.first().ok_or_else(|| self.unknown(node))?)
        } else {
            None
        };
        let arguments = arguments.as_slice();
        let mut values = match arguments {
            [only] if range_form(self.syntax, *only).is_some() => {
                self.with_ends(node, place.value.clone(), *only)?
            }
            _ => self.received(place.value.clone(), ("", ""), arguments)?,
        };
        self.changeable(node, place.name)?;
        for value in &mut values {
            *value = self.held(value.clone());
        }
        values[0] = self.fixed(&values[0]);
        self.has_room(node, key, &values, arguments)?;
        let answer = match answer {
            [] => unit(),
            entries => self.applied(node, key, entries, &values, arguments)?,
        };
        let change: Vec<String> = change.split(" | ").map(str::to_string).collect();
        let changed = self.applied(node, key, &change, &values, arguments)?;
        self.same(node, &changed.ty, &place.value.ty)?;
        let answer = if answer.ty == Type::Unit || answer.text == WRITTEN {
            answer
        } else {
            self.fixed(&answer)
        };
        let root = self.variable(node, place.name)?.text;
        self.store_in(&place, &root, &changed.text);
        if let Some(emptied) = emptied {
            let ty = place.value.ty.clone();
            let text = "[]".to_string();
            self.put(node, emptied, &Value { text, ty })?;
        }
        Ok(answer)
    }
}

pub(super) fn range_form<'s, 't>(syntax: &'s Syntax<'t>, node: Node<'t>) -> Option<&'s Form<'t>> {
    let form = syntax.form(syntax.plain(node));
    form.filter(|form| form.kind == "range")
}

fn takes(entries: &[String]) -> Option<usize> {
    let (takes, _) = entries
        .first()?
        .split_once(" -> ")
        .or_else(|| entries.first()?.split_once(" <- "))?;
    Some(takes.split(' ').count().saturating_sub(2))
}
