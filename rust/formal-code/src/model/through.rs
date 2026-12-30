//! A name that points to a part of another value, such as `if let Some(x) = list.last_mut()`. The
//! name holds its own copy, and each change to it is written through to the value.

use std::rc::Rc;

use tree_sitter::Node;

use super::{
    loops::range_form,
    outside::COUNT,
    places::{
        Place,
        Step,
        changed,
    },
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
    },
};

pub(super) const POINTING: [&str; 7] = [
    "as_deref_mut",
    "as_mut",
    "entry",
    "first_mut",
    "get_mut",
    "iter_mut",
    "last_mut",
];

const ENTRIES: [&str; 3] = ["or_default", "or_insert", "or_insert_with"];

const REASONS: [&str; 2] = ["ok_or", "ok_or_else"];

#[derive(Clone)]
pub(super) struct Reference<'t> {
    text: String,
    root: String,
    pub(super) place: Rc<Place<'t>>,
    line: (usize, String),
}

pub(super) struct Opened<'t> {
    pub(super) text: String,
    name: &'t str,
}

pub(super) struct Walked<'t> {
    pub(super) places: String,
    pub(super) ty: Type,
    list: Place<'t>,
    item: Type,
    numbered: bool,
    /// The type of the items of another list that come with those of this one.
    beside: Option<Type>,
}

impl<'t> Translator<'_, 't> {
    pub(super) fn store(&mut self, root: &str, value: &str) {
        self.line(format!("{root} := {value}"));
        let mut held = self.frame.pointers.iter().rev();
        let held = held.find(|(name, _)| name == root);
        if let Some((_, to)) = held.cloned() {
            self.store_in(&to.place, &to.root, root);
        } else if self.reaches_outside(root, value) {
            let name = root.to_string();
            self.line(format!(
                "{COUNT} := (Lang.afterCall {COUNT} \"{name} changes\" {name})"
            ));
        }
    }

    /// Puts `value` in `place`, a part of what the variable `root` holds. A part of an outside value
    /// is no part of the model, so the model tells later unknown code about its new value.
    pub(super) fn store_in(&mut self, place: &Place<'t>, root: &str, value: &str) {
        let apart = |step: &Step| matches!(step, Step::Apart { .. });
        let Some(at) = place.path.iter().rposition(apart) else {
            self.store(root, &place.with(root, value));
            return;
        };
        if let Step::Apart { from, field, held } = &place.path[at] {
            let ty = self.lean_type(&held.ty);
            let value = changed(&held.text, &place.path[at + 1..], value);
            self.line(format!(
                "{COUNT} := (Lang.afterCall {COUNT} \"{field} changes\" ({from}, ({value} : {ty})))"
            ));
        }
    }

    pub(super) fn reference_of(&self, text: &str) -> Option<Reference<'t>> {
        let mut held = self.frame.references.iter().rev();
        held.find(|held| {
            let (at, line) = &held.line;
            held.text == text
                && self
                    .frame
                    .lines
                    .get(*at)
                    .is_some_and(|(_, own)| own == line)
        })
        .cloned()
    }

    pub(super) fn point(&mut self, name: &str, to: Option<Reference<'t>>) {
        self.frame.pointers.retain(|(held, _)| held != name);
        self.frame
            .pointers
            .extend(to.map(|to| (name.to_string(), to)));
    }

    pub(super) fn read(&mut self, node: Node<'t>) -> Outcome<Value> {
        if self.points(node) {
            self.place(node).map(|place| place.value)
        } else {
            self.value(node)
        }
    }

    pub(super) fn is_pointer(&self, name: &str) -> bool {
        let held = self.find(name);
        held.is_some_and(|held| {
            let mut pointers = self.frame.pointers.iter();
            pointers.any(|(name, _)| *name == held.text)
        })
    }

    fn refer(&mut self, node: Node<'t>, place: Place<'t>) -> Outcome<()> {
        let root = self.variable(node, place.name)?.text;
        let at = self.frame.lines.len().checked_sub(1);
        let at = at.ok_or_else(|| self.unknown(node))?;
        self.frame.references.push(Reference {
            text: place.value.text.clone(),
            root,
            place: Rc::new(place),
            line: (at, self.frame.lines[at].1.clone()),
        });
        Ok(())
    }

    pub(super) fn named(&mut self, value: &Value) -> Value {
        let (text, ty) = (self.fresh(), self.lean_type(&value.ty));
        self.line(format!("let {text} : {ty} := {}", value.text));
        Value {
            text,
            ty: value.ty.clone(),
        }
    }

    fn call_named(&self, node: Node<'t>, names: &[&str]) -> Option<(&'t str, Node<'t>)> {
        let node = self.syntax.plain(node);
        let form = self.syntax.form(node)?;
        if self.reach.apart.borrow().contains(&node.id()) {
            return None;
        }
        let name = self
            .syntax
            .text(form.part("name").filter(|_| form.kind == "call")?);
        let receiver = form.part("receiver")?;
        names.contains(&name).then_some((name, receiver))
    }

    fn argument(&self, node: Node<'t>) -> Option<Node<'t>> {
        let form = self.syntax.form(self.syntax.plain(node))?;
        let arguments = Syntax::children(form.part("arguments")?);
        match arguments.as_slice() {
            [only] => Some(*only),
            _ => None,
        }
    }

    pub(super) fn points(&self, node: Node<'t>) -> bool {
        if !self.checked() {
            return false;
        }
        let node = self.syntax.plain(node);
        if let Some((_, receiver)) = self.call_named(node, &ENTRIES) {
            return self.call_named(receiver, &["entry"]).is_some();
        }
        match self.syntax.form(node) {
            Some(form) if form.kind == "unwrap" => form.part("value").is_some_and(|value| {
                self.is_given_place(value) || self.call_named(value, &POINTING).is_some()
            }),
            Some(form) if form.kind == "attempt" => form.part("value").is_some_and(|value| {
                let reasoned = self.call_named(value, &REASONS);
                let option = reasoned.map_or(value, |(_, option)| option);
                self.is_given_place(option) || self.call_named(option, &POINTING).is_some()
            }),
            Some(form) if matches!(form.kind, "get" | "part" | "item") => {
                form.part("value").is_some_and(|value| self.points(value))
            }
            _ => false,
        }
    }

    pub(super) fn is_slice(&self, node: Node<'t>) -> bool {
        let form = self.syntax.form(self.syntax.plain(node));
        self.checked() && form.is_some_and(|form| form.kind == "slice")
    }

    pub(super) fn slice_place(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Place<'t>> {
        let from = form.part("value").ok_or_else(|| self.unknown(node))?;
        let mut place = self.place(from)?;
        if self.reach.open && self.outer_owner(node, &place.value)?.is_some() {
            let whole = place.value.clone();
            let mut ends = Vec::new();
            for end in ["from", "to"] {
                let end = form.part(end).map(|end| self.value(end)).transpose()?;
                ends.push(end.map(|end| self.held(end)));
            }
            let held = [ends[0].as_ref(), ends[1].as_ref()];
            let held = self.outside_slice(node, form, &whole, held)?;
            let held = held.ok_or_else(|| self.unknown(node))?;
            let ends = ends.into_iter().flatten().map(|end| end.text);
            let from: Vec<String> = std::iter::once(whole.text).chain(ends).collect();
            place.value = held.clone();
            place.path.push(Step::Apart {
                from: format!("({})", from.join(", ")),
                field: "index".to_string(),
                held,
            });
            return Ok(place);
        }
        if !matches!(self.types.head(&place.value.ty), Type::List(_)) {
            return Err(self.unknown(node));
        }
        let whole = self.held(place.value);
        let mut ends = Vec::new();
        for end in ["from", "to"] {
            let end = form.part(end).map(|end| self.value(end)).transpose()?;
            if let Some(end) = &end {
                self.integer(node, end)?;
            }
            ends.push(end.map(|end| self.held(end).text));
        }
        let low = ends[0].take().unwrap_or_else(|| "0".to_string());
        let high = if let Some(high) = ends[1].take() {
            Self::ended(form, high)
        } else {
            let length = self.length(node, &whole)?;
            self.held(length).text
        };
        let found = format!("(Lang.cut {} {low} {high})", whole.text);
        place.value = self.bind(&found, whole.ty);
        place.path.push(Step::Slice {
            from: low,
            to: high,
            held: place.value.text.clone(),
        });
        Ok(place)
    }

    /// Keeps for the next round that the call `node` reads a value that no file here holds.
    fn is_apart(&mut self, node: Node<'t>, value: &Value) -> Outcome<()> {
        if self.reach.open && self.outer_owner(node, value)?.is_some() {
            let node = self.syntax.plain(node);
            self.reach.apart.borrow_mut().insert(node.id());
        }
        Ok(())
    }

    fn option_place(&mut self, node: Node<'t>) -> Outcome<Option<(Value, Place<'t>)>> {
        let node = self.syntax.plain(node);
        let Some(form) = self.syntax.form(node) else {
            return Ok(None);
        };
        if form.kind == "lent"
            && let Some(inner) = form.part("value")
        {
            let place = self.place(inner)?;
            self.changeable(node, place.name)?;
            return Ok(self.held_place(place));
        }
        if let Some(found) = self.given_place(node)? {
            return Ok(Some(found));
        }
        let Some((name, receiver)) = self.call_named(node, &POINTING) else {
            return Ok(None);
        };
        let argument = self.argument(node);
        let mut place = self.place(receiver)?;
        self.changeable(node, place.name)?;
        if matches!(name, "as_mut" | "as_deref_mut") {
            return Ok(self.held_place(place));
        }
        place.value = self.fixed(&place.value);
        let whole = place.value.clone();
        if let ("get_mut", Some(range), Type::List(_)) =
            (name, argument, self.types.head(&whole.ty))
            && range_form(self.syntax, range).is_some()
        {
            return self.lent_part(node, place, range).map(Some);
        }
        let key = argument.map(|key| self.value(key)).transpose()?;
        let key = key.map(|key| self.fixed(&key));
        let kind = match self.types.head(&whole.ty) {
            Type::List(_) => "list",
            Type::Map(..) => "map",
            _ => {
                self.is_apart(node, &whole)?;
                return Err(self.unknown(node));
            }
        };
        let (option, at) = match (name, &key) {
            ("get_mut", Some(key)) => {
                let values = [whole.clone(), key.clone()];
                let found = self.library(node, &format!("{kind}.get"), &values, &[])?;
                (found, key.text.clone())
            }
            ("first_mut", None) => {
                let found = self.library(node, "list.first", std::slice::from_ref(&whole), &[])?;
                (found, "0".to_string())
            }
            ("last_mut", None) => {
                let found = self.library(node, "list.last", std::slice::from_ref(&whole), &[])?;
                let last = format!("((Int.ofNat (List.length {})) - 1)", whole.text);
                (found, last)
            }
            _ => return Err(self.unknown(node)),
        };
        let option = option.ok_or_else(|| self.unknown(node))?;
        let option = self.named(&option);
        let Type::Option(item) = self.types.head(&option.ty) else {
            return Err(self.unknown(node));
        };
        let held = format!("(Option.getD {} default)", option.text);
        place.path.push(if kind == "map" {
            Step::Entry {
                key: at,
                held: held.clone(),
            }
        } else {
            Step::Item {
                at,
                held: held.clone(),
            }
        });
        place.value = Value {
            text: held,
            ty: *item,
        };
        Ok(Some((option, place)))
    }

    /// The part `range` of the list at `place`, which is not there when the list is too short.
    fn lent_part(
        &mut self,
        node: Node<'t>,
        mut place: Place<'t>,
        range: Node<'t>,
    ) -> Outcome<(Value, Place<'t>)> {
        let ends = self.with_ends(node, place.value.clone(), range)?;
        let [whole, low, high] = ends.as_slice() else {
            return Err(self.unknown(node));
        };
        let (low, high) = (self.fixed(low).text, self.fixed(high).text);
        let option = self.named(&Value {
            text: format!("(Lang.cut {} {low} {high})", whole.text),
            ty: Type::Option(Box::new(whole.ty.clone())),
        });
        let held = format!("(Option.getD {} default)", option.text);
        place.path.push(Step::Slice {
            from: low,
            to: high,
            held: held.clone(),
        });
        place.value = Value {
            text: held,
            ty: whole.ty.clone(),
        };
        Ok((option, place))
    }

    fn held_place(&mut self, mut place: Place<'t>) -> Option<(Value, Place<'t>)> {
        let Type::Option(item) = self.types.head(&place.value.ty) else {
            return None;
        };
        let option = self.named(&place.value);
        let held = format!("(Option.getD {} default)", option.text);
        place.path.push(Step::Held(held.clone()));
        place.value = Value {
            text: held,
            ty: *item,
        };
        Some((option, place))
    }

    pub(super) fn reference_place(&mut self, node: Node<'t>) -> Outcome<Option<Place<'t>>> {
        if !self.points(node) {
            return Ok(None);
        }
        let node = self.syntax.plain(node);
        if let Some((name, entry)) = self.call_named(node, &ENTRIES) {
            return self.entry_place(node, name, entry).map(Some);
        }
        let form = self.syntax.form(node).ok_or_else(|| self.unknown(node))?;
        let attempted = form.kind == "attempt";
        let inner = form.part("value");
        let Some(inner) = inner.filter(|_| attempted || form.kind == "unwrap") else {
            return Ok(None);
        };
        let reasoned = self.call_named(inner, &REASONS).filter(|_| attempted);
        let option = reasoned.map_or(inner, |(_, option)| option);
        let Some((option, mut place)) = self.option_place(option)? else {
            return Err(self.unknown(node));
        };
        place.value = if attempted {
            let tried = match reasoned {
                Some((name, _)) => self.reasoned(inner, name, option)?,
                None => option,
            };
            let value = self.attempted(node, &tried)?;
            self.fixed(&value)
        } else {
            self.bind(&option.text, place.value.ty.clone())
        };
        let text = place.value.text.clone();
        if let Some(
            Step::Item { held, .. }
            | Step::Entry { held, .. }
            | Step::Slice { held, .. }
            | Step::Given { held, .. }
            | Step::Held(held),
        ) = place.path.last_mut()
        {
            *held = text;
        }
        Ok(Some(place))
    }

    fn reasoned(&mut self, node: Node<'t>, name: &str, option: Value) -> Outcome<Value> {
        let other = self.argument(node).ok_or_else(|| self.unknown(node))?;
        let made = if name == "ok_or" {
            let other = self.value(other)?;
            self.library(node, "option.ok_or", &[option, other], &[])?
        } else {
            let values = [option, super::translate::unit()];
            self.library(node, "option.ok_or_else", &values, &[other])?
        };
        made.ok_or_else(|| self.unknown(node))
    }

    fn entry_place(&mut self, node: Node<'t>, name: &str, entry: Node<'t>) -> Outcome<Place<'t>> {
        let (_, map) = self
            .call_named(entry, &["entry"])
            .ok_or_else(|| self.unknown(node))?;
        let key = self.argument(entry).ok_or_else(|| self.unknown(node))?;
        let mut place = self.place(map)?;
        self.is_apart(entry, &place.value)?;
        self.changeable(node, place.name)?;
        let key = self.value(key)?;
        let key = self.fixed(&key);
        let whole = place.value.clone();
        let Type::Map(own, item, _) = self.types.head(&whole.ty) else {
            return Err(self.unknown(node));
        };
        self.same(node, &key.ty, &own)?;
        let found = self.library(node, "map.get", &[whole, key.clone()], &[])?;
        let found = found.ok_or_else(|| self.unknown(node))?;
        let found = self.fixed(&found);
        let value = match (name, self.argument(node)) {
            ("or_default", None) => {
                let blank = self.blank(node, &item)?;
                Value {
                    text: format!("(Option.getD {} {})", found.text, blank.text),
                    ty: (*item).clone(),
                }
            }
            ("or_insert", Some(other)) => {
                let other = self.value(other)?;
                self.same(node, &other.ty, &item)?;
                Value {
                    text: format!("(Option.getD {} {})", found.text, other.text),
                    ty: (*item).clone(),
                }
            }
            ("or_insert_with", Some(other)) => {
                let values = [found, super::translate::unit()];
                let made = self.library(node, "option.unwrap_or_else", &values, &[other])?;
                made.ok_or_else(|| self.unknown(node))?
            }
            _ => return Err(self.unknown(node)),
        };
        let value = self.fixed(&value);
        place.path.push(Step::Entry {
            key: key.text,
            held: value.text.clone(),
        });
        let root = self.variable(node, place.name)?.text;
        self.store_in(&place, &root, &value.text);
        place.value = value;
        Ok(place)
    }

    /// The value of `node`, which a pattern can split into parts that the code changes.
    pub(super) fn split_value(&mut self, node: Node<'t>) -> Outcome<Value> {
        let plain = self.syntax.plain(node);
        let name = self.syntax.form(plain).filter(|form| form.kind == "name");
        let name = name.map(|_| self.syntax.text(plain));
        let held =
            name.is_some_and(|name| self.frame.lent.contains(&name) || self.is_pointer(name));
        if held && self.checked() {
            let place = self.place(plain)?;
            self.changeable(node, place.name)?;
            return self.referred(node, place);
        }
        self.pointed_value(node)
    }

    fn referred(&mut self, node: Node<'t>, mut place: Place<'t>) -> Outcome<Value> {
        place.value = self.named(&place.value);
        let value = place.value.clone();
        self.refer(node, place.clone())?;
        let Some((option, inner)) = self.held_place(place) else {
            return Ok(value);
        };
        self.refer(node, inner)?;
        Ok(option)
    }

    /// A copy of a value that the code changes through a reference. Each part of it writes to the
    /// copy, and the copy writes to the place of the reference.
    pub(super) fn split_open(&mut self, whole: &Value) -> Option<Opened<'t>> {
        let to = self.reference_of(&whole.text)?;
        let (text, ty) = (self.fresh(), self.lean_type(&whole.ty));
        self.line(format!("let mut {text} : {ty} := {}", whole.text));
        let name = to.place.name;
        self.point(&text, Some(to));
        Some(Opened { text, name })
    }

    pub(super) fn split_part(&mut self, whole: &Opened<'t>, step: Step, value: &Value) {
        let Some(at) = self.frame.lines.len().checked_sub(1) else {
            return;
        };
        let mut place = Place {
            name: whole.name,
            path: vec![step],
            value: value.clone(),
        };
        let line = (at, self.frame.lines[at].1.clone());
        self.frame.references.push(Reference {
            text: value.text.clone(),
            root: whole.text.clone(),
            place: Rc::new(place.clone()),
            line: line.clone(),
        });
        if let Type::Option(item) = self.types.head(&value.ty) {
            let held = format!("(Option.getD {} default)", value.text);
            place.path.push(Step::Held(held.clone()));
            place.value = Value {
                text: held.clone(),
                ty: *item,
            };
            self.frame.references.push(Reference {
                text: held,
                root: whole.text.clone(),
                place: Rc::new(place),
                line,
            });
        }
    }

    /// Whether `node` names a parameter that is a `&mut` itself. A `let` moves that reference, so
    /// the new name changes what the caller gets back.
    pub(super) fn is_lent_whole(&self, node: Node<'t>) -> bool {
        let name = self.syntax.text(node);
        let held = self.find(name).filter(|_| self.frame.lent.contains(&name));
        held.is_some_and(|held| !matches!(self.types.head(&held.ty), Type::Outside(_)))
    }

    pub(super) fn pointed_value(&mut self, node: Node<'t>) -> Outcome<Value> {
        if !self.checked() {
            return self.value(node);
        }
        let plain = self.syntax.plain(node);
        if self.points(plain) {
            let mut place = self.place(plain)?;
            place.value = self.named(&place.value);
            let value = place.value.clone();
            self.refer(node, place)?;
            return Ok(value);
        }
        let form = self.syntax.form(plain);
        if form.is_some_and(|form| form.kind == "name") && self.is_lent_whole(plain) {
            let place = self.place(plain)?;
            self.changeable(node, place.name)?;
            return self.referred(node, place);
        }
        if let Some(form) = form
            && form.kind == "lent"
            && let Some(inner) = form.part("value")
        {
            let place = self.place(inner)?;
            self.changeable(node, place.name)?;
            if place.is_apart() {
                return Ok(self.named(&place.value));
            }
            return self.referred(node, place);
        }
        if let Some((value, place)) = self.given_place(plain)? {
            self.refer(node, place)?;
            return Ok(value);
        }
        if self.call_named(plain, &POINTING).is_some()
            && let Some((option, place)) = self.option_place(plain)?
        {
            self.refer(node, place)?;
            return Ok(option);
        }
        self.value(node)
    }

    /// Whether `node` names a `&mut` to a list, so that a loop over it can change the items.
    fn is_lent_list(&self, node: Node<'t>) -> bool {
        let name = self.syntax.text(node);
        let pointer = self.is_pointer(name);
        let held = self.find(name);
        let held = held.filter(|_| pointer || self.is_lent_whole(node));
        held.is_some_and(|held| {
            matches!(self.types.head(&held.ty), Type::List(_) | Type::Array(..))
                && (pointer || self.held_by(node).turns == Some(false))
        })
    }

    pub(super) fn walked(&mut self, form: &Form<'t>) -> Outcome<Option<Walked<'t>>> {
        let Some(value) = form.part("value").filter(|_| self.checked()) else {
            return Ok(None);
        };
        let mut value = self.syntax.plain(value);
        let mut steps = Vec::new();
        while let Some((name, inner)) = self.call_named(value, &["rev", "skip", "take", "zip"]) {
            steps.push((name, value));
            value = self.syntax.plain(inner);
        }
        if form.part("index").is_some() && !steps.is_empty() {
            return Ok(None);
        }
        let numbered = self.call_named(value, &["enumerate"]);
        if let Some((_, inner)) = numbered {
            value = self.syntax.plain(inner);
        }
        let list_kind = self.syntax.form(value).map(|form| form.kind);
        let list = match self.syntax.form(value) {
            Some(form) if form.kind == "lent" && steps.is_empty() => form.part("value"),
            Some(form) if form.kind == "name" && self.is_lent_list(value) => Some(value),
            _ => self
                .call_named(value, &["iter_mut"])
                .map(|(_, receiver)| receiver),
        };
        let Some(list) = list else {
            return Ok(None);
        };
        if self.outside_place(list).is_some() {
            return Ok(None);
        }
        let place = self.place(list)?;
        self.changeable(list, place.name)?;
        let whole = self.unrolled(place.value.clone());
        let Type::List(item) = self.types.head(&whole.ty) else {
            return Err(self.unknown(list));
        };
        let turns = self.held_by(list).turns != Some(false);
        if matches!(&list_kind, Some("lent")) && turns {
            return Err(refusal(
                list,
                "formal does not follow an iterator that a call moves forward",
            ));
        }
        let ty = if numbered.is_some() {
            Type::Tuple(vec![Type::Int("usize"), (*item).clone()])
        } else {
            (*item).clone()
        };
        let places = format!("(Lang.range 0 (Int.ofNat (List.length {})))", whole.text);
        let (places, beside) = self.places_left(&steps, places)?;
        let ty = match &beside {
            Some(other) => Type::Tuple(vec![ty, other.clone()]),
            None => ty,
        };
        Ok(Some(Walked {
            places,
            beside,
            ty,
            list: place,
            item: *item,
            numbered: numbered.is_some() || form.part("index").is_some(),
        }))
    }

    /// The places of a list that `steps` leave, from the last step to the first. A list that the
    /// last step puts beside it gives the type of its items.
    fn places_left(
        &mut self,
        steps: &[(&str, Node<'t>)],
        mut places: String,
    ) -> Outcome<(String, Option<Type>)> {
        for (at, (name, call)) in steps.iter().enumerate().rev() {
            if *name == "rev" {
                places = format!("(List.reverse {places})");
                continue;
            }
            let argument = self.argument(*call).ok_or_else(|| self.unknown(*call))?;
            if *name == "zip" {
                if at > 0 || self.can_write(argument) || self.points(argument) {
                    return Err(self.unknown(*call));
                }
                let list = self.value(argument)?;
                let list = self.outside_items(argument, list)?;
                let list = self.unrolled(list);
                let Type::List(item) = self.types.head(&list.ty) else {
                    return Err(self.unknown(argument));
                };
                return Ok((format!("(List.zip {places} {})", list.text), Some(*item)));
            }
            let count = self.value(argument)?;
            self.same(argument, &count.ty, &Type::Int("usize"))?;
            places = format!("(Lang.{name} {places} {})", count.text);
        }
        Ok((places, None))
    }

    pub(super) fn item_walked(
        &mut self,
        node: Node<'t>,
        walked: Walked<'t>,
        at: &str,
    ) -> Outcome<String> {
        let mut place = self.renewed(node, walked.list)?;
        let item = walked.item;
        let pair = at;
        let at = &match &walked.beside {
            Some(_) => format!("{pair}.1"),
            None => pair.to_string(),
        };
        let held = self.bind(
            &format!("(Lang.item {} {at})", place.value.text),
            item.clone(),
        );
        place.path.push(Step::Item {
            at: at.clone(),
            held: held.text.clone(),
        });
        let mut whole = held.text.clone();
        let place_type = if walked.numbered {
            Type::Tuple(vec![Type::Int("usize"), item.clone()])
        } else {
            item.clone()
        };
        if walked.numbered {
            let numbered = Value {
                text: format!("({at}, {whole})"),
                ty: place_type.clone(),
            };
            whole = self.named(&numbered).text;
            place.value.text = projection(&whole, 1, 2);
        } else {
            place.value.text.clone_from(&whole);
        }
        if let Some(other) = walked.beside {
            let ty = Type::Tuple(vec![place_type.clone(), other]);
            let text = format!("({whole}, {pair}.2)");
            whole = self.named(&Value { text, ty }).text;
            let own = projection(&whole, 0, 2);
            place.value.text = if walked.numbered {
                projection(&own, 1, 2)
            } else {
                own
            };
        }
        place.value.ty = held.ty;
        self.refer(node, place)?;
        Ok(whole)
    }
}
