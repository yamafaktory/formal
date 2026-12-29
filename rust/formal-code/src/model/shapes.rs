//! The structures and enumerations of the code, and how formal builds, reads and changes them.

use std::rc::Rc;

use tree_sitter::Node;

use super::{
    lean::{
        escaped,
        typed,
    },
    modules::ORDERS,
    outside::WITH,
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
};

#[derive(Debug, Eq, PartialEq)]
pub(super) struct Shape {
    pub(super) name: String,
    pub(super) record: bool,
    pub(super) equal: bool,
    pub(super) ordered: bool,
    pub(super) variants: Vec<Variant>,
    pub(super) hidden: Vec<String>,
    pub(super) lends: Vec<String>,
    pub(super) mark: char,
    pub(super) parameters: Vec<String>,
    pub(super) arguments: Vec<Type>,
}

const MOST_CASES: usize = 240;

/// Whether a case has the name of a type that a field holds.
fn clashes(whole: &str, variants: &[Variant]) -> bool {
    let fields = variants.iter().flat_map(|variant| &variant.fields);
    let types: Vec<String> = fields.map(|(_, ty)| ty.lean()).collect();
    let letter = |letter: char| !letter.is_alphanumeric() && letter != '_';
    variants.iter().any(|Variant { name, .. }| {
        name == whole
            || ["Bool", "List", "Option", "Unit"].contains(&name.as_str())
            || types
                .iter()
                .any(|ty| ty.split(letter).any(|word| word == name))
    })
}

impl Variant {
    fn holds_itself(&self) -> bool {
        self.fields.iter().any(|(_, ty)| ty.holds_itself())
    }

    fn needs_itself(&self) -> bool {
        self.fields
            .iter()
            .any(|(_, ty)| matches!(ty, Type::Itself(_)))
    }
}

impl Shape {
    pub(super) fn is_circular(&self) -> bool {
        self.variants.iter().any(Variant::holds_itself)
    }

    pub(super) fn drawn(&self, number: usize) -> &Variant {
        let held = |test: fn(&Variant) -> bool| {
            let kept: Vec<&Variant> = self.variants.iter().filter(|one| test(one)).collect();
            kept.get(number % kept.len().max(1)).copied()
        };
        let chosen = match number {
            _ if !self.is_circular() => None,
            0 => held(|variant| !variant.needs_itself()),
            1 => None,
            _ => held(Variant::holds_itself),
        };
        chosen.unwrap_or(&self.variants[number % self.variants.len()])
    }
}

#[derive(Debug, Eq, PartialEq)]
pub(super) struct Variant {
    pub(super) name: String,
    pub(super) fields: Vec<(String, Type)>,
}

impl Shape {
    pub(super) fn with_types(
        &self,
        change: &mut dyn FnMut(&Type) -> Option<Type>,
    ) -> Option<Shape> {
        let mut variants = Vec::new();
        for variant in &self.variants {
            let mut fields = Vec::new();
            for (name, ty) in &variant.fields {
                fields.push((name.clone(), change(ty)?));
            }
            variants.push(Variant {
                name: variant.name.clone(),
                fields,
            });
        }
        let arguments = self.arguments.iter().map(change).collect::<Option<_>>()?;
        Some(Shape {
            name: self.name.clone(),
            record: self.record,
            equal: self.equal,
            ordered: self.ordered,
            variants,
            hidden: self.hidden.clone(),
            lends: self.lends.clone(),
            mark: self.mark,
            parameters: self.parameters.clone(),
            arguments,
        })
    }

    pub(super) fn prefix(&self) -> String {
        format!("{}{}", typed(&self.name), self.mark)
    }

    pub(super) fn fields(&self) -> &[(String, Type)] {
        match self.variants.as_slice() {
            [only] if self.record => &only.fields,
            _ => &[],
        }
    }

    pub(super) fn variant(&self, name: &str) -> Option<&Variant> {
        self.variants
            .iter()
            .find(|variant| !self.record && variant.name == name)
    }
}

#[derive(Clone)]
pub(super) enum Step {
    Field(String),
    Item { at: String, held: String },
    Entry { key: String, held: String },
    Slice { from: String, held: String },
    Held(String),
}

#[derive(Clone)]
pub(super) struct Place<'t> {
    pub(super) name: &'t str,
    pub(super) path: Vec<Step>,
    pub(super) value: Value,
}

impl Place<'_> {
    pub(super) fn with(&self, root: &str, value: &str) -> String {
        changed(root, &self.path, value)
    }

    pub(super) fn in_list(&self) -> bool {
        matches!(self.path.first(), Some(Step::Item { .. }))
    }
}

fn changed(root: &str, path: &[Step], value: &str) -> String {
    let mut fields = Vec::new();
    for step in path {
        match step {
            Step::Field(name) => fields.push(name.as_str()),
            _ => break,
        }
    }
    let rest = &path[fields.len()..];
    let from = [&[root], fields.as_slice()].concat().join(".");
    let value = match rest.split_first() {
        Some((Step::Item { at, held }, rest)) => {
            let value = changed(held, rest, value);
            format!("(List.set {from} (Int.toNat {at}) {value})")
        }
        Some((Step::Entry { key, held }, rest)) => {
            let value = changed(held, rest, value);
            format!("(Lang.withEntry {from} {key} {value})")
        }
        Some((Step::Slice { from: at, held }, rest)) => {
            let value = changed(held, rest, value);
            format!("(Lang.putBack {from} {at} {value})")
        }
        Some((Step::Held(held), rest)) => format!("(some {})", changed(held, rest, value)),
        _ => value.to_string(),
    };
    if fields.is_empty() {
        value
    } else {
        format!("{{ {root} with {} := {value} }}", fields.join("."))
    }
}

impl<'t> Translator<'_, 't> {
    pub(super) fn declaration(&self, name: &str) -> Vec<Node<'t>> {
        self.look(&["record", "choice", "alias"], name)
    }

    pub(super) fn declares(&self, name: &str) -> bool {
        !self.declaration(name).is_empty()
            || !self.look(&["shortened", "unlike"], name).is_empty()
            || self.syntax.foreign(&self.from, name)
    }

    pub(super) fn known(&mut self, node: Node<'t>, name: &str) -> Outcome<Type> {
        if self.language.setting("self") == Some(name) {
            let owner = self.frame.owner.clone();
            return owner.ok_or_else(|| self.unknown(node));
        }
        let found = self.declaration(name);
        if found.is_empty() && self.checked() && ORDERS.contains(&name) {
            return self.order(node);
        }
        let [own] = found.as_slice() else {
            return Err(self.unknown(node));
        };
        let own_name = self.syntax.form(*own).and_then(|form| form.part("name"));
        let name = self
            .syntax
            .text(own_name.ok_or_else(|| self.unknown(*own))?);
        self.settled_home(*own, name)?;
        let handle = self.reach.handles.borrow().get(&own.id()).cloned();
        if let Some(word) = handle {
            return Ok(self.foreign_type(&format!("{name}{WITH}a function `{word}` of its own")));
        }
        if let Some((_, ty)) = self.shapes.iter().find(|(held, _)| held == name) {
            let ty = ty.clone();
            return Ok(self.opened(&ty));
        }
        if self.open.iter().any(|held| held == name) {
            if self.checked() && self.generics.is_empty() && self.open.last() == Some(&name.into())
            {
                return Ok(Type::Itself(name.into()));
            }
            return Err(refusal(*own, &format!("`{name}` holds itself")));
        }
        if own.has_error() {
            return Err(refusal(*own, &format!("formal cannot parse `{name}`")));
        }
        if let Some(why) = self.syntax.altered(name, *own) {
            return Err(refusal(*own, &why));
        }
        for word in &self.syntax.language.skipped {
            if !self.owned(Some(name), word).is_empty() || self.unread_impl(Some(name), word) {
                self.unlike.push((*own, name.to_string(), word.clone()));
            }
        }
        let form = self.syntax.form(*own).ok_or_else(|| self.unknown(*own))?;
        self.open.push(name.to_string());
        let scope = std::mem::take(&mut self.frame.scope);
        let from = std::mem::replace(&mut self.from, self.syntax.module_of(*own));
        let parameters = if matches!(form.kind, "record" | "choice") {
            self.parameters(*own)?
        } else {
            Vec::new()
        };
        let generics = std::mem::replace(&mut self.generics, parameters);
        let ty = match form.kind {
            "alias" => form
                .part("type")
                .ok_or_else(|| self.unknown(*own))
                .and_then(|ty| self.ty(ty))
                .map(|ty| match form.setting("named") {
                    Some(_) => Type::Named(name.into(), Box::new(ty)),
                    None => ty,
                }),
            _ => self.shape(name, *own, form),
        };
        self.frame.scope = scope;
        self.from = from;
        self.generics = generics;
        self.open.pop();
        let ty = ty?;
        self.shapes.push((name.to_string(), ty.clone()));
        self.types.close_circle(name, &ty);
        Ok(self.opened(&ty))
    }

    fn opened(&mut self, ty: &Type) -> Type {
        let Type::Shape(shape) = ty else {
            return ty.clone();
        };
        let types: Vec<Type> = shape.parameters.iter().map(|_| self.types.open()).collect();
        ty.filled(&shape.parameters, &types)
    }

    fn shape(&mut self, name: &str, node: Node<'t>, form: &Form<'t>) -> Outcome<Type> {
        let record = form.kind == "record";
        let mut variants = Vec::new();
        let mut hidden = Vec::new();
        let mut values = Vec::new();
        if record
            && self.language.setting("record") == Some("marked")
            && self.syntax.beside(node).next().is_none()
        {
            return Err(refusal(node, &format!("`{name}` is not a plain record")));
        }
        if record {
            variants.push(Variant {
                name: name.to_string(),
                fields: self.fields(form, Some(&mut hidden))?,
            });
        } else {
            for item in form.part("body").map_or_else(Vec::new, Syntax::children) {
                let item = self.syntax.plain(item);
                let form = self.syntax.form(item).ok_or_else(|| self.unknown(item))?;
                match form.kind {
                    "variant" => {
                        let name = form.part("name").ok_or_else(|| self.unknown(item))?;
                        if let Some(value) = form.part("value") {
                            let value = self.syntax.text(value);
                            if values.contains(&value) {
                                return Err(refusal(item, "two members share a value"));
                            }
                            values.push(value);
                        }
                        variants.push(Variant {
                            name: self.syntax.text(name).to_string(),
                            fields: self.fields(form, None)?,
                        });
                    }
                    _ => self.member(item, form)?,
                }
            }
            if variants.is_empty() {
                return Err(self.unknown(node));
            }
        }
        if variants.len() > MOST_CASES && variants.iter().any(|held| !held.fields.is_empty()) {
            let what =
                format!("`{name}` has more cases than Lean allows for a type that holds values");
            return Err(refusal(node, &what));
        }
        for variant in &mut variants {
            for (_, ty) in &mut variant.fields {
                *ty = self.types.resolved(ty);
            }
        }
        let derives = |word: &str| {
            self.syntax.beside(node).any(|held| {
                let text = self.syntax.text(held);
                text.contains("derive(")
                    && text
                        .split(|letter: char| !letter.is_alphanumeric())
                        .any(|held| held == word)
            })
        };
        let equality = self.language.setting("equality");
        let equal = equality.is_none_or(derives);
        let ordered = self.language.setting("ordering").is_some_and(derives);
        Ok(Type::Shape(Rc::new(Shape {
            name: name.to_string(),
            record,
            equal,
            ordered,
            mark: if !record && clashes(name, &variants) {
                '\''
            } else {
                '.'
            },
            variants,
            hidden,
            lends: if record {
                self.lent_fields(node)
            } else {
                Vec::new()
            },
            arguments: self.generics.iter().map(|(_, ty)| ty.clone()).collect(),
            parameters: self
                .generics
                .iter()
                .map(|(name, _)| (*name).to_string())
                .collect(),
        })))
    }

    fn member(&self, node: Node<'t>, form: &Form<'t>) -> Outcome<()> {
        match form.kind {
            "skip" => Ok(()),
            "function" => {
                let name = form.part("name").map(|name| self.syntax.text(name));
                match name {
                    Some(name) if !name.starts_with("__") => Ok(()),
                    _ => Err(self.unknown(node)),
                }
            }
            _ => Err(self.unknown(node)),
        }
    }

    fn circled(node: Node<'t>, ty: Type) -> Outcome<Type> {
        let plain = match &ty {
            Type::Itself(_) => true,
            Type::Option(inner) | Type::List(inner) => {
                matches!(**inner, Type::Itself(_)) || !inner.holds_itself()
            }
            _ => !ty.holds_itself(),
        };
        plain.then_some(ty).ok_or_else(|| {
            refusal(
                node,
                "formal models a type that holds itself only directly, in an `Option` or in a list",
            )
        })
    }

    fn fields(
        &mut self,
        form: &Form<'t>,
        mut hidden: Option<&mut Vec<String>>,
    ) -> Outcome<Vec<(String, Type)>> {
        let mut fields = Vec::new();
        for (at, item) in form.all("item").enumerate() {
            let ty = self.ty(item)?;
            fields.push((format!("x{at}"), Self::circled(item, ty)?));
        }
        for item in form.part("body").map_or_else(Vec::new, Syntax::children) {
            let item = self.syntax.plain(item);
            let form = self.syntax.form(item).ok_or_else(|| self.unknown(item))?;
            if form.kind == "embedded" {
                let name = form.part("name").ok_or_else(|| self.unknown(item))?;
                let own = self.syntax.text(name).to_string();
                let ty = match form.part("outside") {
                    Some(_) => None,
                    None => self.ty(name).ok(),
                };
                let pointer = form.part("pointer").is_some();
                match (ty, hidden.as_deref_mut()) {
                    (Some(ty), _) if pointer => fields.push((own, Type::Option(Box::new(ty)))),
                    (Some(ty), _) => fields.push((own, ty)),
                    (None, Some(hidden)) => hidden.push(own),
                    (None, None) => return Err(self.unknown(item)),
                }
                continue;
            }
            if form.kind != "field" {
                self.member(item, form)?;
                continue;
            }
            let held = form.part("type").ok_or_else(|| self.unknown(item))?;
            let ty = self.ty(held).and_then(|ty| Self::circled(held, ty));
            let names: Vec<Node<'t>> = form.all("name").collect();
            if names.is_empty() {
                return Err(self.unknown(item));
            }
            let names = names
                .into_iter()
                .map(|name| self.syntax.text(name).to_string());
            match (ty, hidden.as_deref_mut()) {
                (Ok(ty), _) => fields.extend(names.map(|name| (name, ty.clone()))),
                (Err(_), Some(hidden)) => hidden.extend(names),
                (Err(why), None) => return Err(why),
            }
        }
        Ok(fields)
    }

    pub(super) fn owner(&self, function: Node<'t>) -> Option<Node<'t>> {
        let receiver = self
            .syntax
            .form(function)
            .and_then(|form| form.part("receiver"));
        if let Some(receiver) = receiver {
            let ty = Syntax::children(receiver)
                .first()
                .and_then(|child| self.syntax.form(*child))
                .and_then(|form| form.part("type"))?;
            let pointed = self.syntax.form(ty).and_then(|form| form.part("item"));
            return pointed.or(Some(ty));
        }
        let mut above = function.parent();
        while let Some(node) = above {
            match self.syntax.form(node) {
                Some(form) if matches!(form.kind, "owner" | "record" | "choice") => {
                    return form.part("name");
                }
                Some(form) if form.kind == "function" && self.syntax.has_modules() => return None,
                _ => {}
            }
            above = node.parent();
        }
        None
    }

    pub(super) fn owned(&self, owner: Option<&str>, name: &str) -> Vec<Node<'t>> {
        let modules = self.syntax.has_modules();
        let (true, Some(owner)) = (modules, owner) else {
            return self
                .functions(name)
                .into_iter()
                .filter(|node| self.owner(*node).map(|held| self.syntax.text(held)) == owner)
                .collect();
        };
        let home = self.homes.get(owner);
        let kinds = ["record", "choice", "alias"];
        let methods = self.syntax.named("function", name).into_iter();
        methods
            .filter(|node| {
                let held = self.owner(*node).map(|held| self.syntax.text(held));
                let from = self.syntax.module_of(*node);
                held.is_some_and(|held| {
                    let types = self.syntax.items(&kinds, &from, held);
                    match types.as_slice() {
                        [ty] => Some(&ty.id()) == home,
                        _ => false,
                    }
                })
            })
            .collect()
    }

    pub(super) fn unread_impl(&self, owner: Option<&str>, name: &str) -> bool {
        self.syntax.named("function", name).iter().any(|function| {
            let mut around = std::iter::successors(function.parent(), Node::parent);
            let written = around.find(|node| matches!(node.kind(), "impl_item" | "function_item"));
            let written = written.filter(|node| node.kind() == "impl_item");
            let Some(written) = written.filter(|node| self.syntax.form(*node).is_none()) else {
                return false;
            };
            let ty = written.child_by_field_name("type");
            let text = ty.map_or("", |ty| self.syntax.text(ty));
            let mut words = text.split(|letter: char| !letter.is_alphanumeric() && letter != '_');
            owner.is_none_or(|owner| words.any(|word| word == owner))
        })
    }

    pub(super) fn equal(&mut self, node: Node<'t>, ty: &Type) -> Outcome<()> {
        match self.types.settled(ty, self.integer) {
            Some(ty) if ty.hidden().is_some() => {
                let name = ty.hidden().unwrap_or_default();
                Err(refusal(
                    node,
                    &format!("formal cannot model the type of the field `{name}`"),
                ))
            }
            Some(ty) if !ty.equal() => Err(refusal(
                node,
                &format!(
                    "the code decides itself when two values of {} are equal",
                    ty.lean()
                ),
            )),
            _ => Ok(()),
        }
    }

    pub(super) fn get(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let (Some(from), Some(name)) = (form.part("value"), form.part("name")) else {
            return Err(self.unknown(node));
        };
        let name = self.syntax.text(name);
        let held = self.syntax.text(from);
        if let Some(value) = self.outer(node) {
            if value == "fault" {
                return Ok(self.raised());
            }
            let value = value.to_string();
            self.read.extend(value.parse::<i128>());
            return Ok(Value {
                text: if value.starts_with('-') {
                    format!("({value})")
                } else {
                    value
                },
                ty: self.types.number(),
            });
        }
        if self
            .syntax
            .form(from)
            .is_some_and(|form| form.kind == "name")
            && self.find(held).is_none()
            && !self.frame.locals.contains(&held)
            && self.declares(held)
        {
            return self.build(node, held, Some(name), &[]);
        }
        let value = self.value(from)?;
        let value = self.pointed(value);
        let value = self.promoted(node, value, name)?;
        self.field(node, &value, name)
    }

    pub(super) fn holds(&self, ty: &Type, name: &str) -> bool {
        let owner = self.types.name(ty);
        let field = match self.types.head(ty) {
            Type::Shape(shape) => {
                let hidden = shape.hidden.iter().any(|held| held == name);
                hidden || shape.fields().iter().any(|(held, _)| held == name)
            }
            _ => false,
        };
        field || !self.owned(owner.as_deref(), name).is_empty()
    }

    pub(super) fn promoted(&mut self, node: Node<'t>, value: Value, name: &str) -> Outcome<Value> {
        if self.holds(&value.ty, name) {
            return Ok(value);
        }
        if self.language.setting("embedded") != Some("promoted") {
            return match self.dereferenced(node, &value)? {
                Some(inner) => self.promoted(node, inner, name),
                None => Ok(value),
            };
        }
        let mut level = vec![(Vec::new(), value.ty.clone())];
        while !level.is_empty() {
            let mut below = Vec::new();
            let mut unknown = None;
            for (path, ty) in &level {
                let owner = self.types.name(ty);
                let (known, hidden) = self.embedded(owner.as_deref(), ty);
                unknown = unknown.or(hidden);
                below.extend(known.into_iter().map(|(field, ty)| {
                    let mut path = path.clone();
                    path.push(field);
                    (path, ty)
                }));
            }
            let mut found = below.iter().filter(|(_, ty)| self.holds(ty, name));
            match (found.next(), found.next(), unknown) {
                (Some((path, _)), None, _) => {
                    let path = path.clone();
                    let mut value = value;
                    for field in path {
                        value = self.field(node, &value, &field)?;
                        value = self.pointed(value);
                    }
                    return Ok(value);
                }
                (Some(_), Some(_), _) => return Err(self.unknown(node)),
                (None, _, Some(field)) => {
                    return Err(refusal(
                        node,
                        &format!("formal cannot model the type of the field `{field}`"),
                    ));
                }
                (None, _, None) => level = below,
            }
        }
        Ok(value)
    }

    fn embedded(&self, owner: Option<&str>, ty: &Type) -> (Vec<(String, Type)>, Option<String>) {
        let Type::Shape(shape) = self.types.head(ty) else {
            return (Vec::new(), None);
        };
        let mut names = Vec::new();
        for node in owner.map_or_else(Vec::new, |owner| self.syntax.named("record", owner)) {
            let body = self.syntax.form(node).and_then(|form| form.part("body"));
            for item in body.map_or_else(Vec::new, Syntax::children) {
                let form = self.syntax.form(item);
                let form = form.filter(|form| form.kind == "embedded");
                names.extend(form.and_then(|form| form.part("name")));
            }
        }
        let names: Vec<&str> = names
            .into_iter()
            .map(|name| self.syntax.text(name))
            .collect();
        let fields = shape.fields().iter();
        let known = fields
            .filter(|(name, _)| names.contains(&name.as_str()))
            .map(|(name, ty)| match self.types.head(ty) {
                Type::Option(inner) => (name.clone(), *inner),
                _ => (name.clone(), ty.clone()),
            })
            .collect();
        let hidden = shape.hidden.iter();
        let mut hidden = hidden.filter(|name| names.contains(&name.as_str()));
        (known, hidden.next().cloned())
    }

    pub(super) fn pointed(&mut self, value: Value) -> Value {
        match self.types.head(&value.ty) {
            Type::Option(item) if self.pointers() => match self.again(&value.text) {
                Some(text) => Value { text, ty: *item },
                None => self.bind(&value.text, *item),
            },
            _ => value,
        }
    }

    fn again(&self, pointer: &str) -> Option<String> {
        let root = pointer.split('.').next().unwrap_or(pointer);
        let mutable = format!("let mut {root} ");
        if self.frame.changed.iter().any(|name| escaped(name) == root)
            || self
                .frame
                .lines
                .iter()
                .any(|(_, line)| line.starts_with(&mutable))
        {
            return None;
        }
        let mut depth = self.frame.depth;
        for (at, line) in self.frame.lines.iter().rev() {
            if *at > depth {
                continue;
            }
            depth = *at;
            let read = line
                .strip_prefix("let ")
                .and_then(|rest| rest.split_once(" ← "));
            if let Some((name, from)) = read
                && from == pointer
            {
                return Some(name.to_string());
            }
        }
        None
    }

    pub(super) fn pointers(&self) -> bool {
        self.language.setting("pointers") == Some("option")
    }

    fn field(&mut self, node: Node<'t>, value: &Value, name: &str) -> Outcome<Value> {
        self.alone(node, value, name)?;
        let head = self.types.head(&value.ty);
        if let Type::Shape(shape) = &head
            && let Some((name, ty)) = shape.fields().iter().find(|(held, _)| held == name)
        {
            return Ok(Value {
                text: format!("{}.{}", value.text, escaped(name)),
                ty: ty.clone(),
            });
        }
        let why = match &head {
            Type::Option(_) if self.pointers() => {
                "other code can see what this line changes through a pointer".to_string()
            }
            Type::Shape(shape) if shape.hidden.iter().any(|held| held == name) => {
                format!("formal cannot model the type of the field `{name}`")
            }
            _ => format!("formal does not know the field `{name}` here"),
        };
        Err(refusal(node, &why))
    }

    pub(super) fn at(&mut self, node: Node<'t>, value: &Value, at: usize) -> Outcome<Value> {
        self.field(node, value, &format!("x{at}"))
    }

    fn cased(&self, node: Node<'t>, ty: Node<'t>) -> Outcome<(String, Option<String>)> {
        let text = |node: Node<'t>| self.syntax.text(node).to_string();
        let through = self.lone_case(node, self.syntax.text(ty))?;
        match self.syntax.form(ty) {
            _ if through.is_some() => {
                let (owner, case) = through.unzip();
                Ok((owner.unwrap_or_default(), case))
            }
            Some(form) if form.kind == "case" => match (form.part("type"), form.part("name")) {
                (Some(ty), Some(name)) => Ok((text(ty), Some(text(name)))),
                _ => Err(self.unknown(node)),
            },
            _ => Ok((text(ty), None)),
        }
    }

    pub(super) fn lone_case(
        &self,
        node: Node<'t>,
        name: &str,
    ) -> Outcome<Option<(String, String)>> {
        if !self.syntax.has_modules() {
            return Ok(None);
        }
        let found = self.syntax.imported_case(&self.from, name);
        let kinds = ["record", "choice", "constant", "function", "shortened"];
        if found.is_some() && !self.look(&kinds, name).is_empty() {
            return Err(self.unknown(node));
        }
        Ok(found)
    }

    pub(super) fn made(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let ty = form.part("type").ok_or_else(|| self.unknown(node))?;
        let entries: Vec<Node<'t>> = form.all("entry").collect();
        let (name, variant) = self.cased(node, ty)?;
        let (name, variant) = (name.as_str(), variant.as_deref());
        if let Some(base) = form.part("base") {
            let base = self.value(base)?;
            let ty = self.known(node, name)?;
            self.hands_over(node, &ty)?;
            self.same(node, &base.ty, &ty)?;
            let base = self.held(base);
            let mut texts = Vec::new();
            for (name, value) in self.entries(&entries)? {
                let name = name.ok_or_else(|| self.unknown(node))?;
                let held = self.field(node, &base, &name)?;
                self.same(node, &held.ty, &value.ty)?;
                texts.push(format!("{} := {}", escaped(&name), value.text));
            }
            return Ok(Value {
                text: format!("{{ {} with {} }}", base.text, texts.join(", ")),
                ty,
            });
        }
        self.build(node, name, variant, &entries)
    }

    fn entries(&mut self, nodes: &[Node<'t>]) -> Outcome<Vec<(Option<String>, Value)>> {
        let mut names = Vec::new();
        let mut parts = Vec::new();
        for node in nodes {
            match self.syntax.form(*node) {
                Some(form) if form.kind == "entry" => {
                    let name = form.part("name");
                    let value = form.part("value").or(name);
                    names.push(name.map(|name| self.syntax.text(name).to_string()));
                    parts.push(value.ok_or_else(|| self.unknown(*node))?);
                }
                _ => {
                    names.push(None);
                    parts.push(*node);
                }
            }
        }
        Ok(names.into_iter().zip(self.values(&parts)?).collect())
    }

    pub(super) fn build(
        &mut self,
        node: Node<'t>,
        name: &str,
        variant: Option<&str>,
        entries: &[Node<'t>],
    ) -> Outcome<Value> {
        let ty = self.known(node, name)?;
        if let (Type::Named(..), Type::List(item)) = (&ty, self.types.head(&ty)) {
            let mut texts = Vec::new();
            for (name, value) in self.entries(entries)? {
                if name.is_some() {
                    return Err(self.unknown(node));
                }
                self.same(node, &value.ty, &item)?;
                texts.push(value.text);
            }
            self.new.push(node.id());
            let text = format!("[{}]", texts.join(", "));
            return Ok(Value { text, ty });
        }
        let Type::Shape(shape) = self.types.head(&ty) else {
            return Err(self.unknown(node));
        };
        let fields = match variant {
            Some(variant) => shape.variant(variant).map(|held| held.fields.as_slice()),
            None => shape.record.then(|| shape.fields()),
        };
        let fields = fields.ok_or_else(|| self.unknown(node))?;
        self.hands_over(node, &ty)?;
        let mut given: Vec<Option<Value>> = fields.iter().map(|_| None).collect();
        if !shape.hidden.is_empty() {
            return Err(refusal(
                node,
                &format!("formal cannot model the field `{}`", shape.hidden[0]),
            ));
        }
        for (at, (name, value)) in self.entries(entries)?.into_iter().enumerate() {
            let at = match name {
                Some(name) => fields.iter().position(|(held, _)| *held == name),
                None => Some(at),
            };
            let Some(at) = at.filter(|at| given.get(*at).is_some_and(Option::is_none)) else {
                return Err(self.unknown(node));
            };
            let value = self.behind(node, value, &fields[at].1)?;
            let value = self.coerced(value, &fields[at].1);
            self.same(node, &value.ty, &fields[at].1)?;
            given[at] = Some(value);
        }
        let mut texts = Vec::new();
        for (value, (_, ty)) in given.into_iter().zip(fields) {
            let value = match value {
                Some(value) => value.text,
                None if self.language.setting("missing") == Some("zero") => ty
                    .zero()
                    .ok_or_else(|| refusal(node, "formal does not know a value left out here"))?,
                None => return Err(refusal(node, "a value is left out here")),
            };
            texts.push(value);
        }
        let text = self.assembled(&ty, variant, texts);
        Ok(Value { text, ty })
    }

    pub(super) fn assembled(
        &mut self,
        ty: &Type,
        variant: Option<&str>,
        texts: Vec<String>,
    ) -> String {
        let Type::Shape(shape) = self.types.head(ty) else {
            return String::new();
        };
        let own = typed(&shape.name);
        match variant {
            Some(variant) if texts.is_empty() && shape.arguments.is_empty() => {
                format!("{own}.{}", escaped(variant))
            }
            Some(variant) if texts.is_empty() => {
                let held = self.lean_type(ty);
                format!("({own}.{} : {held})", escaped(variant))
            }
            Some(variant) => format!("({own}.{} {})", escaped(variant), texts.join(" ")),
            None => {
                let texts: Vec<String> = shape
                    .fields()
                    .iter()
                    .zip(texts)
                    .map(|((name, _), text)| format!("{} := {text}", escaped(name)))
                    .collect();
                let held = if shape.arguments.is_empty() {
                    own
                } else {
                    self.lean_type(ty)
                };
                format!("({{ {} }} : {held})", texts.join(", "))
            }
        }
    }

    pub(super) fn place(&mut self, node: Node<'t>) -> Outcome<Place<'t>> {
        let node = self.syntax.plain(node);
        let form = self.syntax.form(node).ok_or_else(|| self.unknown(node))?;
        if form.kind == "name" {
            let name = self.syntax.text(node);
            return Ok(Place {
                name,
                path: Vec::new(),
                value: self.variable(node, name)?,
            });
        }
        if form.kind == "item" {
            return self.item_place(node, form);
        }
        if form.kind == "slice" && self.checked() {
            return self.slice_place(node, form);
        }
        if let Some(place) = self.reference_place(node)? {
            return Ok(place);
        }
        let at = form
            .part("at")
            .map(|at| format!("x{}", self.syntax.text(at)));
        let name = form
            .part("name")
            .map(|name| self.syntax.text(name).to_string())
            .or(at);
        let (Some(from), Some(name)) = (form.part("value"), name) else {
            return Err(self.unknown(node));
        };
        if !matches!(form.kind, "get" | "part") {
            return Err(self.unknown(node));
        }
        if self.language.setting("objects") == Some("shared") {
            return Err(refusal(
                node,
                "other names can hold the object that this line changes",
            ));
        }
        let mut place = self.place(from)?;
        if self.is_lent_field(&place.value.ty, &name) && Self::is_replaced(node) {
            return Err(self.unknown(node));
        }
        place.value = self.field(node, &place.value, &name)?;
        place.path.push(Step::Field(escaped(&name)));
        Ok(place)
    }

    fn item_place(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Place<'t>> {
        let (Some(from), Some(at)) = (form.part("value"), form.part("at")) else {
            return Err(self.unknown(node));
        };
        let mut place = self.place(from)?;
        if self.language.setting("lists").is_some() && !place.path.is_empty() {
            return Err(refusal(
                node,
                "another name can hold the list that this line changes",
            ));
        }
        let item = self.types.open();
        let list = Type::List(Box::new(item.clone()));
        self.same(node, &place.value.ty, &list)?;
        let at = self.value(at)?;
        self.integer(node, &at)?;
        let text = self.index(&place.value.text, &at.text);
        let at = self.held(Value { text, ty: at.ty });
        let found = format!("(Lang.item {} {})", place.value.text, at.text);
        place.value = self.bind(&found, item);
        place.path.push(Step::Item {
            at: at.text,
            held: place.value.text.clone(),
        });
        Ok(place)
    }

    pub(super) fn shaped(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        subject: &Value,
        found: &mut Vec<(&'t str, Value)>,
    ) -> Outcome<Option<String>> {
        let ty = if matches!(form.kind, "case" | "name") {
            node
        } else {
            form.part("type").ok_or_else(|| self.unknown(node))?
        };
        let (name, variant) = self.cased(node, ty)?;
        let (name, variant) = (name.as_str(), variant.as_deref());
        let ty = self.known(node, name)?;
        self.same(node, &subject.ty, &ty)?;
        let Type::Shape(shape) = &ty else {
            return Err(self.unknown(node));
        };
        let shape = Rc::clone(shape);
        let own = shape.prefix();
        let (fields, whole, test) = match variant {
            None if shape.record => (shape.fields(), subject.text.clone(), None),
            Some(variant) => {
                let held = shape.variant(variant).ok_or_else(|| self.unknown(node))?;
                (
                    held.fields.as_slice(),
                    format!("({own}get{variant} {})", subject.text),
                    Some(format!("({own}is{variant} {})", subject.text)),
                )
            }
            None => return Err(self.unknown(node)),
        };
        let only = shape.variants.len() == 1;
        let mut tests: Vec<String> = test.into_iter().filter(|_| !only).collect();
        let mut items: Vec<Node<'t>> = form.all("item").collect();
        let open = items.last().is_some_and(|last| {
            self.syntax
                .form(*last)
                .is_some_and(|form| form.kind == "rest")
        });
        if open {
            items.pop();
        }
        let positional = !matches!(form.kind, "case" | "name") && form.part("entry").is_none();
        if positional && !open && form.part("rest").is_none() && items.len() != fields.len() {
            return Err(self.unknown(node));
        }
        let mut parts = Vec::new();
        for (at, item) in items.into_iter().enumerate() {
            parts.push((at, Some(item), None));
        }
        for entry in form.all("entry") {
            let entry = self.syntax.plain(entry);
            let form = self.syntax.form(entry).ok_or_else(|| self.unknown(entry))?;
            let name = form.part("name").map(|name| self.syntax.text(name));
            let name = name.ok_or_else(|| self.unknown(entry))?;
            let at = fields
                .iter()
                .position(|(held, _)| held == name)
                .ok_or_else(|| self.unknown(entry))?;
            parts.push((at, form.part("value"), Some(name)));
        }
        for (at, inner, name) in parts {
            let (field, ty) = fields.get(at).ok_or_else(|| self.unknown(node))?;
            let named = inner.is_none_or(|inner| self.syntax.text(inner) != "_");
            if named && shape.lends.contains(field) {
                return Err(self.unknown(node));
            }
            let whole = if shape.record {
                format!("{whole}.{}", escaped(field))
            } else {
                super::types::projection(&whole, at, fields.len())
            };
            let value = Value {
                text: whole,
                ty: ty.clone(),
            };
            match (inner, name) {
                (Some(inner), _) => tests.extend(self.pattern(inner, &value, found)?),
                (None, Some(name)) => self.found(node, name, &value, found)?,
                (None, None) => return Err(self.unknown(node)),
            }
        }
        Ok((!tests.is_empty()).then(|| format!("({})", tests.join(" && "))))
    }
}
