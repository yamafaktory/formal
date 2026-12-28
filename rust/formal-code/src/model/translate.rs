//! The translation of the forms of a function into the lines of a Lean `do` block.

use tree_sitter::Node;

use super::{
    Refusal,
    lean::{
        Definition,
        escaped,
        spec,
    },
    syntax::{
        Form,
        Syntax,
    },
    types::{
        Type,
        Types,
        projection,
        width_of,
    },
};

pub(super) type Outcome<T> = Result<T, Refusal>;

#[derive(Clone)]
pub(super) struct Value {
    pub(super) text: String,
    pub(super) ty: Type,
}

struct Signature<'t> {
    parameters: Vec<(&'t str, Option<Type>)>,
    result: Option<Type>,
    body: Node<'t>,
}

pub(super) struct Frame<'t> {
    pub(super) lines: Vec<(usize, String)>,
    pub(super) depth: usize,
    pub(super) scope: Vec<Held<'t>>,
    pub(super) result: Type,
    pub(super) loops: usize,
    pub(super) switched: bool,
    pub(super) owner: Option<Type>,
    pub(super) locals: Vec<&'t str>,
    pub(super) changed: Vec<&'t str>,
}

pub(super) struct Translator<'s, 't> {
    pub(super) syntax: &'s Syntax<'t>,
    pub(super) language: &'s Form<'t>,
    pub(super) integer: &'static str,
    pub(super) types: Types,
    marked: Vec<Type>,
    fresh: usize,
    pub(super) open: Vec<String>,
    pub(super) shapes: Vec<(String, Type)>,
    done: Vec<(String, Vec<Type>, Type)>,
    read: Vec<i128>,
    definitions: Vec<Definition>,
    pub(super) frame: Frame<'t>,
}

pub(super) struct Held<'t> {
    name: &'t str,
    ty: Type,
    text: String,
}

pub(super) type Way<'a, 's, 't> =
    &'a mut dyn FnMut(&mut Translator<'s, 't>) -> Outcome<Option<Value>>;

impl<'t> Frame<'t> {
    fn new(scope: Vec<Held<'t>>, result: Type) -> Self {
        Self {
            lines: Vec::new(),
            depth: 0,
            scope,
            result,
            loops: 0,
            switched: false,
            owner: None,
            locals: Vec::new(),
            changed: Vec::new(),
        }
    }
}

impl<'s, 't> Translator<'s, 't> {
    pub(super) fn new(syntax: &'s Syntax<'t>) -> Outcome<Self> {
        let language = syntax.form(syntax.root).ok_or_else(|| Refusal {
            line: None,
            what: "formal could not parse the file".to_string(),
        })?;
        Ok(Self {
            syntax,
            language,
            integer: language.setting("integer").unwrap_or("int"),
            types: Types::default(),
            marked: Vec::new(),
            fresh: 0,
            open: Vec::new(),
            shapes: Vec::new(),
            done: Vec::new(),
            read: Vec::new(),
            definitions: Vec::new(),
            frame: Frame::new(Vec::new(), Type::Unit),
        })
    }

    pub(super) fn spec(mut self, file: &str, name: &str) -> Outcome<String> {
        let own = name.rsplit(['.', ':', '#']).next().unwrap_or(name);
        let owner = name[..name.len() - own.len()].trim_end_matches(['.', ':', '#']);
        let owner = owner.rsplit(['.', ':', '#']).next().unwrap_or(owner);
        let mut functions = self.functions(own);
        if !owner.is_empty() {
            functions.retain(|node| {
                self.owner(*node)
                    .is_none_or(|held| self.syntax.text(held) == owner)
            });
        }
        let [node] = functions.as_slice() else {
            let what = if functions.is_empty() {
                self.absent(self.syntax.root, own).map_or_else(
                    || {
                        let also = if self.syntax.root.has_error() {
                            ", and formal cannot parse all of it"
                        } else {
                            ""
                        };
                        format!("{file} has no function `{name}`{also}")
                    },
                    |why| format!("formal cannot translate `{name}`: {why}"),
                )
            } else {
                let names: Vec<String> = functions
                    .iter()
                    .map(|node| self.whole(*node, own))
                    .collect();
                format!(
                    "{file} has {} functions named `{own}`: {}",
                    functions.len(),
                    names.join(", ")
                )
            };
            return Err(Refusal { line: None, what });
        };
        let whole = self.whole(*node, own);
        self.function(self.syntax.text(self.name_of(*node)?), *node)?;
        spec(
            &namespace(&whole),
            &format!("{file} {whole}"),
            &self.definitions,
            &self.shapes,
            &self.read,
        )
        .ok_or_else(|| refusal(*node, "formal translated nothing"))
    }

    fn whole(&self, function: Node<'t>, name: &str) -> String {
        match self.owner(function) {
            Some(owner) => format!("{}.{name}", self.syntax.text(owner)),
            None => name.to_string(),
        }
    }

    fn changes(&self, body: Node<'t>, parameters: &[(&'t str, Option<Type>)]) -> Vec<&'t str> {
        let hoists = self.hoists();
        let mut set: Vec<&'t str> = parameters.iter().map(|(name, _)| *name).collect();
        let mut changed: Vec<&'t str> = Vec::new();
        self.syntax.within(body, &mut |form| {
            for name in self.assigned(form) {
                if form.kind == "assign" && hoists && !set.contains(&name) {
                    set.push(name);
                } else {
                    changed.push(name);
                }
            }
        });
        changed
    }

    fn locals(&self, body: Node<'t>) -> Vec<&'t str> {
        let mut found = Vec::new();
        if self.hoists() {
            self.syntax.within(body, &mut |form| {
                found.extend(self.assigned(form));
                if matches!(form.kind, "each" | "bind") {
                    found.extend(form.part("name").map(|name| self.syntax.text(name)));
                }
            });
        }
        found
    }

    pub(super) fn hoists(&self) -> bool {
        self.language.setting("scope") == Some("function")
    }

    fn assigned(&self, form: &Form<'t>) -> Vec<&'t str> {
        let mut names = Vec::new();
        if matches!(form.kind, "assign" | "update") {
            names.extend(form.part("name").map(|name| self.syntax.text(name)));
            if let Some(pattern) = form.part("pattern") {
                self.leaves(pattern, &mut names);
            }
            let mut place = form.part("place");
            while let Some(node) = place.map(|node| self.syntax.plain(node)) {
                let Some(form) = self.syntax.form(node) else {
                    break;
                };
                if form.kind == "name" {
                    names.push(self.syntax.text(node));
                }
                place = form.part("value");
            }
        }
        names
    }

    fn leaves(&self, node: Node<'t>, names: &mut Vec<&'t str>) {
        if self
            .syntax
            .form(node)
            .is_some_and(|form| form.kind == "name")
        {
            names.push(self.syntax.text(node));
        }
        for child in Syntax::children(node) {
            self.leaves(child, names);
        }
    }

    pub(super) fn defines(&self, name: &str) -> bool {
        let mut found = Vec::new();
        self.named("constant", self.syntax.root, name, &mut found);
        !found.is_empty()
    }

    pub(super) fn functions(&self, name: &str) -> Vec<Node<'t>> {
        let mut found = Vec::new();
        self.named("function", self.syntax.root, name, &mut found);
        found
    }

    pub(super) fn named(&self, kind: &str, node: Node<'t>, name: &str, found: &mut Vec<Node<'t>>) {
        if let Some(form) = self.syntax.form(node)
            && form.kind == kind
            && form.all("name").any(|held| self.syntax.text(held) == name)
        {
            found.push(node);
        }
        for child in Syntax::children(node) {
            self.named(kind, child, name, found);
        }
    }

    fn absent(&self, node: Node<'t>, name: &str) -> Option<String> {
        let named = |part: &str| {
            node.child_by_field_name(part)
                .is_some_and(|held| self.syntax.text(held) == name)
        };
        if named("name") && node.child_by_field_name("body").is_some() {
            return Some(self.syntax.reason_within(node).unwrap_or_else(|| {
                "formal does not translate this kind of function yet".to_string()
            }));
        }
        Syntax::children(node)
            .into_iter()
            .find_map(|child| self.absent(child, name))
    }

    fn name_of(&self, node: Node<'t>) -> Outcome<Node<'t>> {
        self.need(node, "name")
    }

    fn need(&self, node: Node<'t>, part: &str) -> Outcome<Node<'t>> {
        self.syntax
            .form(node)
            .and_then(|form| form.part(part))
            .ok_or_else(|| self.unknown(node))
    }

    pub(super) fn unknown(&self, node: Node<'t>) -> Refusal {
        let text = self.syntax.text(node);
        let first = text.lines().next().unwrap_or_default();
        let short: String = first.chars().take(60).collect();
        let more = if short.len() < text.len() { "…" } else { "" };
        let why = self
            .syntax
            .reason(node)
            .map_or_else(String::new, |why| format!(": {why}"));
        refusal(
            node,
            &format!("formal cannot translate `{short}{more}`{why}"),
        )
    }

    fn signature(&mut self, node: Node<'t>) -> Outcome<Signature<'t>> {
        let form = self.syntax.form(node).ok_or_else(|| self.unknown(node))?;
        let mut parameters = Vec::new();
        let lists = form
            .part("receiver")
            .into_iter()
            .chain(form.part("parameters"));
        for list in lists {
            for (at, child) in Syntax::children(list).into_iter().enumerate() {
                let own = match self.syntax.form(child) {
                    Some(held) if held.kind == "receiver" => Some("self"),
                    Some(held) if held.kind == "name" && at == 0 => {
                        (self.language.setting("receiver") == Some("first"))
                            .then(|| self.syntax.text(child))
                    }
                    _ => None,
                };
                if let (Some(name), Some(owner)) = (own, self.frame.owner.clone()) {
                    parameters.push((name, Some(owner)));
                    continue;
                }
                let (names, ty) = match self.syntax.form(child) {
                    Some(held) if held.kind == "parameter" => {
                        (held.all("name").collect::<Vec<_>>(), held.part("type"))
                    }
                    Some(held) if held.kind == "name" => (vec![child], None),
                    _ => return Err(self.unknown(child)),
                };
                for name in names {
                    let ty = ty.map(|ty| self.ty(ty)).transpose()?;
                    parameters.push((self.syntax.text(name), ty));
                }
            }
        }
        Ok(Signature {
            parameters,
            result: form.part("result").map(|ty| self.ty(ty)).transpose()?,
            body: form.part("body").ok_or_else(|| self.unknown(node))?,
        })
    }

    fn function(&mut self, name: &'t str, node: Node<'t>) -> Outcome<()> {
        let lean = self.whole(node, name).replace('.', "_");
        if self.open.contains(&lean) {
            return Err(refusal(
                node,
                &format!("`{name}` calls itself, and formal cannot show that it ends"),
            ));
        }
        if node.has_error() {
            return Err(refusal(node, &format!("formal cannot parse `{name}`")));
        }
        if let Some(why) = self.syntax.altered(name, node) {
            return Err(refusal(node, &why));
        }
        let owner = match self.owner(node) {
            Some(owner) => Some(self.ty(owner)?),
            None => None,
        };
        let before = std::mem::replace(&mut self.frame.owner, owner.clone());
        let signature = self.signature(node);
        self.frame.owner = before;
        let signature = signature?;
        let changed = self.changes(signature.body, &signature.parameters);
        let locals = self.locals(signature.body);
        let parameters: Vec<(&'t str, Type)> = signature
            .parameters
            .into_iter()
            .map(|(name, ty)| (name, ty.unwrap_or_else(|| self.types.open())))
            .collect();
        let result = match signature.result {
            Some(ty) => ty,
            None if self.language.setting("result") == Some("unit") => Type::Unit,
            None => self.types.open(),
        };
        let scope = parameters.iter().map(|(name, ty)| Held {
            name,
            ty: ty.clone(),
            text: escaped(name),
        });
        let frame = Frame {
            owner,
            locals,
            changed,
            ..Frame::new(scope.collect(), result.clone())
        };
        let saved = std::mem::replace(&mut self.frame, frame);
        self.open.push(lean.clone());
        let value = self.body(signature.body)?;
        match value {
            Some(value) if value.ty == Type::Never => {}
            Some(value) => {
                self.same(signature.body, &value.ty, &result)?;
                self.line(format!("return {}", value.text));
            }
            None => {
                if !self.types.unify(&result, &Type::Unit) {
                    return Err(refusal(node, "a path of the function ends without a value"));
                }
                self.line("return ()".to_string());
            }
        }
        self.open.pop();
        let settle = |types: &Types, at: Node<'t>, what: &str, ty: &Type, integer| {
            types
                .settled(ty, integer)
                .ok_or_else(|| refusal(at, &format!("formal cannot tell the type of {what}")))
        };
        let mut settled = Vec::new();
        for (name, ty) in &parameters {
            let ty = settle(
                &self.types,
                node,
                &format!("the parameter `{name}`"),
                ty,
                self.integer,
            )?;
            settled.push((escaped(name), ty));
        }
        let result = settle(&self.types, node, "the result", &result, self.integer)?;
        let frame = std::mem::replace(&mut self.frame, saved);
        let mut lines = frame.lines;
        for (_, line) in &mut lines {
            *line = self.rendered(line, node)?;
        }
        let changed = frame.changed.iter().map(|name| escaped(name)).collect();
        self.done.push((
            lean.clone(),
            settled.iter().map(|(_, ty)| ty.clone()).collect(),
            result.clone(),
        ));
        self.definitions.push(Definition {
            name: escaped(&lean),
            parameters: settled,
            result,
            lines,
            changed,
        });
        Ok(())
    }

    fn rendered(&self, line: &str, node: Node<'t>) -> Outcome<String> {
        let mut text = String::new();
        let mut rest = line;
        while let Some(at) = rest.find(['⟦', '⟪']) {
            text += &rest[..at];
            let width = rest[at..].starts_with('⟦');
            let inner = &rest[at + '⟦'.len_utf8()..];
            let end = inner.find(['⟧', '⟫']).unwrap_or(inner.len());
            let ty = inner[..end]
                .parse::<usize>()
                .ok()
                .and_then(|at| self.types.settled(&self.marked[at], self.integer))
                .ok_or_else(|| refusal(node, "formal cannot tell the type of each value"))?;
            text += &match &ty {
                Type::Int(name) if width => (*name).to_string(),
                _ => ty.lean(),
            };
            rest = &inner[(end + '⟧'.len_utf8()).min(inner.len())..];
        }
        Ok(text + rest)
    }

    pub(super) fn ty(&mut self, node: Node<'t>) -> Outcome<Type> {
        let node = self.syntax.plain(node);
        let form = self.syntax.form(node).ok_or_else(|| self.unknown(node))?;
        let item = form.part("item");
        let first = self
            .syntax
            .text(node)
            .split(|letter: char| !(letter.is_alphanumeric() || letter == '_'))
            .next()
            .unwrap_or_default();
        if form.kind != "name"
            && !form.setting("is").is_some_and(|is| is == "named")
            && self.declares(first)
        {
            return Err(refusal(
                node,
                &format!("the file gives `{first}` a meaning of its own"),
            ));
        }
        Ok(match form.kind {
            "type" | "name" => match form.setting("is").unwrap_or_else(|| self.syntax.text(node)) {
                "bool" => Type::Bool,
                "unit" => Type::Unit,
                "int" => Type::Int("int"),
                name => match width_of(name) {
                    Some(width) => Type::Int(width.name),
                    None => return self.known(node, name),
                },
            },
            "list_type" => Type::List(Box::new(self.ty(item.ok_or_else(|| self.unknown(node))?)?)),
            "tuple_type" => {
                let items: Vec<Node<'t>> = form.all("item").collect();
                let items: Outcome<Vec<Type>> =
                    items.into_iter().map(|item| self.ty(item)).collect();
                Type::Tuple(items?)
            }
            "option_type" => {
                Type::Option(Box::new(self.ty(item.ok_or_else(|| self.unknown(node))?)?))
            }
            _ => return Err(self.unknown(node)),
        })
    }

    pub(super) fn line(&mut self, text: String) {
        self.frame.lines.push((self.frame.depth, text));
    }

    fn mark(&mut self, ty: &Type, open: char, close: char) -> String {
        self.marked.push(ty.clone());
        format!("{open}{}{close}", self.marked.len() - 1)
    }

    fn width(&mut self, ty: &Type) -> String {
        self.mark(ty, '⟦', '⟧')
    }

    pub(super) fn lean_type(&mut self, ty: &Type) -> String {
        self.mark(ty, '⟪', '⟫')
    }

    fn bind(&mut self, action: &str, ty: Type) -> Value {
        self.fresh += 1;
        let name = format!("v'{}", self.fresh);
        self.line(format!("let {name} ← {action}"));
        Value { text: name, ty }
    }

    pub(super) fn same(&mut self, node: Node<'t>, left: &Type, right: &Type) -> Outcome<()> {
        if self.types.unify(left, right) {
            Ok(())
        } else {
            Err(refusal(
                node,
                &format!("formal cannot match the types in `{}`", self.short(node)),
            ))
        }
    }

    fn short(&self, node: Node<'t>) -> String {
        let text = self.syntax.text(node);
        text.lines()
            .next()
            .unwrap_or_default()
            .chars()
            .take(60)
            .collect()
    }

    fn integer(&mut self, node: Node<'t>, value: &Value) -> Outcome<()> {
        let number = self.types.number();
        self.same(node, &value.ty, &number)
    }

    fn block(&mut self, node: Node<'t>, wanted: bool) -> Outcome<Option<Value>> {
        let kept = self.frame.scope.len();
        let value = self.inside(node, wanted)?;
        self.frame.scope.truncate(kept);
        Ok(value)
    }

    fn body(&mut self, node: Node<'t>) -> Outcome<Option<Value>> {
        let tail =
            self.language.setting("tail") == Some("value") && self.frame.result != Type::Unit;
        self.block(node, tail)
    }

    pub(super) fn inside(&mut self, node: Node<'t>, wanted: bool) -> Outcome<Option<Value>> {
        let node = self.syntax.plain(node);
        let Some(form) = self.syntax.form(node) else {
            return Err(self.unknown(node));
        };
        if form.kind != "block" {
            return self.last(node, wanted);
        }
        let children = Syntax::children(node);
        let Some((last, before)) = children.split_last() else {
            return Ok(None);
        };
        for child in before {
            if self.last(*child, false)?.is_some() {
                return Ok(Some(never()));
            }
        }
        self.last(*last, wanted)
    }

    pub(super) fn last(&mut self, node: Node<'t>, wanted: bool) -> Outcome<Option<Value>> {
        let node = self.syntax.plain(node);
        let Some(form) = self.syntax.form(node) else {
            return Err(self.unknown(node));
        };
        match form.kind {
            "skip" | "constant" | "function" => Ok(None),
            "block" => self.block(node, wanted),
            "let" => self.declare(node, form).map(|()| None),
            "assign" => self.assign(node, form).map(|()| None),
            "update" => self.update(node, form).map(|()| None),
            "discard" => {
                let value = form.part("value").ok_or_else(|| self.unknown(node))?;
                self.last(value, false)
            }
            "if" => self.branch(node, form, wanted),
            "match" => self.matched(node, form, wanted),
            "each" => self.each(node, form).map(|()| None),
            "return" => {
                let value = match form.part("value") {
                    Some(value) => self.value(value)?,
                    None => unit(),
                };
                let result = self.frame.result.clone();
                self.same(node, &value.ty, &result)?;
                self.line(format!("return {}", value.text));
                Ok(Some(never()))
            }
            "stop" => {
                self.builtin(node, form)?;
                self.line("none".to_string());
                Ok(Some(never()))
            }
            "break" | "continue"
                if self.frame.loops > 0 && !(self.frame.switched && form.kind == "break") =>
            {
                self.line(form.kind.to_string());
                Ok(Some(never()))
            }
            _ => {
                let value = self.value(node)?;
                Ok(wanted.then_some(value))
            }
        }
    }

    fn declare(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<()> {
        let value = match (form.part("value"), form.part("type")) {
            (Some(value), _) => self.value(value)?,
            (None, Some(ty)) if self.language.setting("missing") == Some("zero") => {
                let ty = self.ty(ty)?;
                let text = ty.zero().ok_or_else(|| self.unknown(node))?;
                Value { text, ty }
            }
            _ => return Err(self.unknown(node)),
        };
        if let Some(ty) = form.part("type") {
            let ty = self.ty(ty)?;
            self.same(node, &value.ty, &ty)?;
        }
        match (form.part("name"), form.part("pattern")) {
            (Some(name), None) => {
                self.introduce(self.syntax.text(name), &value);
                Ok(())
            }
            (None, Some(pattern)) => self.unpack(node, pattern, value, form.part("else")),
            _ => Err(self.unknown(node)),
        }
    }

    pub(super) fn introduce(&mut self, name: &'t str, value: &Value) {
        let ty = self.lean_type(&value.ty);
        let word = if self.frame.changed.contains(&name) {
            "let mut"
        } else {
            "let"
        };
        let text = if self.frame.scope.iter().any(|held| held.name == name) {
            self.fresh += 1;
            let plain = escaped(name);
            match plain.strip_suffix('»') {
                Some(inner) => format!("{inner}'{}»", self.fresh),
                None => format!("{plain}'{}", self.fresh),
            }
        } else {
            escaped(name)
        };
        self.line(format!("{word} {text} : {ty} := {}", value.text));
        self.frame.scope.push(Held {
            name,
            ty: value.ty.clone(),
            text,
        });
    }

    fn assign(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<()> {
        let value = self.value(form.part("value").ok_or_else(|| self.unknown(node))?)?;
        if let Some(ty) = form.part("type") {
            let ty = self.ty(ty)?;
            self.same(node, &value.ty, &ty)?;
        }
        if let Some(place) = form.part("place") {
            let place = self.place(place)?;
            self.same(node, &value.ty, &place.value.ty)?;
            let root = self.variable(node, place.name)?;
            self.line(format!(
                "{} := {}",
                root.text,
                place.with(&root.text, &value.text)
            ));
            return Ok(());
        }
        match (form.part("name"), form.part("pattern")) {
            (Some(name), None) => self.set(node, self.syntax.text(name), &value),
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

    fn set(&mut self, node: Node<'t>, name: &'t str, value: &Value) -> Outcome<()> {
        if self.hoists() && self.find(name).is_none() {
            self.introduce(name, value);
            return Ok(());
        }
        let held = self.variable(node, name)?;
        self.same(node, &value.ty, &held.ty)?;
        self.line(format!("{} := {}", held.text, value.text));
        Ok(())
    }

    fn update(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<()> {
        let place = form.part("name").or(form.part("place"));
        let place = self.place(place.ok_or_else(|| self.unknown(node))?)?;
        let left = place.value.clone();
        let right = match form.part("value") {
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
        let value = self.operate(node, operator, self.overflow(form), &left, &right)?;
        self.same(node, &value.ty, &left.ty)?;
        let root = self.variable(node, place.name)?;
        self.line(format!(
            "{} := {}",
            root.text,
            place.with(&root.text, &value.text)
        ));
        Ok(())
    }

    pub(super) fn find(&self, name: &str) -> Option<Value> {
        self.frame
            .scope
            .iter()
            .rev()
            .find(|held| held.name == name)
            .map(|held| Value {
                text: held.text.clone(),
                ty: held.ty.clone(),
            })
    }

    pub(super) fn variable(&self, node: Node<'t>, name: &str) -> Outcome<Value> {
        self.find(name).ok_or_else(|| {
            refusal(
                node,
                &format!("formal does not know what `{name}` holds here"),
            )
        })
    }

    fn meaning(&self, node: Node<'t>, operator: &str) -> Outcome<&'static str> {
        self.language.setting(operator).ok_or_else(|| {
            refusal(
                node,
                &format!("formal does not model the operator `{operator}`"),
            )
        })
    }

    fn overflow(&self, form: &Form<'t>) -> &'static str {
        form.setting("overflow")
            .or_else(|| self.language.setting("overflow"))
            .unwrap_or("none")
    }

    fn branch(&mut self, node: Node<'t>, form: &Form<'t>, wanted: bool) -> Outcome<Option<Value>> {
        let (Some(condition), Some(then)) = (form.part("condition"), form.part("then")) else {
            return Err(self.unknown(node));
        };
        let others: Vec<Node<'t>> = form.all("else").collect();
        if !wanted && self.hoists() {
            self.hoist(then, &others);
        }
        let kept = self.frame.scope.len();
        if let Some(first) = form.part("first") {
            self.last(first, false)?;
        }
        let value = self.choose(node, condition, then, &others, wanted)?;
        self.frame.scope.truncate(kept);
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
        let steps = self.steps(condition)?;
        let test = self.test(&steps)?.unwrap_or_else(|| "true".to_string());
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
        self.frame.lines[head].1 = format!("let {name} ← if {test} then");
        let ty = if first.ty == Type::Never {
            second.ty
        } else {
            first.ty
        };
        Ok(Some(Value { text: name, ty }))
    }

    pub(super) fn fresh(&mut self) -> String {
        self.fresh += 1;
        format!("v'{}", self.fresh)
    }

    fn close(&mut self, value: Option<&Value>, wanted: bool) {
        match value {
            Some(value) if value.ty == Type::Never => {}
            Some(value) if wanted => self.line(format!("pure {}", value.text)),
            _ => self.line("pure ()".to_string()),
        }
    }

    fn each(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<()> {
        let (Some(name), Some(body)) = (form.part("name"), form.part("body")) else {
            return Err(self.unknown(node));
        };
        let name = self.syntax.text(name);
        let (items, ty) = match (form.part("from"), form.part("to"), form.part("value")) {
            (from, Some(to), _) => {
                self.steady(node, name, to, body)?;
                self.range(node, from, to)?
            }
            (_, _, Some(value)) => {
                let value = self.syntax.plain(value);
                match self.syntax.form(value) {
                    Some(range) if range.kind == "range" => {
                        self.builtin(value, range)?;
                        let to = range.part("to").ok_or_else(|| self.unknown(value))?;
                        self.range(value, range.part("from"), to)?
                    }
                    _ => {
                        let list = self.value(value)?;
                        let item = self.types.open();
                        self.same(value, &list.ty, &Type::List(Box::new(item.clone())))?;
                        (list.text, item)
                    }
                }
            }
            _ => return Err(self.unknown(node)),
        };
        self.fresh += 1;
        let held = format!("v'{}", self.fresh);
        self.line(format!("for {held} in {items} do"));
        self.frame.depth += 1;
        self.frame.loops += 1;
        let switched = std::mem::take(&mut self.frame.switched);
        let kept = self.frame.scope.len();
        self.introduce(name, &Value { text: held, ty });
        let value = self.inside(body, false)?;
        self.frame.scope.truncate(kept);
        self.close(value.as_ref(), false);
        self.frame.loops -= 1;
        self.frame.switched = switched;
        self.frame.depth -= 1;
        Ok(())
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

    fn range(
        &mut self,
        node: Node<'t>,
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
        self.same(node, &low.ty, &high.ty)?;
        Ok((format!("(range {} {})", low.text, high.text), low.ty))
    }

    fn keep(&mut self, value: Value, at: usize) -> Value {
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

    fn builtin(&self, node: Node<'t>, form: &Form<'t>) -> Outcome<()> {
        match form.part("builtin").map(|name| self.syntax.text(name)) {
            Some(name)
                if !self.functions(name).is_empty()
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
            "not" => {
                let value = self.value(part("value")?)?;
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
                self.operate(node, operator, self.overflow(form), &values[0], &values[1])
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

    fn number(&mut self, node: Node<'t>) -> Outcome<Value> {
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

    pub(super) fn named_value(&mut self, node: Node<'t>) -> Outcome<Value> {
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
        let form = self
            .syntax
            .form(*constant)
            .ok_or_else(|| self.unknown(node))?;
        let ty = form.part("type").map(|ty| self.ty(ty)).transpose()?;
        let scope = std::mem::take(&mut self.frame.scope);
        self.open.push(name.to_string());
        let value = self.value(form.part("value").ok_or_else(|| self.unknown(node))?);
        self.open.pop();
        self.frame.scope = scope;
        let value = value?;
        if let Some(ty) = ty {
            self.same(*constant, &value.ty, &ty)?;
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
        Ok(self.fitted(self.overflow(form), &raw, &value.ty))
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
        self.same(node, &left.ty, &right.ty)?;
        let (a, b) = (&left.text, &right.text);
        let truth = |text: String| Value {
            text,
            ty: Type::Bool,
        };
        match operator {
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
        let values = self.values(&arguments)?;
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

pub(super) fn never() -> Value {
    Value {
        text: String::new(),
        ty: Type::Never,
    }
}

fn unit() -> Value {
    Value {
        text: "()".to_string(),
        ty: Type::Unit,
    }
}

pub(super) fn refusal(node: Node<'_>, what: &str) -> Refusal {
    Refusal {
        line: Some(node.start_position().row + 1),
        what: what.to_string(),
    }
}

fn namespace(name: &str) -> String {
    let mut text = String::new();
    for word in name.split(['_', '.']) {
        let mut letters = word.chars();
        text.extend(letters.next().map(|first| first.to_ascii_uppercase()));
        text.push_str(letters.as_str());
    }
    text
}
