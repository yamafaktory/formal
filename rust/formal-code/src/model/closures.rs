//! A function written in place, such as the test that a filter takes.

use tree_sitter::Node;

use super::{
    lean::defined,
    loops::FOREVER,
    syntax::{
        Form,
        Syntax,
    },
    translate::{
        Frame,
        Held,
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::{
        Type,
        width_of,
    },
};

pub(super) const LATE: &str =
    "this function in place can stop the program, and formal cannot tell for which items it runs";

pub(super) enum Taken {
    Value(Type),
    Closure(Vec<Type>, Type),
}

pub(super) struct Closure {
    pub(super) text: String,
    pub(super) stops: bool,
    /// Whether it stops each time, so that it gives no value.
    pub(super) ends: bool,
}

fn made_from(key: &str) -> Option<Type> {
    match key.strip_suffix("::from")? {
        "char" => Some(Type::Char),
        name => width_of(name).map(|width| Type::Int(width.name)),
    }
}

fn is_length(key: &str) -> bool {
    matches!(key, "text.len" | "list.len")
}

fn can_stop(line: &str) -> bool {
    line == "none" || line.contains(FOREVER) || line.contains('←') && !line.contains("← if ")
}

impl<'t> Translator<'_, 't> {
    pub(super) fn is_closure(&self, node: Node<'t>) -> bool {
        let node = self.syntax.plain(node);
        let form = self.syntax.form(node);
        form.is_some_and(|form| form.kind == "closure")
            || self.known_function(node).is_some()
            || self.held_closure(node).is_some()
            || self.own_function(node).is_some()
            || self.maker(node).is_some()
            || self.callable(node).is_some()
    }

    /// The closure that `node` names. No code can give a closure a `clone` of its own, so a copy of it
    /// is the same closure.
    pub(super) fn held_closure(&self, node: Node<'t>) -> Option<usize> {
        let mut node = node;
        while let Some(form) = self.syntax.form(node).filter(|form| form.kind == "group")
            && let Some(inner) = form.part("value")
        {
            node = inner;
        }
        let form = self.syntax.form(node).filter(|form| form.kind == "name");
        match form.and_then(|_| self.find(self.syntax.text(node)))?.ty {
            Type::Function(at) => Some(at),
            _ => None,
        }
    }

    pub(super) fn own_function(&self, node: Node<'t>) -> Option<(&'t str, Node<'t>)> {
        let form = self
            .syntax
            .form(node)
            .filter(|_| self.syntax.has_modules())?;
        if form.kind == "case" {
            return self.own_path(form);
        }
        let name = self.syntax.text(node);
        if form.kind != "name" {
            return None;
        }
        if self.find(name).is_some() || self.frame.locals.contains(&name) {
            return None;
        }
        match self.functions(name).as_slice() {
            [only] => Some((name, *only)),
            _ => None,
        }
    }

    /// The function that a path such as `module::name` or `Type::name` names.
    fn own_path(&self, form: &Form<'t>) -> Option<(&'t str, Node<'t>)> {
        let name = self.syntax.text(form.part("name")?);
        let found = if let Some(found) = self.in_module(form, name) {
            found
        } else {
            let owner = self.own_named(self.syntax.text(form.part("type")?))?;
            self.owned(Some(&owner), name)
        };
        match found.as_slice() {
            [only] => Some((name, *only)),
            _ => None,
        }
    }

    pub(super) fn own_closure(
        &mut self,
        node: Node<'t>,
        (name, function): (&'t str, Node<'t>),
        takes: &[Type],
        gives: &Type,
    ) -> Outcome<Closure> {
        let done = self.translated(node, name, function, None)?;
        if !done.lent.is_empty() || !done.longer.is_empty() || done.parameters.len() != takes.len()
        {
            return Err(self.unknown(node));
        }
        let mut names = Vec::new();
        let mut heads = Vec::new();
        for (wanted, ty) in done.parameters.iter().zip(takes) {
            self.same(node, ty, wanted)?;
            let name = self.fresh();
            heads.push(format!("({name} : {})", self.lean_type(ty)));
            names.push(name);
        }
        self.same(node, &done.gives(), gives)?;
        if heads.is_empty() {
            heads.push("(_ : Unit)".to_string());
        }
        Ok(Closure {
            text: format!(
                "(fun {} => {} ({}))",
                heads.join(" "),
                defined(&done.name),
                names.join(", ")
            ),
            stops: true,
            ends: false,
        })
    }

    pub(super) fn name_closure(
        &mut self,
        node: Node<'t>,
        name: &'t str,
        value: Node<'t>,
        typed: bool,
    ) -> Outcome<()> {
        if typed && self.frame.changed.contains(&name) {
            return Err(self.unknown(node));
        }
        let mut kept = self.kept_here(value);
        if self.owns_copies(value) {
            self.copy_captured(&mut kept);
        }
        self.closures.push(kept);
        self.frame.scope.push(Held {
            name,
            ty: Type::Function(self.closures.len() - 1),
            text: "()".to_string(),
            fixed: true,
        });
        Ok(())
    }

    fn closure_at(&mut self, at: usize, takes: &[Type], gives: &Type) -> Outcome<Closure> {
        let kept = self.closures[at].clone();
        let node = kept.node;
        self.at_home(kept, |own| own.closure(node, takes, gives))
    }

    pub(super) fn run_closure(
        &mut self,
        node: Node<'t>,
        at: usize,
        arguments: &[Node<'t>],
    ) -> Outcome<Value> {
        if let Some(value) = self.run_passed(node, at, arguments)? {
            return Ok(value);
        }
        let kept = self.closures[at].clone();
        let is_closure = |form: &Form<'t>| form.kind == "closure";
        let lends = arguments.iter().any(|argument| self.is_lent(*argument))
            && self.syntax.form(kept.node).is_some_and(is_closure);
        let changes = lends || kept.changes_captured() || self.changes_around(kept.node);
        if changes && !self.changes_copies(kept.node) {
            return self.in_place(node, kept, arguments);
        }
        let values = self.values(arguments)?;
        let values: Vec<Value> = values.into_iter().map(|value| self.held(value)).collect();
        let takes: Vec<Type> = values.iter().map(|value| value.ty.clone()).collect();
        let gives = self.types.open();
        let made = self.closure_at(at, &takes, &gives)?;
        let ends = made.stops && made.ends && matches!(self.types.head(&gives), Type::Open(_));
        if ends {
            self.types.unify(&gives, &Type::Unit);
        }
        if self.types.settled(&gives, self.integer).is_none() {
            return Err(self.unknown(node));
        }
        let texts: Vec<&str> = values.iter().map(|value| value.text.as_str()).collect();
        let texts = if texts.is_empty() {
            "()".to_string()
        } else {
            texts.join(" ")
        };
        let text = format!("({} {texts})", made.text);
        Ok(if made.stops {
            self.bind(&text, if ends { Type::Never } else { gives })
        } else {
            Value { text, ty: gives }
        })
    }

    fn known_function(&self, node: Node<'t>) -> Option<String> {
        let form = self.syntax.form(node).filter(|form| form.kind == "case")?;
        let (ty, name) = (form.part("type")?, form.part("name")?);
        let (ty, name) = (self.syntax.text(ty), self.syntax.text(name));
        if self.declares(ty) {
            return None;
        }
        let kind = match ty {
            "str" | "String" => "text",
            "Vec" | "VecDeque" => "list",
            "Option" => "option",
            ty if width_of(ty).is_some() => "integer",
            other => other,
        };
        let held = &self.syntax.language.library;
        let keys = [
            format!("{ty}::{name}"),
            format!("{ty}.{name}"),
            format!("{kind}.{name}"),
            match (kind, name) {
                ("integer", "max" | "min") => format!("cmp::{name}"),
                _ => String::new(),
            },
        ];
        if name == "from" && (width_of(ty).is_some() || ty == "char") {
            return Some(format!("{ty}::from"));
        }
        let sized = name == "len" && self.checked() && matches!(kind, "text" | "list");
        keys.into_iter()
            .find(|key| held.contains_key(key) || (sized && is_length(key)))
    }

    fn known_closure(
        &mut self,
        node: Node<'t>,
        key: &str,
        takes: &[Type],
        gives: &Type,
    ) -> Outcome<Closure> {
        let mut names = Vec::new();
        let mut values = Vec::new();
        for ty in takes {
            let text = self.fresh();
            names.push(format!("({text} : {})", self.lean_type(ty)));
            values.push(Value {
                text,
                ty: ty.clone(),
            });
        }
        if names.is_empty() {
            names.push("(_ : Unit)".to_string());
        }
        let at = self.frame.lines.len();
        let answer = match values.as_slice() {
            [value] if is_length(key) => Some(self.length(node, value)?),
            [value] if let Some(ty) = made_from(key) => {
                Some(self.cast_to(node, value.clone(), ty)?)
            }
            _ => self.library(node, key, &values, &[])?,
        };
        let answer = answer.ok_or_else(|| self.unknown(node))?;
        if self.frame.lines.len() > at {
            return Err(self.unknown(node));
        }
        self.same(node, &answer.ty, gives)?;
        Ok(Closure {
            text: format!("(fun {} => {})", names.join(" "), answer.text),
            stops: false,
            ends: false,
        })
    }

    fn lifted(&mut self, text: &str, takes: &[Type]) -> String {
        if takes.is_empty() {
            return format!("(fun (_ : Unit) => some ({text} ()))");
        }
        let names: Vec<String> = takes.iter().map(|_| self.fresh()).collect();
        let heads: Vec<String> = names
            .iter()
            .zip(takes)
            .map(|(name, ty)| format!("({name} : {})", self.lean_type(ty)))
            .collect();
        format!(
            "(fun {} => some ({text} {}))",
            heads.join(" "),
            names.join(" ")
        )
    }

    pub(super) fn filled_in(
        &mut self,
        node: Node<'t>,
        key: &str,
        values: &[Value],
        takes: &[Taken],
        closures: &[Option<Node<'t>>],
    ) -> Outcome<(Vec<Value>, bool)> {
        let at = self.frame.lines.len();
        let mut values = values.to_vec();
        let mut stops = Vec::new();
        for (order, (ty, closure)) in takes.iter().zip(closures).enumerate() {
            if let (Taken::Closure(takes, gives), Some(closure)) = (ty, closure) {
                let made = self.closure(*closure, takes, gives)?;
                values[order].text = made.text;
                stops.push((order, takes.as_slice(), made.stops));
            }
        }
        if self.frame.lines.len() > at {
            for (value, closure) in values.iter_mut().zip(closures) {
                if closure.is_none() {
                    *value = self.keep(value.clone(), at);
                }
            }
        }
        let stopping = stops.iter().any(|(.., stops)| *stops);
        for (order, takes, stops) in stops {
            if stopping && !stops {
                values[order].text = self.lifted(&values[order].text, takes);
            }
        }
        let late = key.strip_prefix("list.").is_some_and(|name| {
            let later = &self.syntax.language.lazy.later;
            later.iter().any(|held| held == name)
        });
        if stopping && late && !self.runs_whole(node) {
            return Err(refusal(node, LATE));
        }
        Ok((values, stopping))
    }

    pub(super) fn closure(
        &mut self,
        node: Node<'t>,
        takes: &[Type],
        gives: &Type,
    ) -> Outcome<Closure> {
        let node = self.syntax.plain(node);
        if let Some(key) = self.known_function(node) {
            return self.known_closure(node, &key, takes, gives);
        }
        if let Some(at) = self.held_closure(node) {
            return self.closure_at(at, takes, gives);
        }
        if let Some(own) = self.own_function(node) {
            return self.own_closure(node, own, takes, gives);
        }
        if let Some(maker) = self.maker(node) {
            return self.made_by(node, &maker, takes, gives);
        }
        let form = self.syntax.form(node).ok_or_else(|| self.unknown(node))?;
        let body = form.part("body").ok_or_else(|| self.unknown(node))?;
        let parameters = Syntax::taken(form);
        if parameters.len() != takes.len() {
            return Err(self.unknown(node));
        }
        if let Some(ty) = form.part("result")
            && ty.kind() != "never_type"
        {
            let ty = self.ty(ty)?;
            self.same(node, &ty, gives)?;
        }
        let changed = self.changed_inside(node, body)?;
        let mut names = Vec::new();
        let mut found = Vec::new();
        for (parameter, ty) in parameters.into_iter().zip(takes) {
            let name = self.fresh();
            let value = Value {
                text: name.clone(),
                ty: ty.clone(),
            };
            let mut pattern = parameter;
            if let Some(held) = self.syntax.form(parameter)
                && held.kind == "parameter"
            {
                let inner = held.part("name").or(held.part("pattern"));
                let (Some(inner), Some(held)) = (inner, held.part("type")) else {
                    return Err(self.unknown(parameter));
                };
                let held = self.ty(held)?;
                self.same(parameter, ty, &held)?;
                pattern = inner;
            }
            if !self.mutable(pattern).is_empty()
                || self.pattern(pattern, &value, &mut found)?.is_some()
            {
                return Err(self.unknown(parameter));
            }
            names.push(format!("({name} : {})", self.lean_type(ty)));
        }
        let scope = std::mem::take(&mut self.frame.scope);
        let kept = scope.len();
        let mut frame = Frame::new(scope, gives.clone());
        frame.owner.clone_from(&self.frame.owner);
        frame.changed = changed;
        frame.closure = body.id();
        frame.running.clone_from(&self.frame.running);
        let fixed = self.checked();
        frame
            .scope
            .extend(found.into_iter().map(|(name, value)| Held {
                name,
                ty: value.ty,
                text: value.text,
                fixed,
            }));
        let outer = std::mem::replace(&mut self.frame, frame);
        let done = self.whole_body(node, body, gives);
        let mut inner = std::mem::replace(&mut self.frame, outer);
        inner.scope.truncate(kept);
        self.frame.scope = inner.scope;
        done?;
        Ok(self.written_closure(&names, gives, inner.lines.taken()))
    }

    fn written_closure(
        &mut self,
        names: &[String],
        gives: &Type,
        lines: Vec<(usize, String)>,
    ) -> Closure {
        let names = if names.is_empty() {
            "(_ : Unit)".to_string()
        } else {
            names.join(" ")
        };
        if let [(_, line)] = lines.as_slice()
            && let Some(value) = line.strip_prefix("return ")
        {
            return Closure {
                text: format!("(fun {names} => {value})"),
                stops: false,
                ends: false,
            };
        }
        let stops = lines.iter().any(|(_, line)| can_stop(line));
        let ends = !lines.iter().any(|(_, line)| line.starts_with("return "));
        let start = if stops { "do" } else { "Id.run do" };
        let text = self.fresh();
        let ty = if stops && ends {
            format!(
                " : {} → Option {}",
                names.replace(") (", ") → ("),
                self.lean_type(gives)
            )
        } else {
            String::new()
        };
        self.line(format!("let {text}{ty} := fun {names} => {start}"));
        let depth = self.frame.depth + 1;
        self.frame
            .lines
            .extend(lines.into_iter().map(|(at, line)| (depth + at, line)));
        Closure { text, stops, ends }
    }

    pub(super) fn owns_copies(&self, node: Node<'t>) -> bool {
        self.syntax.text(node).starts_with("move")
    }

    /// Whether the closure `node` changes a value that it owns, and that its next call finds changed.
    pub(super) fn changes_copies(&self, node: Node<'t>) -> bool {
        let form = self.syntax.form(self.syntax.plain(node));
        let body = form.and_then(|form| form.part("body"));
        self.owns_copies(node) && body.is_none_or(|body| self.changed_inside(node, body).is_err())
    }

    pub(super) fn changes_in(&self, body: Node<'t>) -> Vec<&'t str> {
        let mut changed = Vec::new();
        self.syntax.within(body, &mut |form| {
            changed.extend(self.assigned(form));
            changed.extend(self.lends(form));
        });
        changed
    }

    pub(super) fn changed_inside(&self, node: Node<'t>, body: Node<'t>) -> Outcome<Vec<&'t str>> {
        let changed = self.all_changes_in(body, &self.frame.scope);
        if changed.iter().any(|name| self.find(name).is_some()) {
            return Err(refusal(
                node,
                "this function in place changes a variable of the function around it",
            ));
        }
        Ok(changed)
    }

    fn runs_whole(&self, node: Node<'t>) -> bool {
        self.runs_whole_but(node, None)
    }

    pub(super) fn runs_forward(&self, node: Node<'t>) -> bool {
        self.runs_whole_but(node, Some("rev"))
    }

    fn runs_whole_but(&self, node: Node<'t>, turn: Option<&str>) -> bool {
        let lazy = &self.syntax.language.lazy;
        let mut below = node;
        while let Some(above) = below.parent() {
            match self.syntax.form(above) {
                None => {}
                Some(form) if matches!(form.kind, "group" | "get") => {}
                Some(form) if form.kind == "call" => {
                    let inside = form.part("receiver").is_some_and(|receiver| {
                        receiver.start_byte() <= node.start_byte()
                            && node.end_byte() <= receiver.end_byte()
                    });
                    let name = form.part("name").map(|name| self.syntax.text(name));
                    let is = |held: &[String]| held.iter().any(|held| Some(held.as_str()) == name);
                    if !inside {
                        return is(&lazy.drains);
                    }
                    if is(&lazy.whole) {
                        return true;
                    }
                    if !is(&lazy.later) || (turn.is_some() && turn == name) {
                        return false;
                    }
                }
                Some(_) => return false,
            }
            below = above;
        }
        false
    }

    pub(super) fn moves(&self, receiver: Node<'t>, name: &str) -> bool {
        let mut node = receiver;
        while let Some(form) = self.syntax.form(node)
            && form.kind == "group"
            && !self.syntax.text(node).ends_with("()")
            && let Some(inner) = form.part("value")
        {
            node = inner;
        }
        let moving = &self.syntax.language.lazy.moving;
        moving.iter().any(|held| held == name) && self.syntax.form(node).is_some_and(Form::is_place)
    }
}
