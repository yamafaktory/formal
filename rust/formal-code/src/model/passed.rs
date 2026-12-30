//! A function that a call passes to a function of the code. The callee gets a copy of its own for
//! it, and what the function reads around it becomes a parameter of that copy.

use tree_sitter::Node;

use super::{
    leaving::stopping,
    makers::Maker,
    modules::Module,
    outside::COUNT,
    places::Place,
    syntax::Syntax,
    translate::{
        Frame,
        Held,
        Outcome,
        Translator,
        Value,
    },
    types::Type,
};

#[derive(Clone)]
pub(super) struct Kept<'t> {
    pub(super) node: Node<'t>,
    pub(super) scope: Vec<Held<'t>>,
    from: Module,
    owner: Option<Type>,
    generics: Vec<(&'t str, Type)>,
    captured: Vec<(String, Type)>,
    /// The captured values that the function changes.
    carried: Vec<String>,
    /// The names that the caller of the code around it lends.
    lent: Vec<&'t str>,
    pub(super) is_passed: bool,
}

impl Kept<'_> {
    pub(super) fn changes_captured(&self) -> bool {
        !self.carried.is_empty()
    }
}

#[derive(Default)]
pub(super) struct Passed<'t> {
    pub(super) functions: Vec<(&'t str, Type)>,
    pub(super) extras: Vec<Extra<'t>>,
}

/// A value that a function captures, with its name when the function changes it.
pub(super) struct Extra<'t> {
    pub(super) value: Value,
    pub(super) changed: Option<&'t str>,
}

pub(super) fn is_function(bounds: &str) -> bool {
    bounds.split('+').any(|bound| {
        let mut bound = bound.trim();
        for word in ["&", "mut ", "impl ", "dyn ", "std::", "core::", "ops::"] {
            bound = bound.strip_prefix(word).unwrap_or(bound).trim_start();
        }
        ["Fn(", "FnMut(", "FnOnce(", "fn("]
            .iter()
            .any(|word| bound.starts_with(word))
    })
}

/// What a closure gets: the pattern, the name of a value that it changes, and the value.
type Given<'t> = (Node<'t>, Option<&'t str>, Value);

impl<'t> Translator<'_, 't> {
    pub(super) fn kept_here(&self, node: Node<'t>) -> Kept<'t> {
        Kept {
            node,
            scope: self.frame.scope.clone(),
            from: self.from.clone(),
            owner: self.frame.owner.clone(),
            generics: self.generics.clone(),
            captured: Vec::new(),
            carried: Vec::new(),
            lent: self.frame.lent.clone(),
            is_passed: false,
        }
    }

    pub(super) fn at_home<R>(&mut self, kept: Kept<'t>, run: impl FnOnce(&mut Self) -> R) -> R {
        let scope = std::mem::replace(&mut self.frame.scope, kept.scope);
        let before = self.frame.covered.len();
        let hidden = scope.iter().map(|held| held.text.clone());
        self.frame.covered.extend(hidden);
        let until = self.frame.covered.len();
        let from = std::mem::replace(&mut self.from, kept.from);
        let owner = std::mem::replace(&mut self.frame.owner, kept.owner);
        let generics = std::mem::replace(&mut self.generics, kept.generics);
        let done = run(self);
        self.frame.covered.drain(before..until);
        self.frame.scope = scope;
        self.from = from;
        self.frame.owner = owner;
        self.generics = generics;
        done
    }

    pub(super) fn is_passed(&self, name: &str) -> bool {
        self.generics
            .iter()
            .any(|(held, ty)| *held == name && matches!(ty, Type::Function(_)))
    }

    pub(super) fn functions_passed(&self) -> Vec<(&'t str, Type)> {
        let held = self.generics.iter();
        held.filter(|(_, ty)| matches!(ty, Type::Function(_)))
            .cloned()
            .collect()
    }

    pub(super) fn captured_by(&self, functions: &[(&'t str, Type)]) -> Vec<(String, Type)> {
        let mut found = Vec::new();
        for (_, ty) in functions {
            if let Type::Function(at) = ty {
                found.extend(self.closures[*at].captured.iter().cloned());
            }
        }
        found
    }

    /// The names of the captured values that `functions` change.
    pub(super) fn carried_by(&self, functions: &[(&'t str, Type)]) -> Vec<String> {
        let mut found = Vec::new();
        for (_, ty) in functions {
            if let Type::Function(at) = ty {
                found.extend(self.closures[*at].carried.iter().cloned());
            }
        }
        found
    }

    fn places_of_functions(&self, function: Node<'t>) -> Vec<(usize, &'t str)> {
        let declared = self.declared(function).unwrap_or_default();
        let form = self.syntax.form(function);
        let lists = form.into_iter().flat_map(|form| form.all("parameters"));
        let mut found = Vec::new();
        for (at, child) in lists.flat_map(Syntax::children).enumerate() {
            let Some(form) = self.syntax.form(child) else {
                continue;
            };
            let (Some(name), Some(ty)) = (form.part("name"), form.part("type")) else {
                continue;
            };
            let ty = self.syntax.text(ty);
            let word = ty.trim_start_matches('&').trim_start_matches("mut ").trim();
            let bound = declared.iter().find(|(name, _)| *name == word);
            if is_function(ty) || bound.is_some_and(|(_, bounds)| is_function(bounds)) {
                found.push((at, self.syntax.text(name)));
            }
        }
        found
    }

    pub(super) fn passed_to(
        &mut self,
        node: Node<'t>,
        function: Node<'t>,
        arguments: &mut Vec<Node<'t>>,
        skipped: usize,
    ) -> Outcome<Passed<'t>> {
        let mut passed = Passed::default();
        if !self.checked() || !self.syntax.has_modules() {
            return Ok(passed);
        }
        let places = self.places_of_functions(function);
        for (at, name) in &places {
            let argument = at.checked_sub(skipped).and_then(|at| arguments.get(at));
            let mut argument = *argument.ok_or_else(|| self.unknown(node))?;
            if let Some(form) = self.syntax.form(argument)
                && form.kind == "lent"
            {
                argument = form.part("value").ok_or_else(|| self.unknown(node))?;
            }
            let argument = self.syntax.plain(argument);
            if !self.is_closure(argument) {
                return Err(self.unknown(argument));
            }
            let source = match self.held_closure(argument) {
                Some(at) => self.closures[at].clone(),
                None => self.kept_here(argument),
            };
            self.learns_captured(&source, function, *at);
            let at = self.carry(source, &mut passed.extras)?;
            passed.functions.push((name, Type::Function(at)));
        }
        for (at, _) in places.iter().rev() {
            arguments.remove(at - skipped);
        }
        Ok(passed)
    }

    /// Reads the closure of `kept` once, so that the values that it captures get their types from the
    /// code in it. The parameter at `at` of `function` tells what the closure takes.
    fn learns_captured(&mut self, kept: &Kept<'t>, function: Node<'t>, at: usize) {
        let form = self.syntax.form(kept.node);
        let Some(form) = form.filter(|form| form.kind == "closure") else {
            return;
        };
        let open =
            |held: &Held<'t>| !matches!(held.ty, Type::Function(_)) && !self.is_settled(&held.ty);
        let Some(body) = form.part("body") else {
            return;
        };
        if !self.read_by(kept).iter().any(open) {
            return;
        }
        let taken = Syntax::taken(form);
        let bounds = self.bounds_at(function, at);
        let saved = self.clone();
        let mut given = Vec::new();
        for (order, parameter) in taken.into_iter().enumerate() {
            let held = self.syntax.form(parameter);
            let named = held.filter(|form| form.kind == "parameter");
            let pattern = named.and_then(|form| form.part("name"));
            let bound = bounds.get(order).copied();
            let ty = bound.and_then(|bound| self.ty(bound).ok());
            let ty = ty.unwrap_or_else(|| self.types.open());
            let changes = bound.is_some_and(|bound| self.syntax.text(bound).contains("mut "));
            let pattern = pattern.unwrap_or(parameter);
            let text = self.fresh();
            let name = changes.then(|| self.syntax.text(pattern));
            given.push((pattern, name, Value { text, ty }));
        }
        let leaves = self.leaves_inside(body);
        let result = form.part("result");
        let done = self.run_at_home(kept.clone(), body, given, (result, leaves));
        let types = self.types.clone();
        self.back_to(saved);
        if done.is_ok() {
            self.types = types;
        }
    }

    /// The types that the function parameter at `at` of `function` takes.
    fn bounds_at(&self, function: Node<'t>, at: usize) -> Vec<Node<'t>> {
        fn found(node: Node<'_>) -> Option<Node<'_>> {
            if node.kind() == "function_type" {
                return node.child_by_field_name("parameters");
            }
            Syntax::children(node).into_iter().find_map(found)
        }
        let list = function.child_by_field_name("parameters");
        let own = list.and_then(|list| Syntax::children(list).into_iter().nth(at));
        let Some(ty) = own.and_then(|own| own.child_by_field_name("type")) else {
            return Vec::new();
        };
        let word = self.syntax.text(ty).trim_start_matches('&');
        let word = word.trim_start_matches("mut ").trim();
        let bounds = found(ty).or_else(|| {
            let parts = Syntax::children(function)
                .into_iter()
                .filter(|part| matches!(part.kind(), "type_parameters" | "where_clause"));
            let mut bounds = parts.flat_map(Syntax::children).filter(|bound| {
                let left = bound.child_by_field_name("left");
                let left = left.or_else(|| bound.child_by_field_name("name"));
                left.is_some_and(|left| self.syntax.text(left) == word)
            });
            bounds.find_map(found)
        });
        bounds.map_or_else(Vec::new, Syntax::children)
    }

    pub(super) fn leaves_inside(&self, body: Node<'t>) -> bool {
        let mut leaves = false;
        self.syntax.within(body, &mut |form| {
            leaves |= matches!(form.kind, "return" | "attempt");
        });
        leaves
    }

    fn read_by(&self, kept: &Kept<'t>) -> Vec<Held<'t>> {
        let text = self.syntax.text(kept.node);
        let words: Vec<&str> = text
            .split(|letter: char| !(letter.is_alphanumeric() || letter == '_'))
            .collect();
        let mut own = Vec::new();
        if let Some(form) = self.syntax.form(kept.node)
            && let Some(parameters) = form.part("parameters")
        {
            self.leaves(parameters, &mut own);
        }
        let mut found: Vec<Held<'t>> = Vec::new();
        for held in kept.scope.iter().rev() {
            if words.contains(&held.name)
                && !own.contains(&held.name)
                && !found.iter().any(|known| known.name == held.name)
            {
                found.push(held.clone());
            }
        }
        found
    }

    fn carry(&mut self, source: Kept<'t>, extras: &mut Vec<Extra<'t>>) -> Outcome<usize> {
        let node = source.node;
        let mut scope = Vec::new();
        let mut captured = Vec::new();
        let mut carried = Vec::new();
        let place = self.closures.len();
        let body = self.syntax.form(node).and_then(|form| form.part("body"));
        let body = body.filter(|_| !self.owns_copies(node));
        let written = body.map_or_else(Vec::new, |body| self.all_changes_in(body, &source.scope));
        for (order, held) in self.read_by(&source).into_iter().enumerate() {
            if let Type::Function(inner) = held.ty {
                let inner = self.closures[inner].clone();
                let at = self.carry(inner, extras)?;
                captured.extend(self.closures[at].captured.iter().cloned());
                carried.extend(self.closures[at].carried.iter().cloned());
                scope.push(Held {
                    ty: Type::Function(at),
                    ..held
                });
                continue;
            }
            let ty = held.ty;
            let text = format!("held'{place}'{order}");
            captured.push((text.clone(), ty.clone()));
            let changes = !held.fixed && written.contains(&held.name);
            if changes {
                self.declared_mutable(std::iter::once(held.name), &self.unknown(node))?;
                carried.push(text.clone());
            }
            extras.push(Extra {
                value: Value {
                    text: held.text,
                    ty: ty.clone(),
                },
                changed: changes.then_some(held.name),
            });
            scope.push(Held {
                name: held.name,
                ty,
                text,
                fixed: !changes,
            });
        }
        let same = |known: &Kept<'t>| {
            known.is_passed
                && known.node.id() == node.id()
                && known.generics == source.generics
                && known.owner == source.owner
                && known.scope.len() == scope.len()
                && known
                    .scope
                    .iter()
                    .zip(&scope)
                    .all(|(one, other)| one.name == other.name && one.ty == other.ty)
        };
        if let Some(at) = self.closures.iter().position(same) {
            return Ok(at);
        }
        self.closures.push(Kept {
            scope,
            captured,
            carried,
            is_passed: true,
            ..source
        });
        Ok(self.closures.len() - 1)
    }

    fn function_kept(&mut self, kept: &Kept<'t>) -> Option<(&'t str, Node<'t>)> {
        let node = kept.node;
        self.at_home(kept.clone(), |own| {
            own.own_function(node).or_else(|| match own.maker(node) {
                Some(Maker::Function(name, function)) => Some((name, function)),
                _ => None,
            })
        })
    }

    pub(super) fn run_passed(
        &mut self,
        node: Node<'t>,
        at: usize,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        let kept = self.closures[at].clone();
        if !kept.is_passed {
            return Ok(None);
        }
        let mut arguments = arguments.to_vec();
        if let Some((name, function)) = self.function_kept(&kept) {
            let lent = self.inner_arguments(node, &mut arguments)?;
            let values = self.values(&arguments)?;
            let done = self.copied_for(node, name, function, &values, Vec::new())?;
            return self
                .run(node, &done, &arguments, values, &lent, 0)
                .map(Some);
        }
        let changes = arguments.iter().any(|argument| self.is_lent(*argument));
        if !changes
            || self
                .syntax
                .form(kept.node)
                .is_none_or(|form| form.kind != "closure")
        {
            return Ok(None);
        }
        self.in_place(node, kept, &arguments).map(Some)
    }

    pub(super) fn is_lent(&self, argument: Node<'t>) -> bool {
        self.syntax
            .form(argument)
            .is_some_and(|form| match form.kind {
                "lent" => true,
                "name" => {
                    let name = self.syntax.text(argument);
                    self.frame.lent.contains(&name) || self.is_pointer(name)
                }
                _ => false,
            })
    }

    pub(super) fn copy_captured(&mut self, kept: &mut Kept<'t>) {
        for held in self.read_by(kept) {
            if matches!(held.ty, Type::Function(_)) || !self.frame.changed.contains(&held.name) {
                continue;
            }
            let own = self.named(&Value {
                text: held.text.clone(),
                ty: held.ty,
            });
            for known in &mut kept.scope {
                if known.text == held.text {
                    known.text.clone_from(&own.text);
                }
            }
        }
    }

    pub(super) fn in_place(
        &mut self,
        node: Node<'t>,
        kept: Kept<'t>,
        arguments: &[Node<'t>],
    ) -> Outcome<Value> {
        let closure = kept.node;
        let form = self
            .syntax
            .form(closure)
            .ok_or_else(|| self.unknown(node))?;
        let body = form.part("body").ok_or_else(|| self.unknown(node))?;
        let parameters = Syntax::taken(form);
        let result = form.part("result");
        if parameters.len() != arguments.len() {
            return Err(self.unknown(closure));
        }
        let leaves = self.leaves_inside(body);
        let mut given = Vec::new();
        let mut parts = Vec::new();
        for (parameter, argument) in parameters.into_iter().zip(arguments) {
            let mut pattern = parameter;
            if let Some(form) = self.syntax.form(parameter)
                && form.kind == "parameter"
            {
                pattern = form.part("name").ok_or_else(|| self.unknown(parameter))?;
            }
            if parameter.kind() == "_" && self.is_lent(*argument) {
                continue;
            }
            if !self.is_lent(*argument) {
                let value = self.value(*argument)?;
                given.push((pattern, None, self.fixed(&value)));
                continue;
            }
            let form = self.syntax.form(*argument);
            let inner = form.filter(|form| form.kind == "lent");
            let place = inner
                .and_then(|form| form.part("value"))
                .unwrap_or(*argument);
            let form = self.syntax.form(pattern);
            if form.is_none_or(|form| form.kind != "name") {
                return Err(self.unknown(*argument));
            }
            let name = self.syntax.text(pattern);
            let held = match self.syntax.form(place).map(|form| form.kind) {
                Some("name") if !self.is_pointer(self.syntax.text(place)) => {
                    self.find(self.syntax.text(place))
                }
                _ => None,
            };
            let held = match held {
                Some(held) => held,
                None => self.part_given(node, place, &mut parts)?,
            };
            given.push((pattern, Some(name), held));
        }
        let value = self.run_at_home(kept, body, given, (result, leaves))?;
        for (place, held) in parts {
            let root = self.variable(node, place.name)?.text;
            self.store_in(&place, &root, &held);
        }
        Ok(value)
    }

    /// A variable for the part of a value that a closure gets to change. The part gets the value of
    /// the variable when the closure ends.
    fn part_given(
        &mut self,
        node: Node<'t>,
        part: Node<'t>,
        parts: &mut Vec<(Place<'t>, String)>,
    ) -> Outcome<Value> {
        self.reads_twice(part)?;
        let place = self.place(part)?;
        self.changeable(part, place.name)?;
        self.declared_mutable(std::iter::once(place.name), &self.unknown(node))?;
        let text = self.fresh();
        let ty = place.value.ty.clone();
        let shown = self.lean_type(&ty);
        self.line(format!("let mut {text} : {shown} := {}", place.value.text));
        parts.push((place, text.clone()));
        Ok(Value { text, ty })
    }

    fn run_at_home(
        &mut self,
        kept: Kept<'t>,
        body: Node<'t>,
        given: Vec<Given<'t>>,
        (result, leaves): (Option<Node<'t>>, bool),
    ) -> Outcome<Value> {
        let closure = kept.node;
        let before = self.frame.lent.len();
        let names = kept.scope.iter().map(|held| held.name);
        let lent = names.filter(|name| *name != COUNT && kept.lent.contains(name));
        let lent: Vec<&str> = lent
            .filter(|name| !self.frame.lent.contains(name))
            .collect();
        self.frame.lent.extend(lent);
        let done = self.at_home(kept, |own| {
            let result = result.map(|ty| own.ty(ty)).transpose()?;
            let value = if leaves {
                own.inlined_once(closure, body, given, result.clone())?
            } else {
                own.inlined(closure, body, given)?
            };
            let Some(result) = result.filter(|_| value.ty != Type::Never) else {
                return Ok(value);
            };
            let value = own.coerced(value, &result);
            own.same(closure, &value.ty, &result)?;
            Ok(value)
        });
        self.frame.lent.truncate(before);
        done
    }

    /// The body of a closure that can answer before its end. It runs as a loop of one round, and
    /// each answer ends that round.
    pub(super) fn inlined_once(
        &mut self,
        node: Node<'t>,
        body: Node<'t>,
        given: Vec<Given<'t>>,
        result: Option<Type>,
    ) -> Outcome<Value> {
        let ty = result.unwrap_or_else(|| self.types.open());
        self.marked.push(ty.clone());
        let left = self.fresh();
        let shown = self.lean_type(&ty);
        self.line(format!("let mut {left} : Option ({shown}) := none"));
        let start = self.frame.lines.len();
        self.line("for _ in [()] do".to_string());
        self.frame.depth += 1;
        let mut exits = Frame::new(Vec::new(), ty.clone());
        exits.inlined = true;
        self.frame.swap_exits(&mut exits);
        let done = self.inlined_whole(node, body, given, &ty);
        self.frame.swap_exits(&mut exits);
        self.frame.depth -= 1;
        done?;
        let lines = self.frame.lines.split_off(start);
        stopping(&lines, &left, &mut self.frame.lines);
        Ok(self.held(Value {
            text: format!("(Option.getD {left} default)"),
            ty,
        }))
    }

    fn inlined_whole(
        &mut self,
        node: Node<'t>,
        body: Node<'t>,
        given: Vec<Given<'t>>,
        ty: &Type,
    ) -> Outcome<()> {
        let value = self.inlined(node, body, given)?;
        if value.ty == Type::Never {
            return Ok(());
        }
        let value = self.coerced(value, ty);
        self.same(node, &value.ty, ty)?;
        self.answer(node, &value.text)
    }

    /// What the closure with `body` changes, with the values of `scope` that unknown code in it can
    /// change.
    pub(super) fn all_changes_in(&self, body: Node<'t>, scope: &[Held<'t>]) -> Vec<&'t str> {
        let mut changed = self.changes_in(body);
        let written = self.reach.written.borrow();
        let names = scope.iter().map(|held| held.name);
        changed.extend(names.filter(|name| written.contains(&(body.id(), (*name).to_string()))));
        changed
    }

    fn inlined(&mut self, node: Node<'t>, body: Node<'t>, given: Vec<Given<'t>>) -> Outcome<Value> {
        let changed = self.all_changes_in(body, &self.frame.scope);
        let (before, lent) = (self.frame.changed.len(), self.frame.lent.len());
        let outer = std::mem::replace(&mut self.frame.held_body, body.id());
        self.frame.changed.extend(changed);
        let start = self.frame.lines.len();
        for (pattern, place, value) in given {
            let Some(name) = place else {
                self.unpack(node, pattern, value, None)?;
                continue;
            };
            self.frame.lent.push(name);
            self.frame.scope.push(Held {
                name,
                ty: value.ty,
                text: value.text,
                fixed: false,
            });
        }
        let value = self.inside(body, true)?;
        self.frame.held_body = outer;
        self.frame.changed.truncate(before);
        self.frame.lent.truncate(lent);
        let depth = self.frame.depth;
        let beside = self.frame.lines[start..]
            .iter()
            .filter(|(at, _)| *at == depth);
        let made = beside.filter_map(|(_, line)| line.strip_prefix("let mut ")?.split(' ').next());
        let made: Vec<String> = made.map(str::to_string).collect();
        self.frame.covered.extend(made);
        match value {
            Some(value) if value.ty == Type::Never => {
                let last = self.frame.lines.last();
                let ends = |line: &str| {
                    line == "none" || self.frame.inlined && line.starts_with("return ")
                };
                let stops = last.is_some_and(|(at, line)| *at == depth && ends(line));
                stops.then_some(value).ok_or_else(|| self.unknown(node))
            }
            Some(value) => Ok(self.held(value)),
            None => Ok(super::translate::unit()),
        }
    }
}
