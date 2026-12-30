//! A chain of steps over a list that runs only for the items it reaches, as a lazy iterator does.

use tree_sitter::Node;

use super::{
    closures::LATE,
    labels::Slot,
    syntax::Syntax,
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::Type,
};

pub(super) fn reaches(name: &str) -> bool {
    matches!(name, "next" | "find" | "find_map" | "any" | "all")
}

impl<'t> Translator<'_, 't> {
    pub(super) fn reached(
        &mut self,
        node: Node<'t>,
        receiver: Node<'t>,
        name: &str,
        arguments: &[Node<'t>],
    ) -> Outcome<Value> {
        let mut steps: Vec<(&str, Node<'t>)> = match arguments {
            [] => Vec::new(),
            [only] => vec![(name, *only)],
            _ => return Err(self.unknown(node)),
        };
        let base = self.steps_before(receiver, &mut steps);
        let base = self.value(base)?;
        let base = self.unrolled(base);
        let Type::List(item) = self.types.head(&base.ty) else {
            return Err(refusal(node, LATE));
        };
        let base = self.fixed(&base);
        let mut item = *item;
        let mut whole: Option<String> = None;
        for (held, step) in steps.into_iter().rev() {
            let (text, next) = self.stage(step, held, &item)?;
            whole = Some(whole.map_or(text.clone(), |before| {
                format!("(Lang.after {before} {text})")
            }));
            item = next;
        }
        let whole = whole.ok_or_else(|| self.unknown(node))?;
        let text = format!("(Lang.firstHeldOrStop {} {whole})", base.text);
        let found = self.bind(&text, Type::Option(Box::new(item)));
        Ok(match name {
            "any" => Value {
                text: format!("(Option.isSome {})", found.text),
                ty: Type::Bool,
            },
            "all" => Value {
                text: format!("(Option.isNone {})", found.text),
                ty: Type::Bool,
            },
            _ => found,
        })
    }

    fn step_of(&self, node: Node<'t>) -> Option<(&'static str, Node<'t>, Node<'t>)> {
        let form = self.syntax.form(node).filter(|form| form.kind == "call")?;
        let name = self.syntax.text(form.part("name")?);
        let arguments = form.part("arguments").map(Syntax::children)?;
        let [step] = arguments.as_slice() else {
            return None;
        };
        let known = ["map", "filter", "filter_map"];
        let name = known.into_iter().find(|known| *known == name)?;
        self.is_closure(*step)
            .then_some((name, *step, form.part("receiver")?))
    }

    fn stage(&mut self, node: Node<'t>, name: &str, item: &Type) -> Outcome<(String, Type)> {
        let next = match name {
            "map" | "filter_map" | "find_map" => self.types.open(),
            _ => item.clone(),
        };
        let gives = match name {
            "map" => next.clone(),
            "filter_map" | "find_map" => Type::Option(Box::new(next.clone())),
            _ => Type::Bool,
        };
        let made = self.closure(node, std::slice::from_ref(item), &gives)?;
        let (one, held) = (self.fresh(), self.fresh());
        let run = if made.stops {
            format!("({} {one})", made.text)
        } else {
            format!("(some ({} {one}))", made.text)
        };
        let text = match name {
            "map" => format!("(Option.map some {run})"),
            "filter_map" | "find_map" => run,
            "all" => {
                format!("(Option.map (fun {held} => if {held} then none else some {one}) {run})")
            }
            _ => format!("(Option.map (fun {held} => if {held} then some {one} else none) {run})"),
        };
        let ty = self.lean_type(item);
        Ok((format!("(fun ({one} : {ty}) => {text})"), next))
    }

    pub(super) fn steps_before<'a>(
        &self,
        receiver: Node<'t>,
        steps: &mut Vec<(&'a str, Node<'t>)>,
    ) -> Node<'t> {
        let mut base = self.syntax.plain(receiver);
        while let Some((held, step, before)) = self.step_of(base) {
            steps.push((held, step));
            base = self.syntax.plain(before);
        }
        base
    }

    pub(super) fn follows(
        &self,
        node: Node<'t>,
        base: Node<'t>,
        steps: &[(&str, Node<'t>)],
    ) -> bool {
        let mut hidden = false;
        self.syntax.within(base, &mut |form| {
            let body = form.part("body").filter(|_| form.kind == "closure");
            hidden |= body.is_some_and(|body| self.changed_inside(node, body).is_err());
        });
        let mut walked = Vec::new();
        self.leaves(base, &mut walked);
        for (_, step) in steps {
            self.syntax.within(self.closure_of(*step), &mut |form| {
                let mut changed = self.assigned(form);
                changed.extend(self.lends(form));
                hidden |= changed.iter().any(|name| walked.contains(name));
            });
        }
        !hidden
    }

    /// The closure that `step` names, or `step` itself.
    pub(super) fn closure_of(&self, step: Node<'t>) -> Node<'t> {
        let held = self.held_closure(self.syntax.plain(step));
        held.map_or(step, |at| self.closures[at].node)
    }

    pub(super) fn changes_around(&self, step: Node<'t>) -> bool {
        if self.callable(step).is_some() {
            return true;
        }
        let step = self.closure_of(step);
        if let Some((_, function)) = self.own_function(self.syntax.plain(step)) {
            return self.needs_count(function);
        }
        let body = self.syntax.form(self.syntax.plain(step));
        let body = body.and_then(|form| form.part("body"));
        body.is_some_and(|body| self.needs_count(body) || self.changed_inside(step, body).is_err())
    }

    pub(super) fn looped(
        &mut self,
        node: Node<'t>,
        receiver: Node<'t>,
        name: &str,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        let builds = matches!(name, "map" | "filter" | "filter_map");
        if !self.checked() || !(builds || reaches(name) || name == "for_each") {
            return Ok(None);
        }
        let mut steps: Vec<(&str, Node<'t>)> = match arguments {
            [] if name == "next" => Vec::new(),
            [only] if name != "next" && self.is_closure(*only) => vec![(name, *only)],
            _ => return Ok(None),
        };
        let base = self.steps_before(receiver, &mut steps);
        let changing = steps.iter().any(|(_, step)| self.changes_around(*step));
        if !(changing || name == "for_each") || (builds && !self.runs_forward(node)) {
            return Ok(None);
        }
        if !self.follows(node, base, &steps) {
            return Ok(None);
        }
        self.uses_up(node, receiver)?;
        if self.moves(receiver, name) {
            return Err(refusal(
                node,
                "formal does not follow an iterator that a call moves forward",
            ));
        }
        let list = self.value(base)?;
        let base = self.outside_items(base, list)?;
        let base = self.unrolled(base);
        let Type::List(item) = self.types.head(&base.ty) else {
            return Ok(None);
        };
        let keeps = |(_, step): &(&str, Node<'t>)| self.changes_copies(self.closure_of(*step));
        if changing && steps.iter().any(keeps) {
            return Ok(None);
        }
        steps.reverse();
        self.in_a_loop(node, name, &base.text, *item, &steps)
            .map(Some)
    }

    pub(super) fn in_a_loop(
        &mut self,
        node: Node<'t>,
        name: &str,
        base: &str,
        item: Type,
        steps: &[(&str, Node<'t>)],
    ) -> Outcome<Value> {
        let answer = self.types.open();
        let (start, ty) = match name {
            "for_each" => ("()", Type::Unit),
            "any" => ("false", Type::Bool),
            "all" => ("true", Type::Bool),
            "map" | "filter" | "filter_map" => ("[]", Type::List(Box::new(answer.clone()))),
            _ => ("none", Type::Option(Box::new(answer.clone()))),
        };
        let (out, held) = (self.fresh(), self.fresh());
        let kind = self.lean_type(&ty);
        if name != "for_each" {
            self.line(format!("let mut {out} : {kind} := {start}"));
        }
        let switched = self.starts(&held, base);
        let mut value = Value {
            text: held,
            ty: item,
        };
        for (step, closure) in steps {
            value = self.staged(*closure, step, value)?;
        }
        if name != "for_each" && !matches!(name, "any" | "all") {
            self.same(node, &value.ty, &answer)?;
        }
        match name {
            "for_each" => {}
            "any" => self.stops_with(&format!("{out} := true")),
            "all" => self.stops_with(&format!("{out} := false")),
            "map" | "filter" | "filter_map" => {
                self.line(format!("{out} := ({out} ++ [{}])", value.text));
            }
            _ => self.stops_with(&format!("{out} := (some {})", value.text)),
        }
        self.finishes(switched);
        let text = if name == "for_each" { "()" } else { &out };
        Ok(Value {
            text: text.to_string(),
            ty,
        })
    }

    pub(super) fn starts(&mut self, held: &str, base: &str) -> bool {
        self.line(format!("for {held} in {base} do"));
        self.frame.depth += 1;
        self.frame.loops += 1;
        self.frame.labels.push(None);
        self.frame.slots.push(Slot::None);
        std::mem::take(&mut self.frame.switched)
    }

    pub(super) fn finishes(&mut self, switched: bool) {
        self.close(None, false);
        self.frame.switched = switched;
        self.frame.labels.pop();
        self.frame.slots.pop();
        self.frame.loops -= 1;
        self.frame.depth -= 1;
    }

    pub(super) fn stops_with(&mut self, line: &str) {
        self.line(line.to_string());
        self.line("break".to_string());
    }

    fn passes_over(&mut self, test: &str) {
        self.line(format!("if {test} then"));
        self.frame.depth += 1;
        self.line("continue".to_string());
        self.frame.depth -= 1;
    }

    pub(super) fn staged(&mut self, node: Node<'t>, name: &str, item: Value) -> Outcome<Value> {
        let closure = self.syntax.plain(node);
        if let Some(at) = self.held_closure(closure)
            && self.changes_around(closure)
        {
            let kept = self.closures[at].clone();
            let inner = kept.node;
            return self.at_home(kept, |own| own.staged(inner, name, item));
        }
        if let Some((called, function)) = self.own_function(closure)
            && self.needs_count(function)
        {
            let done = self.translated(node, called, function, None)?;
            let answer = self.run(node, &done, &[], vec![item.clone()], &[], 0)?;
            return self.passed(node, name, item, answer);
        }
        let form = self.syntax.form(closure);
        let Some(form) = form.filter(|form| form.kind == "closure") else {
            if let Some(function) = self.callable(closure) {
                let answer = self.call_unknown(node, function, vec![item.clone()])?;
                return self.passed(node, name, item, answer);
            }
            let answer = self.types.open();
            let made = self.closure(node, std::slice::from_ref(&item.ty), &answer)?;
            let text = format!("({} {})", made.text, item.text);
            let answer = if made.stops {
                self.bind(&text, answer)
            } else {
                self.fixed(&Value { text, ty: answer })
            };
            return self.passed(node, name, item, answer);
        };
        let body = form.part("body").ok_or_else(|| self.unknown(node))?;
        let parameters = Syntax::taken(form);
        let [parameter] = parameters.as_slice() else {
            return Err(self.unknown(node));
        };
        let result = form.part("result").map(|ty| self.ty(ty)).transpose()?;
        let mut pattern = *parameter;
        if let Some(held) = self.syntax.form(pattern)
            && held.kind == "parameter"
        {
            let inner = held.part("name").or(held.part("pattern"));
            let (Some(inner), Some(ty)) = (inner, held.part("type")) else {
                return Err(self.unknown(node));
            };
            let ty = self.ty(ty)?;
            self.same(node, &item.ty, &ty)?;
            pattern = inner;
        }
        if !self.mutable(pattern).is_empty() {
            return Err(self.unknown(node));
        }
        if self.leaves_inside(body) {
            let given = (pattern.kind() != "_").then(|| (pattern, None, self.fixed(&item)));
            let given = given.into_iter().collect();
            let answer = self.inlined_once(closure, body, given, result)?;
            return self.passed(node, name, item, answer);
        }
        let kept = self.frame.scope.len();
        if pattern.kind() != "_" {
            self.unpack(node, pattern, item.clone(), None)?;
        }
        let wanted = name != "for_each";
        let value = if wanted {
            self.body_answer(body)?
        } else {
            self.inside(body, false)?
        };
        let answer = match value {
            Some(value) if value.ty == Type::Never => return Err(self.unknown(node)),
            Some(value) => value,
            None if wanted => return Err(self.unknown(node)),
            None => super::translate::unit(),
        };
        let answer = match result {
            Some(result) => {
                let answer = self.coerced(answer, &result);
                self.same(node, &answer.ty, &result)?;
                answer
            }
            None => answer,
        };
        let answer = if wanted { self.fixed(&answer) } else { answer };
        self.frame.scope.truncate(kept);
        self.passed(node, name, item, answer)
    }

    fn passed(&mut self, node: Node<'t>, name: &str, item: Value, answer: Value) -> Outcome<Value> {
        Ok(match name {
            "filter" | "find" | "any" | "all" => {
                self.same(node, &answer.ty, &Type::Bool)?;
                let sign = if name == "all" { "" } else { "!" };
                self.passes_over(&format!("({sign}{})", answer.text));
                item
            }
            "filter_map" | "find_map" => {
                let inner = self.types.open();
                self.same(node, &answer.ty, &Type::Option(Box::new(inner.clone())))?;
                let text = self.fresh();
                self.line(format!("let some {text} := {} | continue", answer.text));
                Value { text, ty: inner }
            }
            _ => answer,
        })
    }
}
