//! A closure that changes values around it, given to code that no file here holds. That code can
//! change these values only when it calls the closure, so the model asks it for each call in a loop.
//! It then runs the closure, and tells what the closure answered. The model takes it that the
//! unknown code goes on with no call after the closure stopped the program.

use std::collections::HashSet;

use tree_sitter::Node;

use super::{
    Refusal,
    asked::is_built,
    loops::FOREVER,
    loose::Loose,
    outside::{
        COUNT,
        STATE,
        WITH,
    },
    patterns::Found,
    shared::Writers,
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
    },
    types::{
        Type,
        projection,
    },
};

/// The calls that can go on after the function that they get stops the program.
const HIDES: [&str; 5] = [
    "catch_unwind",
    "resume_unwind",
    "spawn",
    "spawn_blocking",
    "spawn_scoped",
];

/// A closure as a function that takes and gives back each value that it can change.
struct Callback {
    text: String,
    takes: Vec<Type>,
    answer: Type,
}

fn plainly(whole: &str) -> &str {
    whole.split(WITH).next().unwrap_or(whole)
}

fn last(whole: &str) -> &str {
    let plain = plainly(whole);
    let plain = plain.split("::<").next().unwrap_or(plain);
    plain.rsplit("::").next().unwrap_or(plain)
}

/// Whether `body` ends in code that has no value, such as an `if` with no `else`.
fn ends_in_step(body: Node<'_>) -> bool {
    let mut end = body;
    while matches!(end.kind(), "block" | "expression_statement") {
        let Some(last) = Syntax::children(end).pop() else {
            return true;
        };
        end = last;
    }
    match end.kind() {
        "if_expression" => end.child_by_field_name("alternative").is_none(),
        "for_expression" | "while_expression" | "let_declaration" => true,
        _ => false,
    }
}

fn joined(mut types: Vec<Type>) -> Type {
    if types.len() == 1 {
        types.remove(0)
    } else {
        Type::Tuple(types)
    }
}

impl<'t> Translator<'_, 't> {
    /// What the unknown code `whole` answers when it gets the closure `closure`, which changes
    /// values around it.
    pub(super) fn called_back(
        &mut self,
        node: Node<'t>,
        closure: Node<'t>,
        whole: String,
        values: &[Value],
        gives: Option<Type>,
        why: &Refusal,
    ) -> Outcome<Value> {
        let form = self.syntax.form(closure);
        let body = form.filter(|form| form.kind == "closure");
        let body = body.and_then(|form| form.part("body"));
        let body = body.ok_or_else(|| why.clone())?;
        if HIDES.contains(&last(&whole)) || self.owns_copies(closure) || self.is_risky(node) {
            return Err(why.clone());
        }
        let lent = self.lent_to(closure, body, why)?;
        let (standard, loose) = self.keeps_no_closure(node, &lent, why)?;
        let gives = standard.or(gives);
        self.declared_mutable(lent.iter().copied(), why)?;
        let mut roots = Vec::new();
        for name in &lent {
            roots.push(self.variable(closure, name)?.text);
        }
        let mut read = Vec::new();
        for value in values {
            let stays = !is_built(&value.text) && !roots.contains(&value.text);
            read.push(if stays {
                value.clone()
            } else {
                self.named(value)
            });
        }
        let values = read;
        let next = self.here(closure, &format!("{} calls back", plainly(&whole)));
        let callback = self.callback(closure, body, &lent, &next)?;
        self.line(format!("for _ in {FOREVER} do"));
        self.frame.depth += 1;
        let call = Type::Option(Box::new(joined(callback.takes.clone())));
        let next = self.asked(node, next, &values, Some(call), true)?;
        let told = self.answers.len() - 1;
        self.answers[told].loose.clone_from(&loose);
        let taken = self.fresh();
        self.line(format!("if let some {taken} := {} then", next.text));
        self.frame.depth += 1;
        let count = callback.takes.len();
        let mut texts: Vec<String> = (0..count).map(|at| projection(&taken, at, count)).collect();
        texts.extend(roots.iter().cloned());
        texts.push(COUNT.to_string());
        let first = usize::from(self.types.head(&callback.answer) != Type::Unit);
        let answer = self.bind(
            &format!("{} {}", callback.text, texts.join(" ")),
            callback.answer,
        );
        let count = lent.len() + first + 1;
        let got = if first == 0 {
            "()".to_string()
        } else {
            projection(&answer.text, 0, count)
        };
        self.line(format!(
            "{COUNT} := (Lang.afterCall {} \"⦃{told}⦄ gets\" {})",
            projection(&answer.text, count - 1, count),
            got
        ));
        for (at, root) in roots.iter().enumerate() {
            self.store(root, &projection(&answer.text, at + first, count));
        }
        self.frame.depth -= 1;
        self.line("else".to_string());
        self.frame.depth += 1;
        self.line("break".to_string());
        self.frame.depth -= 2;
        let at = self.answers.len();
        let answer = self.asked(node, whole, &values, gives, true)?;
        if loose.is_some() {
            self.loses(&lent);
        }
        self.answers[at].loose = loose;
        Ok(answer)
    }

    /// The names in `body` that formal learnt to write.
    fn learnt_in(&self, body: Node<'t>) -> Vec<&'t str> {
        let mut inside: Vec<&'t str> = Vec::new();
        self.every_name(body, &mut inside);
        let written = self.reach.written.borrow();
        inside.retain(|name| written.contains(&(body.id(), (*name).to_string())));
        inside
    }

    /// The names that the closure can change. Each is a value of the function that nothing else holds.
    fn lent_to(&self, closure: Node<'t>, body: Node<'t>, why: &Refusal) -> Outcome<Vec<&'t str>> {
        let mut inside = self.learnt_in(body);
        inside.extend(self.changes_in(body));
        let mut seen: HashSet<&str> = HashSet::new();
        inside.retain(|name| self.find(name).is_some() && seen.insert(*name));
        for name in &inside {
            self.changeable(closure, name).map_err(|_| why.clone())?;
        }
        if inside.is_empty() {
            return Err(why.clone());
        }
        Ok(inside)
    }

    /// The type that the library declares for the answer of `node`. When the unknown code can keep the
    /// closure, each value that the closure changes is unknown at each later use. It fails when formal
    /// cannot find each such use, and when the unknown code can change a value in another way.
    fn keeps_no_closure(
        &mut self,
        node: Node<'t>,
        lent: &[&'t str],
        why: &Refusal,
    ) -> Outcome<(Option<Type>, Option<Vec<Loose>>)> {
        let mut around = std::iter::successors(Some(node), Node::parent);
        let function = around.find(|node| node.kind() == "function_item");
        let function = function.ok_or_else(|| why.clone())?;
        let mut changed = self
            .changed_by(node, function, false)
            .ok_or_else(|| why.clone())?;
        changed.sort_unstable();
        changed.dedup();
        let fixed = self.fixed_among(function, &changed);
        let mut keeper = false;
        for (at, name) in changed.iter().enumerate() {
            if lent.contains(name) {
                continue;
            }
            if !self.shows_no_change(function, name) {
                return Err(why.clone());
            }
            keeper |= !fixed.contains(&at);
        }
        let standard = self.standard_call(node);
        let answers = !self.keeps_none(node, lent)
            && !self.is_thrown_away(node)
            && !self.is_counted(node)
            && !Writers::is_read(self.syntax, node, function);
        if standard.is_none() && (keeper || answers) {
            let loose = self.loose_after(node, lent);
            if !self.is_loose(loose.as_deref(), why)? {
                return Err(why.clone());
            }
            self.keeps |= self.reaches_lent(lent);
            return Ok((standard, loose));
        }
        Ok((standard, None))
    }

    /// The values that the unknown code gives the closure, and in `found` the names for them.
    fn taken_by(&mut self, form: &Form<'t>, found: &mut Found<'t>) -> Outcome<Vec<Value>> {
        let mut taken = Vec::new();
        for parameter in Syntax::taken(form) {
            let mut pattern = parameter;
            let mut ty = self.types.open();
            if let Some(held) = self.syntax.form(parameter)
                && held.kind == "parameter"
            {
                let inner = held.part("name").or(held.part("pattern"));
                let (Some(inner), Some(held)) = (inner, held.part("type")) else {
                    return Err(self.unknown(parameter));
                };
                ty = self.ty(held)?;
                pattern = inner;
            }
            let value = Value {
                text: self.fresh(),
                ty,
            };
            if !self.mutable(pattern).is_empty() || self.pattern(pattern, &value, found)?.is_some()
            {
                return Err(self.unknown(parameter));
            }
            taken.push(value);
        }
        if taken.is_empty() {
            taken.push(Value {
                text: self.fresh(),
                ty: Type::Unit,
            });
        }
        Ok(taken)
    }

    /// The lines of the body of a callback, whose values `takes` come from the call `caller`.
    fn ran_with(
        &mut self,
        frame: Frame<'t>,
        (closure, body): (Node<'t>, Node<'t>),
        (caller, takes): (&str, &[Type]),
        answer: &Type,
    ) -> Outcome<Frame<'t>> {
        let around = std::mem::replace(&mut self.frame, frame);
        let known = self.handed.len();
        let handed = takes.iter().enumerate();
        self.handed
            .extend(handed.map(|(order, ty)| (caller.to_string(), order, ty.clone())));
        let done = self.whole_body(closure, body, answer);
        self.handed.truncate(known);
        let inner = std::mem::replace(&mut self.frame, around);
        done.map(|()| inner)
    }

    fn callback(
        &mut self,
        closure: Node<'t>,
        body: Node<'t>,
        lent: &[&'t str],
        caller: &str,
    ) -> Outcome<Callback> {
        let form = self.syntax.form(closure);
        let form = form.ok_or_else(|| self.unknown(closure))?;
        let mut found = Vec::new();
        let inputs = self.taken_by(form, &mut found)?;
        let mut heads = Vec::new();
        for value in &inputs {
            heads.push((value.text.clone(), self.lean_type(&value.ty)));
        }
        let takes: Vec<Type> = inputs.into_iter().map(|value| value.ty).collect();
        let answer = match form.part("result") {
            Some(ty) => self.ty(ty)?,
            None if ends_in_step(body) => Type::Unit,
            None => self.types.open(),
        };
        let mut starts = Vec::new();
        let mut own = Vec::new();
        let mut gives = vec![answer.clone()];
        for name in lent {
            let held = self.variable(closure, name)?;
            let (text, ty) = (self.fresh(), self.lean_type(&held.ty));
            starts.push((0, format!("let mut {} : {ty} := {text}", held.text)));
            heads.push((text, ty));
            gives.push(held.ty.clone());
            own.push(Held {
                name,
                ty: held.ty,
                text: held.text,
                fixed: false,
            });
        }
        let count = self.fresh();
        starts.push((0, format!("let mut {COUNT} : {STATE} := {count}")));
        heads.push((count, STATE.to_string()));
        gives.push(Type::Int(STATE));
        let mut scope = self.frame.scope.clone();
        scope.retain(|held| !lent.contains(&held.name) && held.name != COUNT);
        for held in &mut scope {
            held.fixed = true;
        }
        let outer: Vec<String> = scope.iter().map(|held| held.text.clone()).collect();
        scope.extend(own);
        scope.push(Held {
            name: COUNT,
            ty: Type::Int(STATE),
            text: COUNT.to_string(),
            fixed: false,
        });
        scope.extend(found.into_iter().map(|(name, value)| Held {
            name,
            ty: value.ty,
            text: value.text,
            fixed: true,
        }));
        let mut frame = Frame::new(scope, answer.clone());
        frame.owner.clone_from(&self.frame.owner);
        frame.changed = self.changes_in(body);
        frame.changed.extend(lent);
        frame.changed.extend(self.learnt_in(body));
        frame.function = body.id();
        frame.closure = body.id();
        frame.running.clone_from(&self.frame.running);
        frame.lent = lent.iter().copied().chain([COUNT]).collect();
        let inner = self.ran_with(frame, (closure, body), (caller, &takes), &answer)?;
        let writes = |line: &str| {
            let (name, _) = line.split_once(" := ")?;
            Some(outer.iter().any(|held| held == name))
        };
        if inner
            .lines
            .iter()
            .any(|(_, line)| writes(line) == Some(true))
        {
            return Err(self.unknown(closure));
        }
        if self.types.head(&answer) == Type::Unit {
            gives.remove(0);
        }
        let gives = self.lean_type(&joined(gives));
        let text = self.fresh();
        let types: Vec<String> = heads.iter().map(|(_, ty)| format!("{ty} → ")).collect();
        let names: Vec<String> = heads.iter().map(|(name, _)| name.clone()).collect();
        self.line(format!(
            "let {text} : {}Option {gives} := fun {} => do",
            types.concat(),
            names.join(" ")
        ));
        let depth = self.frame.depth + 1;
        let lines = starts.into_iter().chain(inner.lines.taken());
        let lines = lines.map(|(at, line)| (depth + at, line));
        self.frame.lines.extend(lines);
        Ok(Callback {
            text,
            takes,
            answer,
        })
    }
}
