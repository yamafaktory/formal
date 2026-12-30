//! The statements of a task: its variables, its loops and choices, and the tasks that it starts.

use tree_sitter::Node;

use super::{
    code::{
        ENDED,
        Kind,
        MOST_TASKS,
        Outcome,
        Round,
        S,
        Scope,
        Task,
        VALUE,
        Writer,
        is_whole,
        refused,
    },
    names::{
        Held,
        any,
        children,
        method,
        plain,
    },
    types::{
        WHOLE,
        is_open,
    },
};

const NOTHING: [&str; 5] = [
    "std::thread::sleep",
    "std::thread::yield_now",
    "std::hint::spin_loop",
    "tokio::time::sleep",
    "tokio::task::yield_now",
];

impl<'t> Writer<'t> {
    /// Writes the statements of `node`. `into` says where its value goes, and the answer is the type
    /// of that value.
    pub(super) fn block(&mut self, node: Node<'t>, into: Option<&str>) -> Outcome<Option<String>> {
        let depth = self.scope.len();
        let mut parts = if node.kind() == "block" {
            children(node)
        } else {
            vec![node]
        };
        let last = parts.last().copied().filter(|last| {
            let step = self.of(*last).ends_with(';');
            !step && last.kind() != "let_declaration"
        });
        if last.is_some() {
            parts.pop();
        }
        for part in parts {
            self.statement(part)?;
        }
        let gives = match last {
            Some(last) => self.tail(plain(last), into)?,
            None => None,
        };
        self.close(depth);
        Ok(gives)
    }

    fn tail(&mut self, node: Node<'t>, into: Option<&str>) -> Outcome<Option<String>> {
        let nested = matches!(node.kind(), "if_expression" | "block" | "unsafe_block");
        if self.is_scope(node) {
            return self.scoped(node, into);
        }
        if nested && self.concerns(node) {
            return if node.kind() == "if_expression" {
                self.choice(node, into)
            } else {
                let inner = if node.kind() == "block" {
                    node
                } else {
                    plain(children(node)[0])
                };
                self.block(inner, into)
            };
        }
        let ty = self.type_of(node);
        let ends = matches!(
            node.kind(),
            "assignment_expression" | "compound_assignment_expr"
        );
        let stops = ["panic!", "unreachable!", "todo!", "unimplemented!"];
        let stops = stops.iter().any(|name| self.of(node).starts_with(name));
        self.lost |=
            ty.is_none() && !ends && !stops && into.is_some_and(|into| !into.contains(".answer"));
        let ty = ty.filter(|ty| ty != "()");
        let Some(into) = into.filter(|into| ty.is_some() || into.contains(".answer")) else {
            self.step(node)?;
            return Ok(None);
        };
        let value = self.step_value(node)?;
        self.write(&into.replace(VALUE, &value));
        Ok(ty)
    }

    /// Gives back what the names after `depth` hold.
    fn close(&mut self, depth: usize) {
        self.release(depth);
        self.scope.truncate(depth);
    }

    fn release(&mut self, depth: usize) {
        let held: Vec<Held> = self.scope[depth..]
            .iter()
            .map(|(_, held)| held.clone())
            .collect();
        for held in held.into_iter().rev() {
            self.give_up(&held);
        }
    }

    fn give_up(&mut self, held: &Held) {
        match held {
            Held::Guard(at) => {
                let field = self.shared[*at].field.clone();
                self.write(&format!("{S}.{field}_held = 0;"));
            }
            Held::Sender(at, true) => {
                let field = self.shared[*at].field.clone();
                self.write(&format!("{S}.{field}_senders -= 1;"));
            }
            Held::Receiver(at, true) => {
                self.begin();
                let field = self.shared[*at].field.clone();
                self.write(&format!("{S}.{field}_open = false;"));
            }
            _ => {}
        }
    }

    fn statement(&mut self, node: Node<'t>) -> Outcome<()> {
        match node.kind() {
            "let_declaration" => self.declare(node),
            "const_item" | "use_declaration" => {
                let name = node.child_by_field_name("name").map(|name| self.of(name));
                let hides = name.is_some_and(|name| self.items_named(name).len() > 1);
                let text = self.of(node);
                let known = ["use std::", "use core::", "use tokio::"];
                let foreign = name.is_none() && !known.iter().any(|start| text.starts_with(start));
                if hides || foreign {
                    return Err(self.unread(node));
                }
                self.items.push(text);
                Ok(())
            }
            kind if kind.ends_with("_item") || kind == "macro_definition" => Err(self.unread(node)),
            _ => self.step(plain(node)),
        }
    }

    fn step(&mut self, node: Node<'t>) -> Outcome<()> {
        if self.waits_only(node)? {
            return Ok(());
        }
        if self.started(node).is_some() {
            return self.start(node).map(|_| ());
        }
        if self.is_scope(node) {
            return self.scoped(node, None).map(|_| ());
        }
        if self.dropped(node)? || self.kept(node)? {
            return Ok(());
        }
        match node.kind() {
            "break_expression" | "continue_expression" => return self.leave(node),
            "return_expression" => return Err(self.unread(node)),
            "if_expression" | "for_expression" | "while_expression" | "loop_expression"
            | "block" | "unsafe_block"
                if self.concerns(node) || self.jumps(node) =>
            {
                return match node.kind() {
                    "if_expression" => self.choice(node, None).map(|_| ()),
                    "for_expression" => self.each(node),
                    "block" => self.block(node, None).map(|_| ()),
                    "unsafe_block" => self.block(plain(children(node)[0]), None).map(|_| ()),
                    _ => self.repeated(node),
                };
            }
            _ => {}
        }
        if self.jumps(node) {
            return Err(self.unread(node));
        }
        let code = self.step_value(node)?;
        if code != "()" {
            self.write(&format!("{code};"));
        }
        Ok(())
    }

    /// Whether `node` only passes time.
    fn waits_only(&self, node: Node<'t>) -> Outcome<bool> {
        let call = match node.kind() {
            "await_expression" => node.named_child(0).map_or(node, plain),
            _ => node,
        };
        let path = call.child_by_field_name("function");
        let path = path.and_then(|path| self.library(path));
        if !path.is_some_and(|path| NOTHING.contains(&&*path)) {
            return Ok(false);
        }
        let given = call.child_by_field_name("arguments");
        let computes = given.is_some_and(|given| {
            any(given, &|node| {
                let path = node.child_by_field_name("function");
                let is_time = path
                    .and_then(|path| self.library(path))
                    .is_some_and(|path| path.starts_with("std::time::Duration::from_"));
                let kinds = [
                    "binary_expression",
                    "unary_expression",
                    "macro_invocation",
                    "index_expression",
                    "block",
                ];
                kinds.contains(&node.kind()) || path.is_some() && !is_time
            })
        });
        if computes {
            return Err(self.unread(node));
        }
        Ok(true)
    }

    /// Whether the code around `self.scope[at]` can also leave its value there.
    fn may_stay(&self, at: usize) -> bool {
        let rounds = &self.tasks[self.task].loops;
        let nested = rounds.last().is_some_and(|round| at < round.depth);
        nested || self.choices.is_some_and(|depth| at < depth)
    }

    /// Whether a `break` or a `continue` in `node` leaves `node`.
    fn jumps(&self, node: Node<'t>) -> bool {
        match node.kind() {
            "break_expression" | "continue_expression" => true,
            "for_expression" | "while_expression" | "loop_expression" => {
                self.of(node).contains("break '") || self.of(node).contains("continue '")
            }
            _ => children(node).into_iter().any(|child| self.jumps(child)),
        }
    }

    fn leave(&mut self, node: Node<'t>) -> Outcome<()> {
        let ends = node.kind() == "break_expression";
        let round = self.tasks[self.task].loops.last();
        let Some((to, depth)) = round
            .filter(|_| children(node).is_empty())
            .map(|round| (if ends { round.ends } else { round.again }, round.depth))
        else {
            return Err(self.unread(node));
        };
        self.release(depth);
        self.go(to);
        let after = self.new_block();
        self.switch(after);
        Ok(())
    }

    fn dropped(&mut self, node: Node<'t>) -> Outcome<bool> {
        let part = |name: &str| node.child_by_field_name(name);
        let (Some(function), Some(arguments)) = (part("function"), part("arguments")) else {
            return Ok(false);
        };
        let is_prelude = self.of(function) == "drop" && !self.paths.declares("drop");
        if !is_prelude
            && self
                .library(function)
                .is_none_or(|path| path != "std::mem::drop")
        {
            return Ok(false);
        }
        let given = children(arguments);
        let name = given.first().map_or("", |given| self.of(*given));
        let Some(at) = self.scope.iter().rposition(|(held, _)| *held == name) else {
            return Ok(false);
        };
        if self.may_stay(at) {
            return Err(self.unread(node));
        }
        let held = std::mem::replace(&mut self.scope[at].1, Held::Gone);
        self.give_up(&held);
        Ok(true)
    }

    /// Whether `node` puts a task into the list that waits for all of them.
    fn kept(&mut self, node: Node<'t>) -> Outcome<bool> {
        let Some((owner, "push", given)) = method(node, self.text) else {
            return Ok(false);
        };
        let name = self.of(owner);
        let Some(at) = self.scope.iter().rposition(|(held, _)| *held == name) else {
            return Ok(false);
        };
        if !matches!(self.scope[at].1, Held::Handles(_)) {
            return Ok(false);
        }
        if self.may_stay(at) {
            return Err(self.unread(node));
        }
        let task = given
            .first()
            .map(|given| self.handle(*given))
            .transpose()?
            .flatten();
        let task = task.ok_or_else(|| self.unread(node))?;
        if let Held::Handles(all) = &mut self.scope[at].1 {
            all.push(task);
        }
        Ok(true)
    }

    /// The task that `node` starts or names.
    fn handle(&mut self, node: Node<'t>) -> Outcome<Option<usize>> {
        let node = plain(node);
        if self.started(node).is_some() {
            return self.start(node).map(Some);
        }
        if let Some((Held::Handle(task), false)) = self.named(node) {
            return Ok(Some(task));
        }
        if node.kind() != "block" {
            return Ok(None);
        }
        let parts = children(node);
        let Some((last, before)) = parts.split_last() else {
            return Ok(None);
        };
        if self.started(*last).is_none() || self.of(*last).ends_with(';') {
            return Ok(None);
        }
        let depth = self.scope.len();
        for part in before {
            self.statement(*part)?;
        }
        let task = self.start(plain(*last))?;
        self.close(depth);
        Ok(Some(task))
    }

    /// What each name of `body` means in the new task `task`, which copies or takes the values. The
    /// last name comes first, because a closure drops what it holds in the order of the first uses.
    fn captured(&mut self, node: Node<'t>, body: Node<'t>, task: usize) -> Outcome<Scope<'t>> {
        let moves = self.of(body).starts_with("move") || self.of(body).starts_with("async move");
        let mut found: Vec<Node<'t>> = Vec::new();
        let mut bound: Vec<&'t str> = Vec::new();
        let mut left = vec![body];
        while let Some(node) = left.pop() {
            if node.kind() == "identifier" {
                found.push(node);
            }
            for part in ["pattern", "parameters"] {
                if let Some(pattern) = node.child_by_field_name(part) {
                    let mut inner = vec![pattern];
                    while let Some(node) = inner.pop() {
                        bound.push(self.of(node));
                        inner.extend(children(node));
                    }
                }
            }
            left.extend(children(node));
        }
        found.sort_by_key(Node::start_byte);
        let mut names: Vec<&'t str> = Vec::new();
        for node in found {
            if !names.contains(&self.of(node)) {
                names.push(self.of(node));
            }
        }
        let mut scope = Vec::new();
        for name in names {
            let Some(at) = self.scope.iter().rposition(|(held, _)| *held == name) else {
                continue;
            };
            let held = self.scope[at].1.clone();
            let is_end = matches!(
                held,
                Held::Sender(..) | Held::Receiver(..) | Held::Handle(_) | Held::Handles(_)
            );
            if is_end && bound.contains(&name) {
                return Err(refused(
                    node,
                    format!("formal needs another name for the inner `{name}` of this task"),
                ));
            }
            let given = match held {
                Held::Guard(_) => {
                    return Err(refused(
                        node,
                        format!("formal cannot give the lock `{name}` to a task"),
                    ));
                }
                Held::Local(field, ty) if moves => {
                    let outer = std::mem::replace(&mut self.task, task);
                    let own = self.field(name, &ty);
                    self.task = outer;
                    let copies =
                        is_whole(&ty) || is_open(&ty) || ["bool", "char"].contains(&ty.as_str());
                    let end = if copies { "" } else { ".clone()" };
                    self.write(&format!("{S}.{own} = {S}.{field}{end};"));
                    if !copies {
                        self.scope[at].1 = Held::Gone;
                    }
                    Held::Local(own, ty)
                }
                Held::Sender(..) | Held::Receiver(..) | Held::Handle(_) | Held::Handles(_)
                    if moves || self.gives_away(body, name) =>
                {
                    if self.may_stay(at) {
                        return Err(self.unread(node));
                    }
                    std::mem::replace(&mut self.scope[at].1, Held::Gone)
                }
                Held::Sender(at, _) => Held::Sender(at, false),
                Held::Receiver(at, _) => Held::Receiver(at, false),
                other => other,
            };
            scope.push((name, given));
        }
        scope.reverse();
        Ok(scope)
    }

    pub(super) fn start(&mut self, node: Node<'t>) -> Outcome<usize> {
        let body = self.started(node).ok_or_else(|| self.unread(node))?;
        if self.choices.is_some() {
            return Err(refused(
                node,
                "formal does not follow a task that only one branch starts",
            ));
        }
        if let Some((owner, ..)) = method(plain(node), self.text)
            && let Some(Held::Scope(scope)) = self.find(self.of(owner))
        {
            self.scoped.push((*scope, self.tasks.len()));
        }
        if body.child_by_field_name("return_type").is_some() {
            return Err(refused(
                body,
                "formal needs the type in the code of the task, not in the head of its closure",
            ));
        }
        let own = matches!(body.kind(), "closure_expression" | "async_block");
        let looped = self.tasks[self.task]
            .loops
            .iter()
            .any(|round| round.again != 0);
        if !own || looped {
            let what = if own {
                "formal needs a fixed count of tasks, such as in `for _ in 0..4`"
            } else {
                "formal follows a task only where its code stands in the call that starts it"
            };
            return Err(refused(node, what));
        }
        let task = self.tasks.len();
        if task == MOST_TASKS {
            return Err(refused(
                node,
                format!("formal follows at most {MOST_TASKS} tasks"),
            ));
        }
        self.tasks.push(Task::new());
        let scope = self.captured(node, body, task)?;
        let outer = (
            std::mem::replace(&mut self.task, task),
            std::mem::replace(&mut self.scope, scope),
            self.choices.take(),
        );
        let inner = if body.kind() == "closure_expression" {
            body.child_by_field_name("body")
        } else {
            children(body)
                .into_iter()
                .find(|part| part.kind() == "block")
        };
        let inner = inner.ok_or_else(|| self.unread(body))?;
        let outer_lost = std::mem::take(&mut self.lost);
        let gives = self.block(inner, Some(&format!("{S}.out_{task} = Some({VALUE});")))?;
        if std::mem::replace(&mut self.lost, outer_lost) {
            if gives.is_some() {
                return Err(refused(
                    inner,
                    "formal needs the type of what this task answers",
                ));
            }
            self.untyped.push(task);
        }
        if let Some(ty) = gives {
            self.fields
                .push((format!("out_{task}"), format!("Option<{ty}>")));
        }
        self.close(0);
        self.go(ENDED);
        (self.task, self.scope, self.choices) = outer;
        self.write(&format!("{S}.at_{task} = 1;"));
        Ok(task)
    }

    /// Whether `body` uses up the value of `name`, so that a closure without `move` owns it too.
    fn gives_away(&self, body: Node<'t>, name: &str) -> bool {
        any(body, &|node| {
            let above = node.parent();
            let lent = above.is_some_and(|above| {
                let field = above
                    .child_by_field_name("field")
                    .map(|field| self.of(field));
                above.kind() == "reference_expression"
                    || field.is_some_and(|field| ["send", "recv", "iter", "clone"].contains(&field))
            });
            node.kind() == "identifier" && self.of(node) == name && !lent
        })
    }

    fn is_scope(&self, node: Node<'t>) -> bool {
        let function = node.child_by_field_name("function");
        let path = function.and_then(|function| self.library(function));
        path.is_some_and(|path| path == "std::thread::scope")
    }

    fn scoped(&mut self, node: Node<'t>, into: Option<&str>) -> Outcome<Option<String>> {
        let given = node
            .child_by_field_name("arguments")
            .map_or_else(Vec::new, children);
        let closure = given
            .first()
            .filter(|given| given.kind() == "closure_expression");
        let closure = closure.ok_or_else(|| self.unread(node))?;
        let part = |name: &str| closure.child_by_field_name(name);
        let (Some(names), Some(body)) = (part("parameters"), part("body")) else {
            return Err(self.unread(node));
        };
        if self.of(*closure).starts_with("move") {
            return Err(refused(
                *closure,
                "formal does not follow a `thread::scope` whose closure takes its values",
            ));
        }
        let names = children(names);
        let name = names.first().ok_or_else(|| self.unread(node))?;
        self.scopes += 1;
        let number = self.scopes;
        self.scope.push((self.of(*name), Held::Scope(number)));
        let found = self.block(body, into)?;
        self.scope.pop();
        let scoped = self.scoped.iter().filter(|(scope, _)| *scope == number);
        let waited: Vec<usize> = scoped.map(|(_, task)| *task).collect();
        for task in waited {
            self.begin();
            self.wait(&format!("{S}.at_{task} != {ENDED} && {S}.at_{task} != 0"));
        }
        Ok(found)
    }

    fn choice(&mut self, node: Node<'t>, into: Option<&str>) -> Outcome<Option<String>> {
        let part = |name: &str| node.child_by_field_name(name);
        let (Some(test), Some(yes)) = (part("condition"), part("consequence")) else {
            return Err(self.unread(node));
        };
        if matches!(test.kind(), "let_condition" | "let_chain") {
            return Err(self.unread(node));
        }
        let test = self.step_value(test)?;
        let (first, second, after) = (self.new_block(), self.new_block(), self.new_block());
        let task = self.task;
        self.write(&format!(
            "{S}.at_{task} = if {test} {{ {first} }} else {{ {second} }};"
        ));
        let outer = self.choices.replace(self.scope.len());
        self.switch(first);
        let mut gives = self.block(yes, into)?;
        self.go(after);
        self.switch(second);
        if let Some(no) = part("alternative") {
            let no = children(no)[0];
            let found = if no.kind() == "if_expression" {
                self.choice(no, into)?
            } else {
                self.block(no, into)?
            };
            gives = gives.or(found);
        }
        self.go(after);
        self.switch(after);
        self.choices = outer;
        Ok(gives)
    }

    fn repeated(&mut self, node: Node<'t>) -> Outcome<()> {
        let part = |name: &str| node.child_by_field_name(name);
        let body = part("body").ok_or_else(|| self.unread(node))?;
        if children(node).iter().any(|child| child.kind() == "label") {
            return Err(self.unread(node));
        }
        if self.asynchronous && !any(node, &|node| node.kind() == "await_expression") {
            return Err(refused(
                node,
                "formal needs an `.await` in this loop of an async task",
            ));
        }
        let test = part("condition");
        if let Some(test) = test.filter(|test| test.kind() == "let_condition") {
            return self.each_message(node, test, body);
        }
        let (head, inner, after) = (self.new_block(), self.new_block(), self.new_block());
        self.go(head);
        self.switch(head);
        if let Some(test) = test {
            let test = self.step_value(test)?;
            let task = self.task;
            self.write(&format!(
                "{S}.at_{task} = if {test} {{ {inner} }} else {{ {after} }};"
            ));
        } else {
            self.go(inner);
        }
        self.round(body, inner, (after, head))
    }

    fn round(
        &mut self,
        body: Node<'t>,
        inner: usize,
        (ends, again): (usize, usize),
    ) -> Outcome<()> {
        let depth = self.scope.len();
        self.round_at(body, inner, (ends, again), depth)
    }

    fn round_at(
        &mut self,
        body: Node<'t>,
        inner: usize,
        (ends, again): (usize, usize),
        depth: usize,
    ) -> Outcome<()> {
        self.tasks[self.task]
            .loops
            .push(Round { ends, again, depth });
        self.switch(inner);
        self.block(body, None)?;
        self.go(again);
        self.tasks[self.task].loops.pop();
        self.switch(ends);
        Ok(())
    }

    /// A loop over the messages of a channel: `while let Ok(x) = rx.recv()` or `for x in rx`.
    fn each_message(&mut self, node: Node<'t>, test: Node<'t>, body: Node<'t>) -> Outcome<()> {
        let part = |name: &str| test.child_by_field_name(name);
        let (Some(pattern), Some(value)) = (part("pattern"), part("value")) else {
            return Err(self.unread(node));
        };
        let name = children(pattern).last().copied();
        let some = pattern
            .child_by_field_name("type")
            .map(|some| self.of(some));
        let taken = self.used(value);
        let (Some((core, Held::Receiver(at, _), "recv")), Some("Ok" | "Some"), Some(name), 2) =
            (taken, some, name, children(pattern).len())
        else {
            return Err(self.unread(node));
        };
        if core.unwrapped {
            return Err(self.unread(node));
        }
        self.messages(node, at, name, body)
    }

    fn messages(
        &mut self,
        node: Node<'t>,
        at: usize,
        name: Node<'t>,
        body: Node<'t>,
    ) -> Outcome<()> {
        if name.kind() != "identifier" && self.of(name) != "_" {
            return Err(self.unread(node));
        }
        let name = self.of(name);
        let ty = format!("__carried_{at}");
        let field = self.field(name, &ty);
        let (head, inner, after) = (self.new_block(), self.new_block(), self.new_block());
        self.go(head);
        self.switch(head);
        let (wait, _) = self.received(at);
        self.wait(&wait);
        let task = self.task;
        let queue = self.shared[at].field.clone();
        self.write(&format!(
            "if {S}.{queue}.is_empty() {{ {S}.at_{task} = {after}; }} else {{ {S}.{field} = {S}.{queue}.remove(0); {S}.at_{task} = {inner}; }}"
        ));
        let depth = self.scope.len();
        self.scope.push((name, Held::Local(field, ty)));
        self.round_at(body, inner, (after, head), depth)?;
        self.scope.pop();
        Ok(())
    }

    fn each(&mut self, node: Node<'t>) -> Outcome<()> {
        let part = |name: &str| node.child_by_field_name(name);
        let (Some(pattern), Some(value), Some(body)) =
            (part("pattern"), part("value"), part("body"))
        else {
            return Err(self.unread(node));
        };
        let value = plain(value);
        if pattern.kind() != "identifier" && self.of(pattern) != "_" {
            return Err(self.unread(node));
        }
        let name = self.of(pattern);
        let (over, owns) = match method(value, self.text) {
            Some((owner, "iter", _)) => (owner, false),
            Some((owner, "into_iter", _)) => (owner, true),
            _ if value.kind() == "reference_expression" => (
                value.child_by_field_name("value").map_or(value, plain),
                false,
            ),
            _ => (value, true),
        };
        match self.find(self.of(over)).cloned() {
            Some(Held::Receiver(at, _)) => {
                let place = self
                    .scope
                    .iter()
                    .rposition(|(held, _)| *held == self.of(over));
                let place = place.filter(|_| owns);
                if place.is_some_and(|place| self.may_stay(place)) {
                    return Err(self.unread(node));
                }
                self.messages(node, at, pattern, body)?;
                if let Some(place) = place {
                    let held = std::mem::replace(&mut self.scope[place].1, Held::Gone);
                    self.give_up(&held);
                }
                return Ok(());
            }
            Some(Held::Handles(tasks)) => {
                let held = tasks.into_iter().map(Held::Handle).collect();
                return self.unrolled(name, held, body);
            }
            _ => {}
        }
        let lent = self
            .uses(value)
            .into_iter()
            .any(|node| self.lock_of(node).is_some());
        if value.kind() != "range_expression" || self.of(value).contains("..=") || lent {
            return Err(self.unread(node));
        }
        let ends = children(value);
        let [from, to] = ends.as_slice() else {
            return Err(self.unread(node));
        };
        if any(body, &|node| self.started(node).is_some()) {
            let held = self.counted(*from, *to)?;
            return self.unrolled(name, held, body);
        }
        let ty = self.range_type(*from, *to);
        let (own, next, end) = (
            self.field(name, &ty),
            self.field(&format!("{name}_next"), &ty),
            self.field(&format!("{name}_end"), &ty),
        );
        let from = self.step_value(*from)?;
        self.write(&format!("{S}.{next} = {from};"));
        let to = self.step_value(*to)?;
        self.write(&format!("{S}.{end} = {to};"));
        let (head, inner, after) = (self.new_block(), self.new_block(), self.new_block());
        self.go(head);
        self.switch(head);
        let task = self.task;
        self.write(&format!(
            "if {S}.{next} < {S}.{end} {{ {S}.{own} = {S}.{next}; {S}.{next} += 1; {S}.at_{task} = {inner}; }} else {{ {S}.at_{task} = {after}; }}"
        ));
        let depth = self.scope.len();
        self.scope.push((name, Held::Local(own, ty)));
        self.round_at(body, inner, (after, head), depth)?;
        self.scope.pop();
        Ok(())
    }

    fn range_type(&self, from: Node<'t>, to: Node<'t>) -> String {
        let (from, to) = (self.type_of(from), self.type_of(to));
        let told = [&from, &to].into_iter().flatten().find(|ty| !is_open(ty));
        told.or(from.as_ref())
            .cloned()
            .unwrap_or_else(|| WHOLE.to_string() + "0_")
    }

    /// How many constants or other items of the file have the name `name`.
    fn items_named(&self, name: &str) -> Vec<Node<'t>> {
        let mut found = Vec::new();
        let mut left = vec![self.root];
        while let Some(node) = left.pop() {
            let own = node.child_by_field_name("name").map(|name| self.of(name));
            if node.kind().ends_with("_item") && own == Some(name) {
                found.push(node);
            }
            left.extend(children(node));
        }
        found
    }

    /// The numbers between two ends that the code states.
    fn counted(&self, from: Node<'t>, to: Node<'t>) -> Outcome<Vec<Held>> {
        let number = |node: Node<'t>| {
            let mut text = self.of(node);
            if let [item] = self.items_named(text).as_slice() {
                let value = item.child_by_field_name("value");
                text = value.map_or(text, |value| self.of(value));
            }
            let digits = text.split(['i', 'u']).next().unwrap_or(text);
            digits.parse::<usize>().ok()
        };
        let (Some(first), Some(last)) = (number(from), number(to)) else {
            return Err(refused(
                to,
                "formal needs a fixed count of tasks, such as in `for _ in 0..4`",
            ));
        };
        if last.saturating_sub(first) >= MOST_TASKS {
            return Err(refused(
                to,
                format!("formal follows at most {MOST_TASKS} tasks"),
            ));
        }
        let ty = self.range_type(from, to);
        Ok((first..last)
            .map(|at| Held::Number(format!("{at}{ty}"), ty.clone()))
            .collect())
    }

    fn unrolled(&mut self, name: &'t str, held: Vec<Held>, body: Node<'t>) -> Outcome<()> {
        for held in held {
            if self.jumps(body) {
                return Err(self.unread(body));
            }
            self.scope.push((name, held));
            self.block(body, None)?;
            self.scope.pop();
        }
        Ok(())
    }

    fn declare(&mut self, node: Node<'t>) -> Outcome<()> {
        let part = |name: &str| node.child_by_field_name(name);
        let (Some(pattern), Some(value)) = (part("pattern"), part("value")) else {
            return Err(self.unread(node));
        };
        let value = plain(value);
        if part("alternative").is_some() {
            return Err(self.unread(node));
        }
        if pattern.kind() == "tuple_pattern" {
            return self.channel(node, pattern, value, part("type"));
        }
        let name = self.of(pattern);
        if name == "_" {
            return self.step(value);
        }
        if pattern.kind() != "identifier" {
            return Err(self.unread(node));
        }
        let lent = value.child_by_field_name("value").map(|value| value.kind());
        let changes = self.of(value).starts_with("&mut");
        let borrows =
            value.kind() == "reference_expression" && lent == Some("identifier") && !changes;
        if let Some((held, copied)) = self.named(value)
            && (borrows || !matches!(held, Held::Local(..)))
            && !matches!(held, Held::Number(..))
        {
            let held = match held {
                Held::Sender(at, _) if copied => {
                    let field = self.shared[at].field.clone();
                    self.write(&format!("{S}.{field}_senders += 1;"));
                    Held::Sender(at, true)
                }
                Held::Shared(at) => Held::Shared(at),
                Held::Local(..) if borrows => held,
                _ => return Err(self.unread(node)),
            };
            self.scope.push((name, held));
            return Ok(());
        }
        if let Some(at) = self.made(name, value, part("type"))? {
            self.scope.push((name, Held::Shared(at)));
            return Ok(());
        }
        if let Some(task) = self.handle(value)? {
            self.check_answer(part("type"), &[task])?;
            self.scope.push((name, Held::Handle(task)));
            return Ok(());
        }
        if let Some(held) = self.handles(node, name, value)? {
            let told = part("type").filter(|told| self.of(*told) != "_");
            let told = told.map(|told| self.inner_type(told, "Vec")).transpose()?;
            if let Held::Handles(tasks) = &held {
                self.check_answer(told.flatten(), tasks)?;
            }
            self.scope.push((name, held));
            return Ok(());
        }
        if let Some(at) = self.locked(value)? {
            self.scope.push((name, Held::Guard(at)));
            return Ok(());
        }
        self.local(node, name, value)
    }

    /// Refuses a type of a handle that says more than the code of its tasks does.
    fn check_answer(&self, told: Option<Node<'t>>, tasks: &[usize]) -> Outcome<()> {
        let Some(told) = told else {
            return Ok(());
        };
        let name = if self.of(told).contains("ScopedJoinHandle") {
            "ScopedJoinHandle"
        } else {
            "JoinHandle"
        };
        let Some(inner) = self.inner_type(told, name)? else {
            return Ok(());
        };
        let inner = self.of(inner);
        let same = |task: &usize| {
            let out = format!("out_{task}");
            let mut fields = self.fields.iter();
            fields.any(|(field, ty)| *field == out && *ty == format!("Option<{inner}>"))
        };
        if inner == "()" || !tasks.is_empty() && tasks.iter().all(same) {
            return Ok(());
        }
        Err(refused(
            told,
            "formal needs the type of the answer in the code of the task",
        ))
    }

    fn local(&mut self, node: Node<'t>, name: &'t str, value: Node<'t>) -> Outcome<()> {
        let told = node
            .child_by_field_name("type")
            .map(|ty| self.of(ty).to_string());
        let untold = || {
            refused(
                node,
                format!("formal needs the type of `{name}`: write it in the `let`"),
            )
        };
        let flows = self.is_scope(value)
            || self.concerns(value)
                && matches!(value.kind(), "if_expression" | "block" | "unsafe_block");
        if flows {
            let field = self.field(name, "");
            let into = format!("{S}.{field} = {VALUE};");
            let outer = std::mem::take(&mut self.lost);
            let found = self.tail(value, Some(&into))?;
            if std::mem::replace(&mut self.lost, outer) {
                return Err(refused(
                    value,
                    format!("formal needs the type of each value that `{name}` can get"),
                ));
            }
            let ty = told.or(found).ok_or_else(untold)?;
            for (held, held_type) in &mut self.fields {
                if *held == field {
                    held_type.clone_from(&ty);
                }
            }
            self.scope.push((name, Held::Local(field, ty)));
            return Ok(());
        }
        let keeps = any(value, &|node| {
            node.kind() == "reference_expression" && !self.uses(node).is_empty()
        });
        if keeps || told.as_ref().is_some_and(|ty| ty.starts_with('&')) {
            return Err(self.unread(node));
        }
        self.start_joined(value)?;
        let ty = told.or_else(|| self.type_of(value)).ok_or_else(untold)?;
        let code = self.started_value(value)?;
        if ty != "()" && code == "()" {
            return Err(refused(
                value,
                "formal needs the type of what this task answers",
            ));
        }
        if ty == "()" {
            self.write(&format!("{code};"));
            return Ok(());
        }
        let field = self.field(name, &ty);
        self.write(&format!("{S}.{field} = {code};"));
        self.scope.push((name, Held::Local(field, ty)));
        Ok(())
    }

    /// Takes the lock that `node` keeps in a variable.
    fn locked(&mut self, node: Node<'t>) -> Outcome<Option<usize>> {
        let Some(at) = self.lock_of(node) else {
            return Ok(None);
        };
        if self.asynchronous && matches!(self.shared[at].kind, Kind::Lock { waits: false }) {
            return Err(refused(
                node,
                "formal does not follow a lock of `std` that an async task keeps",
            ));
        }
        let used = self.use_of(node)?;
        self.begin();
        if let Some(wait) = used.wait {
            self.wait(&wait);
        }
        let (field, holder) = (self.shared[at].field.clone(), self.task + 1);
        self.write(&format!("{S}.{field}_held = {holder};"));
        Ok(Some(at))
    }

    fn channel(
        &mut self,
        node: Node<'t>,
        pattern: Node<'t>,
        value: Node<'t>,
        told: Option<Node<'t>>,
    ) -> Outcome<()> {
        let part = |name: &str| value.child_by_field_name(name);
        let (Some(function), Some(arguments)) = (part("function"), part("arguments")) else {
            return Err(self.unread(node));
        };
        let path = self.library(function).unwrap_or_default();
        let known = [
            "std::sync::mpsc::channel",
            "std::sync::mpsc::sync_channel",
            "tokio::sync::mpsc::channel",
            "tokio::sync::mpsc::unbounded_channel",
        ];
        let given = function.child_by_field_name("type_arguments").map(children);
        let given = given.and_then(|given| given.first().copied());
        let told = match told.map(children).as_deref() {
            Some([sender, receiver]) => {
                let names = ["Sender", "SyncSender", "UnboundedSender"];
                let text = self.of(*sender).split('<').next().unwrap_or_default();
                let last = text.rsplit("::").next().unwrap_or_default();
                let name = names
                    .into_iter()
                    .find(|name| *name == last)
                    .unwrap_or("Sender");
                let sender = self.inner_type(*sender, name)?;
                sender.or(self.inner_type(
                    *receiver,
                    &name
                        .replace("SyncSender", "Receiver")
                        .replace("Sender", "Receiver"),
                )?)
            }
            Some(_) => return Err(self.unread(node)),
            None => None,
        };
        let ty = given.or(told).map_or("", |ty| self.of(ty));
        let ty = if ty == "_" { "" } else { ty };
        let ends = children(pattern);
        let ([sender, receiver], true) = (ends.as_slice(), known.contains(&&*path)) else {
            return Err(self.unread(node));
        };
        let name = |node: Node<'t>| {
            if node.kind() == "mut_pattern" {
                node.named_child(1)
                    .or(node.named_child(0))
                    .map_or("", |inner| self.of(inner))
            } else {
                self.of(node)
            }
        };
        let (sender, receiver) = (name(*sender), name(*receiver));
        let most = children(arguments)
            .first()
            .map(|most| self.of(*most).to_string());
        if most
            .as_ref()
            .is_some_and(|most| most == "0" || most.parse::<u32>().is_err())
        {
            return Err(self.unread(node));
        }
        let at = self.share(sender, ty, &Kind::Channel { most });
        let field = self.shared[at].field.clone();
        self.write(&format!(
            "{S}.{field} = Vec::new(); {S}.{field}_senders = 1; {S}.{field}_open = true;"
        ));
        self.scope.push((sender, Held::Sender(at, true)));
        self.scope.push((receiver, Held::Receiver(at, true)));
        Ok(())
    }

    /// The list of tasks that `name` holds: an empty one that the code fills, or
    /// `(0..4).map(|i| thread::spawn(..)).collect()`.
    fn handles(&mut self, node: Node<'t>, name: &str, value: Node<'t>) -> Outcome<Option<Held>> {
        let function = value.child_by_field_name("function");
        let path = function.map_or("", |function| self.of(function));
        let is_macro = self.of(value).replace(' ', "") == "vec![]";
        if is_macro || ["Vec::new", "Vec::with_capacity"].contains(&path) {
            let told = node.child_by_field_name("type").map(|ty| self.of(ty));
            let starts = |node: Node<'t>| any(node, &|node| self.started(node).is_some());
            let block = node.parent().unwrap_or(node);
            let is_handle = |name: &str| {
                any(block, &|node| {
                    let part = |name: &str| node.child_by_field_name(name);
                    node.kind() == "let_declaration"
                        && part("pattern").is_some_and(|pattern| self.of(pattern) == name)
                        && part("value").is_some_and(starts)
                })
            };
            let fills = any(block, &|node| match method(node, self.text) {
                Some((owner, "push", given)) if self.of(owner) == name => given
                    .first()
                    .is_some_and(|given| starts(*given) || is_handle(self.of(*given))),
                _ => false,
            });
            let is = fills || told.is_some_and(|told| told.contains("JoinHandle"));
            return Ok(is.then(|| Held::Handles(Vec::new())));
        }
        let Some((collected, "collect", _)) = method(value, self.text) else {
            return Ok(None);
        };
        let Some((range, "map", given)) = method(collected, self.text) else {
            return Ok(None);
        };
        let Some(closure) = given.first() else {
            return Ok(None);
        };
        let starts = any(*closure, &|node| self.started(node).is_some());
        if !starts || range.kind() != "range_expression" || self.of(range).contains("..=") {
            return Ok(None);
        }
        let part = |name: &str| closure.child_by_field_name(name);
        let ends = children(range);
        let ([from, to], Some(names), Some(body)) =
            (ends.as_slice(), part("parameters"), part("body"))
        else {
            return Err(self.unread(node));
        };
        let names = children(names);
        let name = names.first().map_or("_", |name| self.of(*name));
        let mut tasks = Vec::new();
        for held in self.counted(*from, *to)? {
            self.scope.push((name, held));
            let task = self.handle(body)?;
            self.scope.pop();
            tasks.push(task.ok_or_else(|| self.unread(body))?);
        }
        Ok(Some(Held::Handles(tasks)))
    }
}
