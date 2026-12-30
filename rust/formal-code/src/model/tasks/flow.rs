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
        plain,
        started,
    },
    types::WHOLE,
};

const NOTHING: [&str; 7] = [
    "thread::sleep(",
    "std::thread::sleep(",
    "thread::yield_now(",
    "std::thread::yield_now(",
    "tokio::time::sleep(",
    "tokio::task::yield_now(",
    "std::hint::spin_loop(",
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
        if ty.is_none() && !ends {
            self.untyped.push(self.task);
        }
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
            "use_declaration" => Ok(()),
            "const_item" => {
                self.items.push(self.of(node));
                Ok(())
            }
            _ => self.step(plain(node)),
        }
    }

    fn step(&mut self, node: Node<'t>) -> Outcome<()> {
        let text = self.of(node);
        if NOTHING.iter().any(|start| text.starts_with(start)) {
            return if self.concerns(node) {
                Err(self.unread(node))
            } else {
                Ok(())
            };
        }
        if started(node, self.text).is_some() {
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
        if !["drop", "mem::drop", "std::mem::drop"].contains(&self.of(function)) {
            return Ok(false);
        }
        let given = children(arguments);
        let name = given.first().map_or("", |given| self.of(*given));
        let Some(at) = self.scope.iter().rposition(|(held, _)| *held == name) else {
            return Ok(false);
        };
        let nested = self.tasks[self.task]
            .loops
            .last()
            .is_some_and(|round| at < round.depth);
        if self.choices.is_some_and(|depth| at < depth) || nested {
            return Err(self.unread(node));
        }
        let held = std::mem::replace(&mut self.scope[at].1, Held::Gone);
        self.give_up(&held);
        Ok(true)
    }

    /// Whether `node` puts a task into the list that waits for all of them.
    fn kept(&mut self, node: Node<'t>) -> Outcome<bool> {
        let Some(function) = node.child_by_field_name("function") else {
            return Ok(false);
        };
        let Some(name) = self.of(function).strip_suffix(".push") else {
            return Ok(false);
        };
        let Some(at) = self.scope.iter().rposition(|(held, _)| *held == name) else {
            return Ok(false);
        };
        if !matches!(self.scope[at].1, Held::Handles(_)) {
            return Ok(false);
        }
        let given = node
            .child_by_field_name("arguments")
            .map_or_else(Vec::new, children);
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
        if started(node, self.text).is_some() {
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
        if started(*last, self.text).is_none() || self.of(*last).ends_with(';') {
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

    pub(super) fn start(&mut self, node: Node<'t>) -> Outcome<usize> {
        let body = started(node, self.text).ok_or_else(|| self.unread(node))?;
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
        let moves = self.of(body).starts_with("move") || self.of(body).starts_with("async move");
        let mut names: Vec<&'t str> = Vec::new();
        let mut left = vec![body];
        while let Some(node) = left.pop() {
            if node.kind() == "identifier" && !names.contains(&self.of(node)) {
                names.push(self.of(node));
            }
            left.extend(children(node));
        }
        names.sort_unstable();
        self.tasks.push(Task::new());
        let mut scope = Vec::new();
        for name in names {
            let Some(at) = self.scope.iter().rposition(|(held, _)| *held == name) else {
                continue;
            };
            let held = self.scope[at].1.clone();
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
                    let copies = is_whole(&ty) || ["bool", "char", WHOLE].contains(&ty.as_str());
                    let end = if copies { "" } else { ".clone()" };
                    self.write(&format!("{S}.{own} = {S}.{field}{end};"));
                    if !copies {
                        self.scope[at].1 = Held::Gone;
                    }
                    Held::Local(own, ty)
                }
                Held::Sender(..) | Held::Receiver(..) | Held::Handle(_) | Held::Handles(_)
                    if moves =>
                {
                    std::mem::replace(&mut self.scope[at].1, Held::Gone)
                }
                Held::Sender(at, _) => Held::Sender(at, false),
                Held::Receiver(at, _) => Held::Receiver(at, false),
                other => other,
            };
            scope.push((name, given));
        }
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
        let gives = self.block(inner, Some(&format!("{S}.out_{task} = Some({VALUE});")))?;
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

    fn is_scope(&self, node: Node<'t>) -> bool {
        let function = node.child_by_field_name("function");
        function
            .is_some_and(|name| ["thread::scope", "std::thread::scope"].contains(&self.of(name)))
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
        let names = children(names);
        let name = names.first().ok_or_else(|| self.unread(node))?;
        let first = self.tasks.len();
        self.scope.push((self.of(*name), Held::Scope));
        let found = self.block(body, into)?;
        self.scope.pop();
        for task in first..self.tasks.len() {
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
        let value = plain(value);
        let taken = self.of(value);
        let end = [".recv()", ".recv().await"]
            .into_iter()
            .find_map(|end| taken.strip_suffix(end));
        let name = self.of(pattern);
        let name = name.strip_prefix("Ok(").or(name.strip_prefix("Some("));
        let name = name.and_then(|name| name.strip_suffix(')'));
        let (Some(Held::Receiver(at, _)), Some(name)) =
            (end.and_then(|name| self.find(name)).cloned(), name)
        else {
            return Err(self.unread(node));
        };
        self.messages(node, at, name, body)
    }

    fn messages(
        &mut self,
        node: Node<'t>,
        at: usize,
        name: &'t str,
        body: Node<'t>,
    ) -> Outcome<()> {
        if !name
            .chars()
            .all(|letter| letter.is_alphanumeric() || letter == '_')
        {
            return Err(self.unread(node));
        }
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
        let (name, value) = (self.of(pattern), plain(value));
        let over = self.of(value);
        let over = over.trim_start_matches('&');
        let over = over
            .strip_suffix(".into_iter()")
            .or(over.strip_suffix(".iter()"))
            .unwrap_or(over);
        match self.find(over).cloned() {
            Some(Held::Receiver(at, _)) => return self.messages(node, at, name, body),
            Some(Held::Handles(tasks)) => {
                let held = tasks.into_iter().map(Held::Handle).collect();
                return self.unrolled(name, held, body);
            }
            _ => {}
        }
        if value.kind() != "range_expression" || self.of(value).contains("..=") {
            return Err(self.unread(node));
        }
        let ends = children(value);
        let [from, to] = ends.as_slice() else {
            return Err(self.unread(node));
        };
        if any(body, &|node| started(node, self.text).is_some()) {
            let held = self.counted(*from, *to)?;
            return self.unrolled(name, held, body);
        }
        let ty = [*from, *to].into_iter().filter_map(|end| self.type_of(end));
        let ty = ty.fold(
            WHOLE.to_string(),
            |ty, found| if found == WHOLE { ty } else { found },
        );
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

    /// The numbers between two ends that the code states.
    fn counted(&self, from: Node<'t>, to: Node<'t>) -> Outcome<Vec<Held>> {
        let number = |node: Node<'t>| {
            let mut text = self.of(node);
            for item in children(self.root) {
                let part = |name: &str| item.child_by_field_name(name).map(|part| self.of(part));
                if item.kind() == "const_item" && part("name") == Some(text) {
                    text = part("value").unwrap_or(text);
                }
            }
            text.parse::<usize>().ok()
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
        let ty = self.type_of(from).unwrap_or_else(|| WHOLE.to_string());
        Ok((first..last)
            .map(|at| Held::Number(at.to_string(), ty.clone()))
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
            return self.channel(node, pattern, value);
        }
        let name = self.of(pattern);
        if name == "_" {
            return self.step(value);
        }
        if pattern.kind() != "identifier" {
            return Err(self.unread(node));
        }
        let borrows = self.of(value).starts_with('&') && !self.of(value).starts_with("&mut");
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
                Held::Local(..) if self.of(value).starts_with('&') => held,
                _ => return Err(self.unread(node)),
            };
            self.scope.push((name, held));
            return Ok(());
        }
        if let Some(at) = self.made(name, value)? {
            self.scope.push((name, Held::Shared(at)));
            return Ok(());
        }
        if let Some(task) = self.handle(value)? {
            self.scope.push((name, Held::Handle(task)));
            return Ok(());
        }
        if let Some(held) = self.handles(node, name, value)? {
            self.scope.push((name, held));
            return Ok(());
        }
        if let Some(at) = self.locked(value)? {
            self.scope.push((name, Held::Guard(at)));
            return Ok(());
        }
        self.local(node, name, value)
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
            let found = self.tail(value, Some(&into))?;
            let ty = told.or(found).ok_or_else(untold)?;
            for (held, held_type) in &mut self.fields {
                if *held == field {
                    held_type.clone_from(&ty);
                }
            }
            self.scope.push((name, Held::Local(field, ty)));
            return Ok(());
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
        let used = self.use_of(node)?;
        self.begin();
        if let Some(wait) = used.wait {
            self.wait(&wait);
        }
        let (field, holder) = (self.shared[at].field.clone(), self.task + 1);
        self.write(&format!("{S}.{field}_held = {holder};"));
        Ok(Some(at))
    }

    fn channel(&mut self, node: Node<'t>, pattern: Node<'t>, value: Node<'t>) -> Outcome<()> {
        let part = |name: &str| value.child_by_field_name(name);
        let (Some(function), Some(arguments)) = (part("function"), part("arguments")) else {
            return Err(self.unread(node));
        };
        let path = self.of(function);
        let (path, ty) = path.split_once("::<").unwrap_or((path, ""));
        let ty = ty.strip_suffix('>').unwrap_or(ty);
        let made = path.rsplit("::").next().unwrap_or(path);
        let ends = children(pattern);
        let ([sender, receiver], true) = (
            ends.as_slice(),
            ["channel", "sync_channel", "unbounded_channel"].contains(&made),
        ) else {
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
            "{S}.{field}_senders = 1; {S}.{field}_open = true;"
        ));
        self.scope.push((sender, Held::Sender(at, true)));
        self.scope.push((receiver, Held::Receiver(at, true)));
        Ok(())
    }

    /// The list of tasks that `name` holds: an empty one that the code fills, or
    /// `(0..4).map(|i| thread::spawn(..)).collect()`.
    fn handles(&mut self, node: Node<'t>, name: &str, value: Node<'t>) -> Outcome<Option<Held>> {
        let list = self.of(value);
        let empty =
            ["Vec::new()", "vec![]"].contains(&list) || list.starts_with("Vec::with_capacity(");
        if empty {
            let block = node.parent().map_or("", |block| self.of(block));
            let push = format!("{name}.push(");
            let fills = block.split(&push).skip(1);
            let mut fills = fills.map(str::trim_start);
            let starts = |text: &str| {
                text.split([';', '{'])
                    .next()
                    .is_some_and(|text| text.contains("spawn("))
            };
            let ty = node
                .child_by_field_name("type")
                .map_or("", |ty| self.of(ty));
            let named = |text: &str| {
                let name = text.split(')').next().unwrap_or_default();
                block.contains(&format!("let {name} = ")) && block.contains("spawn(")
            };
            let is = ty.contains("JoinHandle")
                || fills.clone().any(named)
                || fills
                    .any(|text| starts(text) || text.starts_with('{') && text.contains("spawn("));
            return Ok(is.then(|| Held::Handles(Vec::new())));
        }
        let Some(collected) = value
            .child_by_field_name("function")
            .and_then(|function| function.child_by_field_name("value"))
        else {
            return Ok(None);
        };
        let part = |name: &str| collected.child_by_field_name(name);
        let (Some(function), Some(arguments)) = (part("function"), part("arguments")) else {
            return Ok(None);
        };
        let given = children(arguments);
        let (Some(range), Some(closure)) = (
            function.child_by_field_name("value").map(plain),
            given.first(),
        ) else {
            return Ok(None);
        };
        let starts = any(*closure, &|node| started(node, self.text).is_some());
        if !starts
            || !self.of(function).trim_end().ends_with("map")
            || range.kind() != "range_expression"
        {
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
