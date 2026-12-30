//! One part of a function that formal cannot translate, as an answer that nothing is known about.
//! The answer gets each value that the part reads, and each variable that the part can change gets
//! an unknown value.

use std::collections::{
    HashMap,
    HashSet,
};

use tree_sitter::Node;

use super::{
    Refusal,
    labels::Slot,
    lending::lends_raw,
    outside::WITH,
    shared::{
        Writers,
        mentioned,
        without_literals,
    },
    syntax::Syntax,
    translate::{
        Outcome,
        Translator,
        Value,
    },
    types::{
        Type,
        projection,
    },
};

const SAFE: [&str; 24] = [
    "anyhow",
    "assert",
    "assert_eq",
    "assert_ne",
    "concat",
    "debug",
    "debug_assert",
    "debug_assert_eq",
    "env",
    "eprintln",
    "error",
    "format",
    "include_str",
    "info",
    "json",
    "matches",
    "panic",
    "println",
    "todo",
    "trace",
    "unimplemented",
    "unreachable",
    "vec",
    "warn",
];

const TRACES: [&str; 5] = ["debug", "error", "info", "trace", "warn"];

const WRITES: [&str; 5] = ["join", "select", "try_join", "write", "writeln"];

pub(super) fn is_known(name: &str) -> bool {
    SAFE.contains(&name)
        || super::outside::MACROS
            .iter()
            .any(|(names, _)| names.contains(&name))
}

/// How code can leave the code around it: by a `return` or a `?`, by a `break` or a `continue` of the
/// nearest loop, or by another jump.
#[derive(Clone, Copy, Default)]
struct Exits {
    returns: bool,
    turns: bool,
    jumps: bool,
}

impl Exits {
    fn any(self) -> bool {
        self.returns || self.turns || self.jumps
    }

    fn or(self, other: Self) -> Self {
        Self {
            returns: self.returns || other.returns,
            turns: self.turns || other.turns,
            jumps: self.jumps || other.jumps,
        }
    }
}

/// Whether a loop or a block of `gap` takes the jump `node`. A jump without a label ends the nearest
/// loop.
fn stays<'t>(syntax: &Syntax<'t>, node: Node<'t>, gap: Node<'t>) -> bool {
    let label = |node: Node<'t>| {
        let mut cursor = node.walk();
        let mut children = node.children(&mut cursor);
        let label = children.find(|child| child.kind() == "label");
        label.map(|label| syntax.text(label).to_string())
    };
    let wanted = label(node);
    let inside = std::iter::successors(node.parent(), Node::parent).take_while(|held| {
        held.start_byte() >= gap.start_byte() && held.end_byte() <= gap.end_byte()
    });
    let mut inside = inside.take_while(|held| !is_body(held.kind()));
    inside.any(|held| match &wanted {
        Some(_) => label(held) == wanted,
        None => LOOPS.contains(&held.kind()),
    })
}

/// How `node`, which `gap` holds, can leave the gap.
fn exits<'t>(syntax: &Syntax<'t>, node: Node<'t>, gap: Node<'t>) -> Exits {
    let mut found = Exits::default();
    match node.kind() {
        "closure_expression" | "async_block" => return found,
        "return_expression" | "try_expression" => found.returns = true,
        "yield_expression" => found.jumps = true,
        "break_expression" | "continue_expression" if !stays(syntax, node, gap) => {
            found.turns = node.named_child_count() == 0;
            found.jumps = !found.turns;
        }
        "macro_invocation" => {
            if is_assembly(syntax, node) {
                return found;
            }
            let name = last_name(syntax, node);
            let text = without_marks(name, &without_literals(syntax, node));
            let holds = |words: &[&str]| words.iter().any(|word| text.contains(word));
            let known = WRITES.contains(&name) || SAFE.contains(&name);
            let changes = !WRITES.contains(&name) && holds(&["&mut", "await"]);
            return Exits {
                returns: !known || holds(&["?", "return"]),
                turns: !known && is_looped(node) && !stays(syntax, node, gap),
                jumps: (known && changes) || holds(&["break", "continue", "'"]),
            };
        }
        _ => {}
    }
    let mut cursor = node.walk();
    node.named_children(&mut cursor)
        .fold(found, |found, child| found.or(exits(syntax, child, gap)))
}

const LOOPS: [&str; 3] = ["loop_expression", "while_expression", "for_expression"];

/// The nearest function, closure, `async` block or loop around `node` whose kind `wanted` takes.
fn around(node: Node<'_>, wanted: impl Fn(&str) -> bool) -> Option<Node<'_>> {
    let mut around = std::iter::successors(node.parent(), Node::parent);
    around.find(|held| wanted(held.kind()))
}

fn is_body(kind: &str) -> bool {
    ["function_item", "closure_expression", "async_block"].contains(&kind)
}

/// Whether a loop of the same function or closure holds `node`.
fn is_looped(node: Node<'_>) -> bool {
    let held = around(node, |kind| is_body(kind) || LOOPS.contains(&kind));
    held.is_some_and(|held| LOOPS.contains(&held.kind()))
}

fn last_name<'t>(syntax: &Syntax<'t>, node: Node<'t>) -> &'t str {
    let name = node.child_by_field_name("macro");
    let name = name.map_or("", |name| syntax.text(name));
    name.rsplit("::").next().unwrap_or(name)
}

/// Whether `node` is assembly that goes on with the code after it. Only `noreturn` and a `label`
/// operand let it do something else.
fn is_assembly<'t>(syntax: &Syntax<'t>, node: Node<'t>) -> bool {
    let text = without_literals(syntax, node);
    let mut words = text.split(|letter: char| !letter.is_alphanumeric() && letter != '_');
    last_name(syntax, node) == "asm" && !words.any(|word| ["label", "noreturn"].contains(&word))
}

/// The names that the macro `node` receives and that the code after it uses. A macro that stands as
/// a statement can declare such a name again.
fn redeclared<'t>(syntax: &Syntax<'t>, node: Node<'t>, function: Node<'t>) -> Vec<&'t str> {
    let words = |text: &'t str| {
        let words = text.split(|letter: char| !letter.is_alphanumeric() && letter != '_');
        words.filter(|word| !word.is_empty())
    };
    let whole = syntax.text(function);
    let after: HashSet<&str> = words(&whole[node.end_byte() - function.start_byte()..]).collect();
    words(syntax.text(node))
        .filter(|word| after.contains(word))
        .collect()
}

/// Whether the code can read the local `name` after `node`.
pub(super) fn is_read_after<'t>(
    syntax: &Syntax<'t>,
    name: &str,
    node: Node<'t>,
    function: Node<'t>,
) -> bool {
    let mut known = syntax.last_named.borrow_mut();
    let last = known
        .entry(function.id())
        .or_insert_with(|| last_named(syntax, function));
    let mut outer = std::iter::successors(node.parent(), Node::parent);
    last.get(name).is_some_and(|at| *at >= node.end_byte())
        || outer.any(|held| LOOPS.contains(&held.kind()) || held.kind() == "closure_expression")
}

fn last_named<'t>(syntax: &Syntax<'t>, function: Node<'t>) -> HashMap<&'t str, usize> {
    let mut last = HashMap::new();
    let mut left = vec![function];
    while let Some(held) = left.pop() {
        let inner = Syntax::children(held);
        if inner.is_empty() || held.kind().contains("string_literal") {
            let mut names = HashSet::new();
            mentioned(syntax, held, &mut names);
            for name in names {
                let at = last.entry(name).or_insert(0);
                *at = held.start_byte().max(*at);
            }
        } else if held.kind() != "scoped_identifier" {
            left.extend(inner);
        }
    }
    last
}

/// The code of a macro of `tracing`, where `?name` and `%name` say how to print a value.
pub(super) fn without_marks(name: &str, text: &str) -> String {
    if !TRACES.contains(&name) {
        return text.to_string();
    }
    let mut before = ' ';
    let kept = text.chars().filter(|letter| {
        let mark = matches!(letter, '?' | '%') && matches!(before, '(' | ',' | '=');
        if !letter.is_whitespace() {
            before = *letter;
        }
        !mark
    });
    kept.collect()
}

/// The values that some code reads, and those that it changes.
type Used<'t> = (Vec<Value>, Vec<(&'t str, Value)>);

impl<'t> Translator<'_, 't> {
    /// Whether a macro in the loop with the body `body` can end the loop with a `break` of its own.
    pub(super) fn can_turn(&self, body: Node<'t>) -> bool {
        exits(self.syntax, body, body).turns
    }

    /// Whether the code after the loop `node` can run when only a macro ends it. A loop that such a
    /// `break` ends has no value, so it cannot be the answer of a function that gives one.
    pub(super) fn goes_past(&self, node: Node<'t>) -> Outcome<bool> {
        if self.is_last(node) {
            return Ok(self.types.head(&self.frame.result) == Type::Unit);
        }
        let step = node
            .parent()
            .is_some_and(|above| above.kind() == "expression_statement");
        if step {
            Ok(true)
        } else {
            Err(self.unknown(node))
        }
    }

    pub(super) fn blamed_on(&mut self, node: Node<'t>, why: &Refusal) {
        let inner = self
            .blamed
            .as_ref()
            .is_some_and(|(at, held)| held == why && !self.reach.hopeless.borrow().contains(at));
        if !inner {
            self.blamed = Some((self.first_part(node), why.clone()));
        }
    }

    /// What formal leaves out first when it cannot translate `node`: the value that an `if`, a
    /// `match` or a loop starts with, so that the code in its blocks stays. It is `node` itself when
    /// that was not enough.
    pub(super) fn first_part(&self, node: Node<'t>) -> usize {
        let field = match node.kind() {
            "if_expression" | "while_expression" => "condition",
            "for_expression" | "match_expression" => "value",
            _ => return node.id(),
        };
        let mut head = node.child_by_field_name(field);
        while let Some(test) = head.filter(|head| head.kind() == "let_condition") {
            head = test.child_by_field_name("value");
        }
        let known = |id: &usize| {
            self.reach.blanks.borrow().contains_key(id) || self.reach.hopeless.borrow().contains(id)
        };
        let head = head.map(|head| self.syntax.plain(head));
        let head = head.filter(|head| !matches!(head.kind(), "identifier" | "let_chain"));
        let head = head.map(|head| head.id()).filter(|head| !known(head));
        head.filter(|_| !known(&node.id())).unwrap_or(node.id())
    }

    pub(super) fn left_blank(
        &mut self,
        node: Node<'t>,
        why: &Refusal,
        wanted: bool,
    ) -> Outcome<Option<Value>> {
        let leaves = exits(self.syntax, node, node);
        if (leaves.returns || leaves.turns)
            && !leaves.jumps
            && !LOOPS.contains(&node.kind())
            && let Some(inner) = self.part_that_stays(node)
        {
            let mut blanks = self.reach.blanks.borrow_mut();
            blanks.remove(&node.id());
            blanks.insert(inner, why.clone());
            self.reach.parted.set(self.reach.parted.get() + 1);
            return Err(why.clone());
        }
        self.covers(node);
        let known = self.reach.size();
        let found = self.stands_in(node, why, wanted);
        let stuck = found.is_err() && self.reach.size() == known;
        if stuck || matches!(found, Ok(None)) {
            if let Some(inner) = self.part_that_stays(node) {
                self.reach.blanks.borrow_mut().insert(inner, why.clone());
            }
            self.reach.hopeless.borrow_mut().insert(node.id());
            return Err(why.clone());
        }
        found.map(|found| found.filter(|_| wanted))
    }

    fn part_that_stays(&self, node: Node<'t>) -> Option<usize> {
        let tests = |node: Node<'t>| matches!(node.kind(), "let_condition" | "let_chain");
        if !exits(self.syntax, node, node).any() && !tests(node) {
            return None;
        }
        let mut cursor = node.walk();
        let mut ahead = cursor.goto_first_child();
        while ahead {
            let child = cursor.node();
            let field = cursor.field_name();
            ahead = cursor.goto_next_sibling();
            let skipped = matches!(field, Some("pattern" | "type" | "macro" | "alternative"))
                || field == Some("function") && child.kind() != "field_expression"
                || matches!(
                    child.kind(),
                    "block" | "match_block" | "label" | "token_tree" | "field_identifier"
                );
            if !child.is_named() || skipped {
                continue;
            }
            let part = self.syntax.plain(child);
            if exits(self.syntax, part, part).any() || tests(part) || part.kind() == "arguments" {
                if let Some(found) = self.part_that_stays(part) {
                    return Some(found);
                }
            } else if !self.reach.blanks.borrow().contains_key(&part.id())
                && !self.reach.hopeless.borrow().contains(&part.id())
                && self
                    .syntax
                    .form(part)
                    .is_some_and(|form| form.kind != "number")
            {
                return Some(part.id());
            }
        }
        None
    }

    pub(super) fn named_after(&self, node: Node<'t>, why: &Refusal) -> String {
        let name = self.open.last().map_or("", String::as_str);
        let at = node.start_position();
        let (row, column) = (at.row + 1, at.column + 1);
        format!(
            "{name} line {row}{WITH}the code at {row}:{column} ({})",
            why.what
        )
    }

    /// How `node` leaves what is around it, unless one unknown part cannot do that here.
    fn exits_of(&self, node: Node<'t>) -> Option<Exits> {
        let leaves = exits(self.syntax, node, node);
        let body = around(node, is_body).filter(|body| {
            let inner = body.child_by_field_name("body");
            body.kind() == "function_item"
                || body.kind() == "closure_expression"
                    && inner.is_some_and(|inner| inner.id() == self.frame.closure)
        });
        let plain = self.frame.loops > 0 && matches!(self.frame.slots.last(), Some(Slot::None));
        let stuck = leaves.jumps || leaves.turns && (!plain || self.frame.switched);
        (!stuck && (!leaves.returns || body.is_some())).then_some(leaves)
    }

    /// Whether later code, the caller or the state can see the value of `name`, or one that it leads
    /// to.
    fn matters_after(&self, node: Node<'t>, function: Node<'t>, name: &'t str) -> bool {
        let mut names = self.led_to(name);
        names.push(name);
        names.iter().any(|name| {
            self.frame.lent.contains(name)
                || self.is_guard(name)
                || is_read_after(self.syntax, name, node, function)
        })
    }

    /// Writes what unknown code gives back in each variable of `writes`. The code can keep a
    /// reference to one of them in its answer when `can_keep`, or in another one.
    fn write_back(
        &mut self,
        writes: &[(&'t str, Value)],
        part: impl Fn(usize) -> String,
        can_keep: bool,
    ) {
        for (at, (name, value)) in writes.iter().enumerate() {
            let (root, given) = (&value.text, part(at));
            if self.is_pointer(name) {
                self.store(root, &given);
            } else {
                self.line(format!("{root} := {given}"));
            }
        }
        if can_keep || writes.len() > 1 {
            let changed: Vec<&str> = writes.iter().map(|(name, _)| *name).collect();
            self.loses(&changed);
        }
    }

    fn stands_in(&mut self, node: Node<'t>, why: &Refusal, wanted: bool) -> Outcome<Option<Value>> {
        let is_macro = node.kind() == "macro_invocation";
        let Some(leaves) = self.exits_of(node) else {
            return Ok(None);
        };
        let leaving = leaves.returns;
        let mut around = std::iter::successors(Some(node), Node::parent);
        let Some(function) = around.find(|node| node.kind() == "function_item") else {
            return Ok(None);
        };
        let Some(changed) = self.changed_by(node, function, is_macro && !wanted) else {
            return Ok(None);
        };
        self.hides_drop(node, wanted);
        let standard = self.standard_call(node);
        let can_write = !changed.is_empty() && standard.is_none();
        let loose = self.loose_after(node, &changed);
        let raw = lends_raw(self.syntax.text(node));
        if can_write
            && (raw || wanted && !Writers::is_read(self.syntax, node, function))
            && !self.is_loose(loose.as_deref(), why)?
        {
            return Ok(None);
        }
        self.keeps |= raw && self.reaches_lent(&changed);
        let known = |word: &str| self.frame.scope.iter().any(|held| held.name == word);
        if Writers::strangers(self.syntax, &[node], known) {
            return Ok(None);
        }
        let mut names = Vec::new();
        if node.kind() == "let_declaration" {
            let Some(pattern) = node.child_by_field_name("pattern") else {
                return Ok(None);
            };
            if !changed.is_empty()
                && !Writers::only_read(self.syntax, pattern, function)
                && !self.is_loose(loose.as_deref(), why)?
            {
                return Ok(None);
            }
            names = Writers::names(self.syntax, pattern);
        }
        let Some((reads, mut writes)) = self.used_by(node, &changed) else {
            return Ok(None);
        };
        writes.retain(|(name, _)| self.matters_after(node, function, name));
        self.declared_mutable(writes.iter().map(|(name, _)| *name), why)?;
        let answer = if wanted {
            standard.unwrap_or_else(|| self.cast_answer(node))
        } else {
            Type::Unit
        };
        let mut parts = vec![answer.clone()];
        parts.extend(names.iter().map(|_| self.types.open()));
        if leaves.turns {
            parts.push(Type::Option(Box::new(Type::Bool)));
        }
        let first = parts.len();
        parts.extend(writes.iter().map(|(_, value)| value.ty.clone()));
        if leaving {
            parts.push(Type::Option(Box::new(self.frame.result.clone())));
        }
        let count = parts.len();
        let types = parts.clone();
        let gives = match parts.as_slice() {
            [only] => only.clone(),
            _ => Type::Tuple(parts),
        };
        let whole = self.named_after(node, why);
        self.reach.stands_for(&whole, self.syntax.text(node));
        let at = self.answers.len();
        let found = self.asked_with(node, whole, &reads, gives, writes.len())?;
        self.misses_lock();
        self.answers[at].leaves = leaving;
        self.answers[at].loose = loose;
        let changed: Vec<&str> = writes.iter().map(|(name, _)| *name).collect();
        self.answers[at].fixed = self.fixed_among(function, &changed);
        let part = |at: usize| projection(&found.text, at + first, count);
        let can_keep = wanted || !names.is_empty() || raw;
        self.write_back(&writes, part, can_keep);
        for (at, name) in names.iter().enumerate() {
            let value = Value {
                text: projection(&found.text, at + 1, count),
                ty: types[at + 1].clone(),
            };
            self.introduce(name, &value);
        }
        if leaving {
            let early = projection(&found.text, count - 1, count);
            self.left_with(node, &early)?;
        }
        if leaves.turns {
            self.turned_with(&projection(&found.text, first - 1, count));
        }
        let text = match count {
            1 => found.text,
            _ => projection(&found.text, 0, count),
        };
        Ok(Some(Value { text, ty: answer }))
    }

    /// The places in `changed` of the parameters that can keep no reference to another changed
    /// value. What a parameter refers to lives longer than each local, and longer than each other
    /// parameter whose lifetime the signature does not name.
    pub(super) fn fixed_among(&self, function: Node<'t>, changed: &[&'t str]) -> Vec<usize> {
        if self.is_risky(function) {
            return Vec::new();
        }
        let lent = |name: &str| {
            let mut held = self.frame.scope.iter().filter(|held| held.name == name);
            let first = held.next().map(|held| self.types.head(&held.ty).lean());
            let ty = first.filter(|_| held.next().is_none());
            let pointer = |ty: String| self.names_pointer(&ty, &mut Vec::new());
            self.frame.lent.contains(&name) && ty.is_some_and(|ty| !pointer(ty))
        };
        let named: Vec<bool> = changed
            .iter()
            .map(|name| lent(name) && self.names_lifetime(function, name))
            .collect();
        let fixed = |at: &usize| {
            let own = changed[*at];
            let mut others = (0..changed.len()).filter(|other| other != at);
            let can = named[*at] || own == "self";
            lent(own) && !(can && others.any(|other| named[other]))
        };
        (0..changed.len()).filter(fixed).collect()
    }

    /// Whether the type of the parameter `name` can hold a lifetime with a name. Formal reads the
    /// code with blanks in the place of each lifetime.
    fn names_lifetime(&self, function: Node<'t>, name: &str) -> bool {
        let Some(list) = function.child_by_field_name("parameters") else {
            return true;
        };
        let mut own = Syntax::children(list).into_iter().filter(|held| {
            let pattern = held.child_by_field_name("pattern");
            pattern.is_some_and(|pattern| self.syntax.text(pattern) == name)
        });
        let ty = own.next().and_then(|held| held.child_by_field_name("type"));
        let Some(ty) = ty else {
            return name != "self";
        };
        let text = self.syntax.text(ty);
        let after = self.syntax.after(ty);
        text.contains("  ") || text.contains("< ") || after.starts_with(' ')
    }

    /// The values that `node` uses. There are none when one of them is a pointer or a function.
    fn used_by(&self, node: Node<'t>, changed: &[&'t str]) -> Option<Used<'t>> {
        let text = self.syntax.text(node);
        let words: HashSet<&str> = text
            .split(|letter: char| !letter.is_alphanumeric() && letter != '_')
            .collect();
        let mut seen = HashSet::new();
        let mut reads = Vec::new();
        let mut writes = Vec::new();
        for held in self.frame.scope.iter().rev() {
            if held.name == super::outside::COUNT
                || !words.contains(held.name) && !changed.contains(&held.name)
                || !seen.insert(held.name)
            {
                continue;
            }
            let bound = self.is_pointer(held.name) && !self.is_steady_pointer(node, held.name);
            if bound || matches!(self.types.head(&held.ty), Type::Function(_)) {
                return None;
            }
            let value = Value {
                text: held.text.clone(),
                ty: held.ty.clone(),
            };
            if changed.contains(&held.name) {
                writes.push((held.name, value.clone()));
            }
            reads.push(value);
        }
        writes.sort_by_key(|(name, _)| std::cmp::Reverse(self.led_to(name).len()));
        Some((reads, writes))
    }

    /// The type of an unknown value. The code gives it when `node` is a cast.
    fn cast_answer(&mut self, node: Node<'t>) -> Type {
        let form = self.syntax.form(node).filter(|form| form.kind == "cast");
        let wanted = form.and_then(|form| form.part("type"));
        let cast = wanted.and_then(|wanted| self.cast_type(wanted).ok());
        cast.unwrap_or_else(|| self.types.open())
    }

    pub(super) fn changed_by(
        &self,
        node: Node<'t>,
        function: Node<'t>,
        declares: bool,
    ) -> Option<Vec<&'t str>> {
        let holders = Writers::of(self.syntax, function, &self.plain.borrow());
        let mut lent = self.frame.lent.clone();
        let scope = self.frame.scope.iter().map(|held| held.name);
        lent.extend(scope.filter(|name| self.is_pointer(name) || self.is_only_given(name)));
        let mut changed = holders.changed(self.syntax, node, &lent)?;
        changed.extend(self.referring(node, function));
        changed.extend(self.returned_by(node));
        if declares {
            changed.extend(redeclared(self.syntax, node, function));
        }
        changed.sort_unstable();
        changed.dedup();
        Some(changed)
    }

    /// Returns from the function with the value that `early` holds, when it holds one.
    fn left_with(&mut self, node: Node<'t>, early: &str) -> Outcome<()> {
        let left = self.fresh();
        self.line(format!("if let some {left} := {early} then"));
        self.frame.depth += 1;
        self.answer(node, &left)?;
        self.frame.depth -= 1;
        Ok(())
    }

    /// Ends the loop when `way` holds `true`, and goes to its next round when it holds `false`.
    fn turned_with(&mut self, way: &str) {
        for (held, step) in [("true", "break"), ("false", "continue")] {
            self.line(format!("if {way} == some {held} then"));
            self.frame.depth += 1;
            self.line(step.to_string());
            self.frame.depth -= 1;
        }
    }

    pub(super) fn declared_mutable(
        &self,
        names: impl Iterator<Item = &'t str>,
        why: &Refusal,
    ) -> Outcome<()> {
        let mut missing = false;
        for name in names {
            if !self.frame.changed.contains(&name) {
                let place = (self.frame.function, name.to_string());
                let mut written = self.reach.written.borrow_mut();
                missing |= written.insert(place);
                let body = match self.frame.held_body {
                    0 => self.frame.closure,
                    body => body,
                };
                if body != 0 {
                    missing |= written.insert((body, name.to_string()));
                }
            }
        }
        if missing { Err(why.clone()) } else { Ok(()) }
    }
}
