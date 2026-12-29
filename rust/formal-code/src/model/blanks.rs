//! One part of a function that formal cannot translate, as an answer that nothing is known about.
//! The answer gets each value that the part reads, and each variable that the part can change gets
//! an unknown value.

use std::collections::HashSet;

use tree_sitter::Node;

use super::{
    Refusal,
    outside::WITH,
    shared::{
        Writers,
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

fn exits(syntax: &Syntax<'_>, node: Node<'_>, looped: bool) -> bool {
    let mut inside = looped;
    match node.kind() {
        "closure_expression" | "async_block" => return false,
        "return_expression" | "try_expression" | "yield_expression" => return true,
        "break_expression" | "continue_expression" => {
            let mut cursor = node.walk();
            let labelled = node
                .children(&mut cursor)
                .any(|child| child.kind() == "label");
            return labelled || !looped;
        }
        "loop_expression" | "while_expression" | "for_expression" => inside = true,
        "macro_invocation" => {
            let name = last_name(syntax, node);
            if is_assembly(syntax, node) {
                return false;
            }
            let text = without_marks(name, &without_literals(syntax, node));
            if WRITES.contains(&name) {
                let leaves = ["?", "return", "break", "continue"];
                return leaves.iter().any(|word| text.contains(word));
            }
            let leaves = ["?", "return", "break", "continue", "&mut", "await"];
            return !SAFE.contains(&name) || leaves.iter().any(|word| text.contains(word));
        }
        _ => {}
    }
    let mut cursor = node.walk();
    node.named_children(&mut cursor)
        .any(|child| exits(syntax, child, inside))
}

fn last_name<'t>(syntax: &Syntax<'t>, node: Node<'t>) -> &'t str {
    let name = node.child_by_field_name("macro");
    let name = name.map_or("", |name| syntax.text(name));
    name.rsplit("::").next().unwrap_or(name)
}

/// Whether `node` is assembly that goes on with the code after it. Only `noreturn` and a `label`
/// operand let it do something else.
fn is_assembly(syntax: &Syntax<'_>, node: Node<'_>) -> bool {
    let text = without_literals(syntax, node);
    let mut words = text.split(|letter: char| !letter.is_alphanumeric() && letter != '_');
    last_name(syntax, node) == "asm" && !words.any(|word| ["label", "noreturn"].contains(&word))
}

/// Whether `node` is a macro of another crate, which can return from the function around it. In a
/// loop it could also end the loop, and in a closure or an `async` block it could end that.
fn is_leaving_macro(node: Node<'_>) -> bool {
    if node.kind() != "macro_invocation" {
        return false;
    }
    let mut around = std::iter::successors(node.parent(), Node::parent);
    let end = around.find(|held| {
        matches!(
            held.kind(),
            "function_item"
                | "closure_expression"
                | "async_block"
                | "loop_expression"
                | "while_expression"
                | "for_expression"
        )
    });
    end.is_some_and(|end| end.kind() == "function_item")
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
    pub(super) fn blamed_on(&mut self, node: Node<'t>, why: &Refusal) {
        let inner = self
            .blamed
            .as_ref()
            .is_some_and(|(at, held)| held == why && !self.reach.hopeless.borrow().contains(at));
        if !inner {
            self.blamed = Some((node.id(), why.clone()));
        }
    }

    pub(super) fn left_blank(
        &mut self,
        node: Node<'t>,
        why: &Refusal,
        wanted: bool,
    ) -> Outcome<Option<Value>> {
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
        if !exits(self.syntax, node, false) && !tests(node) {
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
            if exits(self.syntax, part, false) || tests(part) || part.kind() == "arguments" {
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

    fn named_after(&self, node: Node<'t>, why: &Refusal) -> String {
        let name = self.open.last().map_or("", String::as_str);
        let at = node.start_position();
        let (row, column) = (at.row + 1, at.column + 1);
        format!(
            "{name} line {row}{WITH}the code at {row}:{column} ({})",
            why.what
        )
    }

    fn stands_in(&mut self, node: Node<'t>, why: &Refusal, wanted: bool) -> Outcome<Option<Value>> {
        let is_macro = is_leaving_macro(node);
        let leaving = is_macro && !is_assembly(self.syntax, node);
        if !leaving && exits(self.syntax, node, false) {
            return Ok(None);
        }
        let mut around = std::iter::successors(Some(node), Node::parent);
        let Some(function) = around.find(|node| node.kind() == "function_item") else {
            return Ok(None);
        };
        let Some(changed) = self.changed_by(node, function, is_macro && !wanted) else {
            return Ok(None);
        };
        if wanted && !changed.is_empty() && !Writers::is_read(self.syntax, node, function) {
            return Ok(None);
        }
        let known = |word: &str| self.frame.scope.iter().any(|held| held.name == word);
        if Writers::strangers(self.syntax, node, known) {
            return Ok(None);
        }
        let mut names = Vec::new();
        if node.kind() == "let_declaration" {
            let Some(pattern) = node.child_by_field_name("pattern") else {
                return Ok(None);
            };
            if !changed.is_empty() && !Writers::only_read(self.syntax, pattern, function) {
                return Ok(None);
            }
            names = Writers::names(self.syntax, pattern);
        }
        let Some((reads, writes)) = self.used_by(node, &changed) else {
            return Ok(None);
        };
        self.declared_mutable(writes.iter().map(|(name, _)| *name), why)?;
        let answer = if wanted {
            self.cast_answer(node)
        } else {
            Type::Unit
        };
        let mut parts = vec![answer.clone()];
        parts.extend(names.iter().map(|_| self.types.open()));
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
        self.answers[at].leaves = leaving;
        for (at, (_, value)) in writes.iter().enumerate() {
            let part = projection(&found.text, at + 1 + names.len(), count);
            self.line(format!("{} := {part}", value.text));
        }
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
        let text = match count {
            1 => found.text,
            _ => projection(&found.text, 0, count),
        };
        Ok(Some(Value { text, ty: answer }))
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
                || !words.contains(held.name)
                || !seen.insert(held.name)
            {
                continue;
            }
            let bound = self
                .frame
                .pointers
                .iter()
                .any(|(name, _)| *name == held.text);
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
        Some((reads, writes))
    }

    /// The type of an unknown value. The code gives it when `node` is a cast.
    fn cast_answer(&mut self, node: Node<'t>) -> Type {
        let form = self.syntax.form(node).filter(|form| form.kind == "cast");
        let wanted = form.and_then(|form| form.part("type"));
        let cast = wanted.and_then(|wanted| self.cast_type(wanted).ok());
        cast.unwrap_or_else(|| self.types.open())
    }

    fn changed_by(
        &self,
        node: Node<'t>,
        function: Node<'t>,
        declares: bool,
    ) -> Option<Vec<&'t str>> {
        let holders = Writers::of(self.syntax, function);
        let mut changed = holders.changed(self.syntax, node, &self.frame.lent)?;
        changed.extend(self.referring(node, function));
        if declares {
            changed.extend(redeclared(self.syntax, node, function));
        }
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

    fn declared_mutable(&self, names: impl Iterator<Item = &'t str>, why: &Refusal) -> Outcome<()> {
        let mut missing = false;
        for name in names {
            if !self.frame.changed.contains(&name) {
                let place = (self.frame.function, name.to_string());
                missing |= self.reach.written.borrow_mut().insert(place);
            }
        }
        if missing { Err(why.clone()) } else { Ok(()) }
    }
}
