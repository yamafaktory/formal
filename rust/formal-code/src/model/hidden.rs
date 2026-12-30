//! The references that unknown code gives. The model holds what such a reference points at as a value
//! of its own, and code that receives the reference again can change that value.

use std::collections::HashSet;

use tree_sitter::Node;

use super::{
    Refusal,
    foreign::Call,
    outside::COUNT,
    shared::{
        Writers,
        is_plain_type,
    },
    syntax::Syntax,
    translate::{
        Outcome,
        Translator,
    },
    types::Type,
};

const DEEP: usize = 24;

/// Where the value of a Lean expression comes from.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    /// Only from the answer of unknown code.
    Outside,
    /// From such an answer, and perhaps from a variable of the code too.
    Mixed,
    Inside,
}

/// The variables that `text` uses, without what follows a dot.
fn words(text: &str) -> Vec<&str> {
    let part = |letter: char| letter.is_alphanumeric() || "_'.«»".contains(letter);
    let words = text.split(|letter: char| !part(letter));
    let words = words.filter(|word| word.starts_with(|letter: char| !letter.is_ascii_digit()));
    words
        .map(|word| word.split('.').next().unwrap_or(word))
        .collect()
}

/// What the line gives to the variable `name`, when it declares that variable.
fn declared<'a>(line: &'a str, name: &str) -> Option<&'a str> {
    if let Some(rest) = line.strip_prefix("for ") {
        let (held, rest) = rest.split_once(" in ")?;
        return (held == name).then_some(rest);
    }
    let rest = line.strip_prefix("let ")?;
    let rest = rest.strip_prefix("mut ").unwrap_or(rest);
    let rest = rest.strip_prefix(name)?.strip_prefix(' ')?;
    let ends = [rest.find(":= "), rest.find("← ")]
        .into_iter()
        .flatten()
        .min()?;
    Some(&rest[ends..])
}

/// Whether `text` is what formal gives where a chain of conditions fails, which no code reads.
fn is_unused(text: &str) -> bool {
    words(text)
        .iter()
        .all(|word| ["false", "default"].contains(word))
        && text.contains("default")
}

impl<'t> Translator<'_, 't> {
    /// The values that the branches of an `if` give, with the line of each, when the line `at` starts
    /// with `text` one that gives a value.
    fn branches(&self, at: usize, text: &str) -> Option<Vec<(usize, &str)>> {
        text.strip_prefix("← if ")?;
        let lines = &self.frame.lines[at..];
        let depth = lines.first()?.0;
        let within = |(deep, line): &&(usize, String)| *deep > depth || line.starts_with("else");
        let inner = lines.iter().skip(1).take_while(within).zip(at + 1..);
        let given = inner.filter(|((deep, _), _)| *deep == depth + 1);
        let given: Vec<(usize, &str)> = given
            .filter_map(|((_, line), at)| Some((at, line.strip_prefix("pure ")?)))
            .collect();
        (given.len() > 1).then_some(given)
    }

    fn together(&self, parts: &[(usize, &str)], deep: usize) -> Origin {
        let mut origins = parts
            .iter()
            .filter(|(_, part)| !is_unused(part))
            .map(|(at, part)| self.origin_at(part, deep, *at, self.frame.lines[*at].0));
        let first = origins.next().unwrap_or(Origin::Mixed);
        if origins.all(|origin| origin == first) {
            first
        } else {
            Origin::Mixed
        }
    }

    fn origin(&self, text: &str, deep: usize) -> Origin {
        self.origin_at(text, deep, self.frame.lines.len(), self.frame.depth)
    }

    /// Where `text` comes from when it stands right before the line `end`, which is `depth` deep.
    fn origin_at(&self, text: &str, deep: usize, end: usize, depth: usize) -> Origin {
        if text.contains('⦃') {
            return Origin::Outside;
        }
        let open = ["if ", "match ", "default"];
        if deep == 0
            || open
                .iter()
                .any(|start| text[text.find(' ').map_or(0, |at| at + 1)..].starts_with(start))
        {
            return Origin::Mixed;
        }
        let mut found = None;
        for word in words(text) {
            if word == COUNT {
                return Origin::Mixed;
            }
            let own = self.frame.scope.iter().any(|held| held.text == word);
            if !own && !word.starts_with("v'") {
                continue;
            }
            let mut depth = depth;
            let mut lines = self.frame.lines[..end].iter().enumerate().rev();
            let held = lines.find_map(|(at, (deep, line))| {
                depth = depth.min(*deep);
                let held = declared(line, word).filter(|_| *deep == depth);
                held.map(|held| (at, held))
            });
            let held = held.map(|(at, held)| match self.branches(at, held) {
                Some(parts) => self.together(&parts, deep - 1),
                None => self.origin_at(held, deep - 1, at, depth),
            });
            let origin = match held {
                Some(origin) if own && origin != Origin::Inside => Origin::Mixed,
                Some(origin) => origin,
                None if own && self.frame.closure == 0 => Origin::Inside,
                None => Origin::Mixed,
            };
            found = Some(match found {
                None => origin,
                Some(held) if held == origin => origin,
                Some(_) => Origin::Mixed,
            });
        }
        found.unwrap_or(Origin::Inside)
    }

    /// Whether `text` is a value that unknown code gave and that no variable of the code holds.
    pub(super) fn is_given(&self, text: &str) -> bool {
        self.reach.open && self.origin(text, DEEP) == Origin::Outside
    }

    /// Whether the variable `root` can be a reference that unknown code gave, so that a new `value`
    /// also changes something that later unknown code reads.
    pub(super) fn reaches_outside(&self, root: &str, value: &str) -> bool {
        let known = self.reach.open && self.frame.lent.contains(&COUNT);
        let mut scope = self.frame.scope.iter().rev();
        let Some(held) = scope.find(|held| held.text == root).filter(|_| known) else {
            return false;
        };
        let mut lines = self.frame.lines.iter().rev();
        let first = lines.find_map(|(_, line)| declared(line, root));
        let small = matches!(
            self.types.head(&held.ty),
            Type::Int(_) | Type::Bool | Type::Char
        );
        first.is_some_and(|first| self.origin(first, DEEP) != Origin::Inside)
            && !self.just_asked(value)
            && (!small || self.syntax.writes_text(&format!("*{}", held.name)))
    }

    /// Whether `value` is an answer that unknown code gave right before, so that the counter already
    /// stands for it.
    fn just_asked(&self, value: &str) -> bool {
        let answer = value.split('.').next().unwrap_or(value);
        let depth = self.frame.depth;
        let mut lines = self.frame.lines.iter().rev();
        let mut last = lines.by_ref().skip_while(|(deep, line)| {
            let set = line.split_once(" := ");
            *deep == depth && set.is_some_and(|(_, from)| from.split('.').next() == Some(answer))
        });
        let told = last.next().is_some_and(|(deep, line)| {
            *deep == depth
                && line
                    .strip_prefix(COUNT)
                    .is_some_and(|rest| rest.starts_with(" := "))
        });
        told && last
            .next()
            .is_some_and(|(deep, line)| *deep == depth && declared(line, answer).is_some())
    }

    /// Whether each value that the variable `name` ever got came from unknown code.
    pub(super) fn is_only_given(&self, name: &str) -> bool {
        let Some(held) = self.find(name).filter(|_| self.reach.open) else {
            return false;
        };
        let lines = self.frame.lines.iter();
        let mut values = lines.filter_map(|(_, line)| {
            let given = line.strip_prefix(&held.text);
            declared(line, &held.text).or(given.and_then(|rest| rest.strip_prefix(" := ")))
        });
        let mut found = false;
        let apart = values.all(|value| {
            found = true;
            self.origin(value, DEEP) == Origin::Outside
        });
        apart && found
    }

    /// Whether a variable that gets the value of `node` becomes a second name for what the code can
    /// change through `node`. A number is only one when `node` gives the reference itself.
    pub(super) fn makes_second(&self, node: Node<'t>, ty: &Type) -> bool {
        let small = matches!(self.types.head(ty), Type::Int(_) | Type::Bool | Type::Char);
        let computed = !matches!(
            self.syntax.plain(node).kind(),
            "block" | "identifier" | "if_expression" | "match_expression" | "reference_expression"
        );
        !(small && computed) && self.can_write(node)
    }

    pub(super) fn is_hidden(&self, name: &str) -> bool {
        let held = self.find(name);
        !self.frame.lent.contains(&name)
            && held.is_some_and(|held| self.origin(&held.text, DEEP) != Origin::Inside)
    }

    /// The variables that `node` can change when they are references that unknown code gave, and that
    /// the code uses again.
    pub(super) fn passes(&self, node: Node<'t>) -> Vec<(&'t str, Type)> {
        let mut around = std::iter::successors(Some(node), Node::parent);
        let function = around.find(|node| node.kind() == "function_item");
        let Some(function) = function.filter(|_| self.reach.open) else {
            return Vec::new();
        };
        let mut names = Writers::passed(self.syntax, node);
        names.retain(|name| {
            self.find(name).is_some()
                && super::blanks::is_read_after(self.syntax, name, node, function)
                && !self.is_declared_plain(function, name)
                && self.is_hidden(name)
        });
        let names = names.into_iter();
        names
            .filter_map(|name| Some((name, self.find(name)?.ty)))
            .collect()
    }

    fn is_declared_plain(&self, function: Node<'t>, name: &str) -> bool {
        let mut known = self.syntax.plain_locals.borrow_mut();
        let known = known.entry(function.id());
        let names = known.or_insert_with(|| declared_plain(self.syntax, function));
        names.contains(name)
    }

    /// Fails when `call` receives a reference to a value that the model tracks, and does not answer
    /// the new value. Formal then translates the function again with that value in the answer.
    pub(super) fn keeps_track(&mut self, call: &Call<'t>, why: &Refusal) -> Outcome<()> {
        for (name, ty) in &call.passes {
            let ty = self.types.settled(ty, self.integer);
            let ty = ty.unwrap_or(Type::Unit);
            let tracked = match ty {
                Type::Outside(_) | Type::Unit => false,
                Type::Int(_) | Type::Bool | Type::Char => self.is_followed(call.node, name),
                _ => true,
            };
            let changed = (call.node.id(), (*name).to_string());
            if !tracked || self.reach.returned.borrow().contains(&changed) {
                continue;
            }
            self.reach.returned.borrow_mut().insert(changed);
            let mut blanks = self.reach.blanks.borrow_mut();
            blanks.entry(call.node.id()).or_insert_with(|| why.clone());
            return Err(why.clone());
        }
        Ok(())
    }

    /// Whether the function reads what the reference `name` points at with a `*`.
    fn is_followed(&self, node: Node<'t>, name: &str) -> bool {
        let mut around = std::iter::successors(Some(node), Node::parent);
        let function = around.find(|node| node.kind() == "function_item");
        let mut left: Vec<Node<'t>> = function.into_iter().collect();
        while let Some(held) = left.pop() {
            let text = self.syntax.text(held);
            let follows = text.strip_prefix('*').map(str::trim_start) == Some(name);
            if held.kind() == "unary_expression" && follows {
                return true;
            }
            left.extend(Syntax::children(held));
        }
        false
    }

    /// The names that `node` gives new values, because formal learnt that it receives a reference to
    /// each of them.
    pub(super) fn returned_by(&self, node: Node<'t>) -> Vec<&'t str> {
        let returned = self.reach.returned.borrow();
        let own = returned.iter().filter(|(id, _)| *id == node.id());
        let own: Vec<&String> = own.map(|(_, name)| name).collect();
        let scope = self.frame.scope.iter().map(|held| held.name);
        let mut names: Vec<&str> = scope
            .filter(|name| own.iter().any(|held| held == name))
            .collect();
        names.sort_unstable();
        names.dedup();
        names
    }
}

/// The names that a `let` in `node` declares with a type that holds no reference.
fn declared_plain<'t>(syntax: &Syntax<'t>, node: Node<'t>) -> HashSet<&'t str> {
    let mut found = HashSet::new();
    let mut left = vec![node];
    while let Some(held) = left.pop() {
        left.extend(Syntax::children(held));
        let part = |field: &str| held.child_by_field_name(field);
        if held.kind() == "let_declaration"
            && let (Some(pattern), Some(ty)) = (part("pattern"), part("type"))
            && is_plain_type(syntax.text(ty))
        {
            found.insert(syntax.text(pattern));
        }
    }
    found
}
