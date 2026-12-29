//! The parts of a model that stand for what no file here holds.

use std::{
    collections::HashMap,
    fmt::Write as _,
};

use tree_sitter::Node;

use super::{
    Refusal,
    lean::escaped,
    outside::WITH,
    translate::{
        Outcome,
        Translator,
        refusal,
    },
    types::{
        Type,
        Types,
        projection,
        width_of,
    },
};

#[derive(Clone)]
pub(super) struct Call<'t> {
    pub(super) node: Node<'t>,
    pub(super) whole: String,
    pub(super) name: String,
    pub(super) takes: Vec<Type>,
    pub(super) gives: Type,
    pub(super) stops: bool,
    pub(super) changes: usize,
    /// Whether the last part of the answer is what the function around it returns at once.
    pub(super) leaves: bool,
}

#[derive(Clone, PartialEq)]
pub(super) struct Foreign {
    whole: String,
    pub(super) name: String,
    takes: Vec<Type>,
    gives: Type,
    stops: bool,
}

impl Foreign {
    fn render(&self, sources: &HashMap<String, String>) -> String {
        let name = &self.name;
        let mut heads = "(n : Int)".to_string();
        let mut names = "n".to_string();
        for (at, ty) in self.takes.iter().enumerate() {
            let _ = write!(heads, " (x{at} : {})", ty.lean());
            let _ = write!(names, " x{at}");
        }
        let stops = if self.stops {
            ", or `none` when it stops"
        } else {
            ""
        };
        let doc = format!(
            "/-- What {} answers{stops}. Nothing here says how. `n` counts the calls. {} -/\n",
            spoken(&self.whole),
            gap(sources.get(&self.whole).unwrap_or(&self.whole))
        );
        let gives = self.gives.lean();
        let gives = if self.stops {
            format!("Option {gives}")
        } else {
            gives
        };
        let value = format!("({name}.any {names})");
        let kept = if self.stops {
            let inner = fitted(&self.gives, "y", 0);
            inner.map(|inner| format!("(Option.map (fun y => {inner}) {value})"))
        } else {
            fitted(&self.gives, &value, 0)
        };
        match kept {
            Some(kept) => format!(
                "{doc}opaque {name}.any {heads} : {gives}\n\ndef {name} {heads} : {gives} := {kept}\n\n"
            ),
            None => format!("{doc}opaque {name} {heads} : {gives}\n\n"),
        }
    }
}

pub(super) fn plain(text: &str) -> String {
    let (head, more) = text.split_once(WITH).unwrap_or((text, ""));
    let answers = more.matches("()").count();
    let text = format!("{head}{}", "()".repeat(answers)).replace("()", " answer ");
    let mut name = String::new();
    for letter in text.chars() {
        if letter.is_ascii_alphanumeric() {
            name.push(letter);
        } else if !name.ends_with('_') {
            name.push('_');
        }
    }
    let name = name.trim_matches('_');
    if name.starts_with(|letter: char| letter.is_ascii_alphabetic()) {
        name.to_string()
    } else {
        format!("value_{name}").trim_end_matches('_').to_string()
    }
}

pub(super) fn fitted(ty: &Type, value: &str, depth: usize) -> Option<String> {
    let item = format!("y{depth}");
    let inside = |ty: &Type| fitted(ty, &item, depth + 1);
    Some(match ty {
        Type::Int(name) => format!("({}.wrap {value})", width_of(name)?.name),
        Type::Option(inner) => format!("(Option.map (fun {item} => {}) {value})", inside(inner)?),
        Type::List(inner) => format!("(List.map (fun {item} => {}) {value})", inside(inner)?),
        Type::Named(_, inner) => fitted(inner, value, depth)?,
        Type::Tuple(parts) => {
            let texts = parts.iter().enumerate().map(|(at, ty)| {
                let part = projection(value, at, parts.len());
                let kept = fitted(ty, &part, depth);
                (kept.is_some(), kept.unwrap_or(part))
            });
            let texts: Vec<(bool, String)> = texts.collect();
            if !texts.iter().any(|(kept, _)| *kept) {
                return None;
            }
            let texts: Vec<String> = texts.into_iter().map(|(_, text)| text).collect();
            format!("({})", texts.join(", "))
        }
        _ => return None,
    })
}

fn spoken(whole: &str) -> String {
    let said = match whole.split_once(WITH) {
        Some((head, more)) => format!("`{head}` with {more}"),
        None => format!("`{whole}`"),
    };
    commented(&said)
}

pub(super) fn commented(text: &str) -> String {
    text.replace("-/", "- /").replace("/-", "/ -")
}

pub(super) fn declarations(types: &[(String, String)]) -> String {
    let mut text = String::new();
    for (name, whole) in types {
        let more = if whole.contains(WITH) {
            "which formal knows nothing about"
        } else {
            "which no file here holds"
        };
        let _ = write!(
            text,
            "/-- A value of {}, {more}. `id` says which value it is, not what it holds: two equal \
             ones can hold different things at different times. -/\nstructure {name} where\n  id : \
             Nat\n  deriving DecidableEq, Repr, Inhabited\n\n",
            spoken(whole)
        );
    }
    text
}

/// The line of a doc comment that says which code an unknown part stands for.
pub(super) fn gap(code: &str) -> String {
    let code = code.split_whitespace().collect::<Vec<_>>().join(" ");
    commented(&format!("gap: {code}"))
}

pub(super) fn functions(found: &[Foreign], sources: &HashMap<String, String>) -> String {
    found.iter().map(|held| held.render(sources)).collect()
}

impl<'t> Translator<'_, 't> {
    fn blame_around(&mut self, node: Node<'t>, why: &Refusal) {
        self.blame_from(node.parent(), why);
    }

    /// The first code that computes with a part of `gives` whose type is still unknown.
    fn computed_with(&self, gives: &Type) -> Option<Node<'t>> {
        let mut left = Vec::new();
        self.types.unknowns(gives, &mut left);
        let mut numbered = self.numbered.iter();
        let found = numbered.find(|(_, ty)| {
            let mut part = Vec::new();
            self.types.unknowns(ty, &mut part);
            part.iter().any(|ty| left.contains(ty))
        });
        found.map(|(node, _)| *node)
    }

    fn blame_from(&mut self, mut above: Option<Node<'t>>, why: &Refusal) {
        while let Some(held) = above {
            let known = self.reach.blanks.borrow().contains_key(&held.id());
            if held.kind() == "function_item" {
                return;
            }
            if !known && (held.kind().contains("expression") || held.kind() == "let_declaration") {
                self.blamed = Some((held.id(), why.clone()));
                return;
            }
            above = held.parent();
        }
    }

    /// Gives an unknown type to each value of an open model whose type no code tells, then names
    /// each unknown answer. The numbers say how many answers, types and marked types came before
    /// this function.
    pub(super) fn settle_rest(
        &mut self,
        name: &str,
        (answers, types, marked): (usize, usize, usize),
        lines: &mut [(usize, String)],
    ) -> Outcome<()> {
        if self.reach.open {
            self.settle_free(name, answers, types, marked);
        }
        self.name_answers(answers, lines)
    }

    fn settle_free(&mut self, name: &str, answers: usize, types: usize, marked: usize) {
        let mut held: Vec<Type> = self.marked[marked..].to_vec();
        held.extend(
            self.answers[answers..]
                .iter()
                .flat_map(|call| call.takes.clone()),
        );
        for ty in held {
            let mut left = Vec::new();
            self.types.unknowns(&ty, &mut left);
            left.retain(|ty| !self.types.is_number(ty) && Types::is_since(ty, types));
            for part in left {
                let order = self.outer_types.len();
                let unknown = self.unnamed_answer(name, order);
                self.types.unify(&part, &unknown);
            }
        }
    }

    pub(super) fn settle_answers(&mut self, from: usize) -> Outcome<()> {
        for at in from..self.answers.len() {
            let gives = self.answers[at].gives.clone();
            let mut left = Vec::new();
            self.types.unknowns(&gives, &mut left);
            left.retain(|ty| !self.types.is_number(ty));
            for (order, part) in left.iter().enumerate() {
                let whole = self.answers[at].whole.clone();
                let ty = self.unnamed_answer(&whole, order);
                self.types.unify(part, &ty);
            }
            if !self.is_settled(&gives) {
                let node = self.answers[at].node;
                let why = refusal(
                    node,
                    "formal cannot tell the type of the answer of code outside the file",
                );
                match self.computed_with(&gives) {
                    Some(held) => self.blame_from(Some(held), &why),
                    None => self.blame_around(node, &why),
                }
                return Err(why);
            }
        }
        Ok(())
    }

    fn is_function_here(&self, name: &str) -> bool {
        let ends = name.match_indices('_').map(|(at, _)| at + 1);
        std::iter::once(0).chain(ends).any(|at| {
            let functions = self.syntax.named("function", &name[at..]);
            let mut functions = functions.into_iter();
            functions.any(|node| self.whole(node, &name[at..]).replace('.', "_") == name)
        })
    }

    fn name_answers(&mut self, from: usize, lines: &mut [(usize, String)]) -> Outcome<()> {
        let here = self.open.last();
        let repeats = here.is_some_and(|name| self.recursive.contains(name));
        for (at, call) in self.answers.split_off(from).into_iter().enumerate() {
            let settled = |ty: &Type| {
                self.types
                    .settled(ty, self.integer)
                    .ok_or_else(|| refusal(call.node, "formal cannot tell the type of each value"))
            };
            let gives = settled(&call.gives)?;
            let lending = self.is_lending(call.node);
            let (goes_on, early) = gives.without_early(call.leaves);
            let linked = goes_on.can_link(call.changes)
                || goes_on.can_hold(call.changes) && lending
                || call.leaves && lending;
            self.keeps |= linked || call.changes > 0 && early.is_some_and(Type::is_linked);
            if linked && (repeats || !self.is_final(call.node)) {
                let why = refusal(
                    call.node,
                    "code that formal cannot translate can keep a reference to what it changes",
                );
                self.blame_around(call.node, &why);
                return Err(why);
            }
            let mut found = Foreign {
                whole: call.whole,
                name: escaped(&call.name),
                takes: call.takes.iter().map(settled).collect::<Outcome<_>>()?,
                gives,
                stops: call.stops,
            };
            if self.is_function_here(&found.name) {
                found.name.push('\'');
            }
            while self
                .foreigners
                .iter()
                .any(|held| held.name == found.name && *held != found)
                || self.outer_types.iter().any(|(name, _)| *name == found.name)
            {
                found.name.push('\'');
            }
            let mark = format!("⦃{}⦄", from + at);
            for (_, line) in &mut *lines {
                *line = line.replace(&mark, &found.name);
            }
            if !self.foreigners.contains(&found) {
                self.foreigners.push(found);
            }
        }
        Ok(())
    }
}
