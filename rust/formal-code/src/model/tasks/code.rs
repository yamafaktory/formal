//! Writes each task as a list of blocks. A block starts with at most one lock, channel, atomic or
//! join, so that no other task can see a point inside the block.
//!
//! A lock that a task gives back, and a task that it starts, can only help the others. So they stay at
//! the end of a block, after Richard Lipton, "Reduction: A Method of Proving Properties of Parallel
//! Programs", CACM 1975, <https://doi.org/10.1145/361227.361234>. No arXiv version exists.

use std::fmt::Write as _;

use tree_sitter::Node;

use super::{
    Machine,
    names::{
        Held,
        any,
        children,
        method,
        plain,
    },
    paths::Paths,
    types::type_of,
};
use crate::model::Refusal;

/// The place of a task that is over.
pub(super) const ENDED: usize = 255;
pub(super) const S: &str = "tasks_";
pub(super) const VALUE: &str = "__value";
pub(super) const MOST_TASKS: usize = 8;

type Input<'t> = (&'t str, (&'static str, &'static str), &'t str);
pub(super) type Outcome<T> = Result<T, Refusal>;
pub(super) type Scope<'t> = Vec<(&'t str, Held)>;

#[derive(Clone)]
pub(super) enum Kind {
    /// `waits` tells the lock of Tokio, which the code awaits, from the one of `std`.
    Lock {
        waits: bool,
    },
    Atomic,
    Channel {
        most: Option<String>,
    },
}

#[derive(Clone)]
pub(super) struct Shared {
    pub(super) field: String,
    pub(super) ty: String,
    pub(super) kind: Kind,
}

/// One use of a shared value: the code that must hold before the block runs, and the value it gives.
pub(super) struct Use {
    pub(super) wait: Option<String>,
    pub(super) value: String,
}

pub(super) struct Round {
    pub(super) ends: usize,
    pub(super) again: usize,
    pub(super) depth: usize,
}

pub(super) struct Task {
    pub(super) blocks: Vec<String>,
    pub(super) at: usize,
    pub(super) loops: Vec<Round>,
}

pub(super) struct Writer<'t> {
    pub(super) text: &'t str,
    pub(super) root: Node<'t>,
    pub(super) fields: Vec<(String, String)>,
    pub(super) shared: Vec<Shared>,
    pub(super) tasks: Vec<Task>,
    pub(super) task: usize,
    pub(super) scope: Scope<'t>,
    pub(super) paths: Paths,
    /// Each task that a `thread::scope` waits for, after the number of that scope.
    pub(super) scoped: Vec<(usize, usize)>,
    pub(super) scopes: usize,
    /// Whether the function or one of its tasks is async.
    pub(super) asynchronous: bool,
    /// Whether the last block ended in a value whose type no line tells.
    pub(super) lost: bool,
    pub(super) weak: Option<Node<'t>>,
    /// The tasks with an answer whose type no line tells.
    pub(super) untyped: Vec<usize>,
    /// The constants that the function declares.
    pub(super) items: Vec<&'t str>,
    /// How many names the function had before the choice around the code.
    pub(super) choices: Option<usize>,
}

pub(super) fn refused(node: Node<'_>, what: impl Into<String>) -> Refusal {
    Refusal {
        file: None,
        line: Some(node.start_position().row + 1),
        what: what.into(),
    }
}

/// A condition of the build on `function`, on what holds it, or on a part of its body.
fn conditional<'t>(function: Node<'t>, text: &str) -> Option<Node<'t>> {
    let is_condition = |node: Node<'_>| {
        let harmless = [
            "#[allow",
            "#[expect",
            "#[inline",
            "#[must_use",
            "#[test",
            "#[tokio::",
        ];
        let line = &text[node.byte_range()];
        node.kind() == "attribute_item" && !harmless.iter().any(|start| line.starts_with(start))
    };
    let mut left = vec![function];
    while let Some(node) = left.pop() {
        if is_condition(node) {
            return Some(node);
        }
        let mut cursor = node.walk();
        left.extend(node.named_children(&mut cursor));
    }
    let mut around = Some(function);
    while let Some(node) = around {
        let mut before = node.prev_named_sibling();
        while let Some(attribute) =
            before.filter(|node| node.is_extra() || node.kind() == "attribute_item")
        {
            if text[attribute.byte_range()].starts_with("#[cfg") {
                return Some(attribute);
            }
            before = attribute.prev_named_sibling();
        }
        around = node.parent();
    }
    None
}

/// Refuses a function in an `impl` or in another function, where the steps have no place.
fn outside(function: Node<'_>) -> Outcome<()> {
    let mut around = function.parent();
    while let Some(node) = around {
        if !["source_file", "mod_item", "declaration_list"].contains(&node.kind()) {
            return Err(refused(
                function,
                "formal needs a function that starts tasks outside of an `impl` and of another function",
            ));
        }
        around = node.parent();
    }
    Ok(())
}

/// The file of `root` with `function` written as the function `turn` of its tasks.
pub(super) fn rewritten<'t>(root: Node<'t>, function: Node<'t>, text: &'t str) -> Outcome<Machine> {
    let part = |name: &str| function.child_by_field_name(name);
    if part("type_parameters").is_some() {
        return Err(refused(
            function,
            "formal needs one type for each value of a function that starts tasks",
        ));
    }
    outside(function)?;
    let mut writer = Writer {
        text,
        root,
        fields: Vec::new(),
        shared: Vec::new(),
        tasks: vec![Task::new()],
        task: 0,
        scope: Vec::new(),
        paths: Paths::of(root, text),
        scoped: Vec::new(),
        scopes: 0,
        asynchronous: any(function, &|node| {
            let mut cursor = node.walk();
            let mut words = node.children(&mut cursor);
            node.kind() == "async_block" || words.any(|word| word.kind() == "async")
        }),
        lost: false,
        weak: None,
        untyped: Vec::new(),
        items: Vec::new(),
        choices: None,
    };
    if let Some(node) = conditional(function, text) {
        return Err(refused(
            node,
            "formal does not follow a condition of the build in a function that starts tasks",
        ));
    }
    let inputs = writer.inputs(part("parameters").map_or_else(Vec::new, children))?;
    let body = part("body").ok_or_else(|| refused(function, "formal needs the body"))?;
    let answer = part("return_type").map(|ty| writer.of(ty).to_string());
    if let Some(ty) = &answer {
        writer
            .fields
            .push(("answer".to_string(), format!("Option<{ty}>")));
    }
    let into = answer
        .as_ref()
        .map(|_| format!("{S}.answer = Some({VALUE});"));
    writer.block(body, into.as_deref())?;
    writer.go(ENDED);
    if let Some(shared) = writer.shared.iter().find(|shared| shared.ty.is_empty()) {
        let what = format!("formal needs the type of what `{}` carries", shared.field);
        return Err(refused(function, what));
    }
    if writer.tasks.iter().any(|task| task.blocks.len() > ENDED) {
        return Err(refused(function, "this function has too many steps"));
    }
    if let (Some(node), true) = (writer.weak, writer.shared.len() > 1) {
        return Err(refused(
            node,
            "formal follows an ordering other than `SeqCst` only where the tasks share one atomic and nothing else",
        ));
    }
    let taken = ["Tasks", "turn"].into_iter().find(|word| {
        text.contains(&format!("{word} "))
            && any(root, &|node| {
                let name = node.child_by_field_name("name");
                name.is_some_and(|name| writer.of(name) == *word)
            })
    });
    if let Some(word) = taken {
        return Err(refused(
            function,
            format!("formal needs the name `{word}` for the tasks"),
        ));
    }
    let extra = inputs.iter().fold(String::new(), |text, (name, _, ty)| {
        format!("{text}, {name}: {ty}")
    });
    let own = format!("\n{}\n", writer.turn(&extra));
    let (before, after) = text.split_at(function.end_byte());
    let last = function.end_position().row + 1;
    let text = format!("{before}{own}{after}");
    Ok(Machine {
        lines: (function.start_position().row + 1, last, own.lines().count()),
        text,
        tasks: writer.tasks.len(),
        inputs: inputs
            .into_iter()
            .map(|(name, (ty, sample), _)| (format!("input_{name} : {ty}"), sample.to_string()))
            .collect(),
        answers: answer.is_some(),
    })
}

pub(super) fn is_whole(ty: &str) -> bool {
    ty.strip_prefix(['i', 'u'])
        .is_some_and(|size| size == "size" || size.parse::<u8>().is_ok())
}

impl Task {
    pub(super) fn new() -> Self {
        Self {
            blocks: vec![String::new(), String::new()],
            at: 1,
            loops: Vec::new(),
        }
    }
}

impl<'t> Writer<'t> {
    /// Each input with its type and a sample in Lean, and its type in the code.
    fn inputs(&mut self, parameters: Vec<Node<'t>>) -> Outcome<Vec<Input<'t>>> {
        let mut inputs = Vec::new();
        for parameter in parameters {
            let (Some(name), Some(ty)) = (
                parameter.child_by_field_name("pattern"),
                parameter.child_by_field_name("type"),
            ) else {
                return Err(refused(
                    parameter,
                    "formal needs a plain input for a function that starts tasks",
                ));
            };
            let (name, ty) = (self.of(name), self.of(ty));
            if self.of(parameter).starts_with("mut ") {
                return Err(refused(
                    parameter,
                    "formal cannot change an input of a function that starts tasks",
                ));
            }
            let sample = match ty {
                "bool" => ("Bool", "true"),
                _ if is_whole(ty) => ("Int", "2"),
                _ => {
                    return Err(refused(
                        parameter,
                        "formal needs a number or a truth value as the input of a function that starts tasks",
                    ));
                }
            };
            inputs.push((name, sample, ty));
            let given = Held::Number(name.to_string(), ty.to_string());
            self.scope.push((name, given));
        }
        Ok(inputs)
    }

    pub(super) fn of(&self, node: Node<'t>) -> &'t str {
        &self.text[node.byte_range()]
    }

    pub(super) fn unread(&self, node: Node<'t>) -> Refusal {
        let line = self.of(node).lines().next().unwrap_or_default();
        refused(node, format!("formal cannot follow `{line}` in a task"))
    }

    pub(super) fn write(&mut self, code: &str) {
        let task = &mut self.tasks[self.task];
        let at = task.at;
        task.blocks[at].push_str(code);
        task.blocks[at].push(' ');
    }

    pub(super) fn new_block(&mut self) -> usize {
        let blocks = &mut self.tasks[self.task].blocks;
        blocks.push(String::new());
        blocks.len() - 1
    }

    pub(super) fn go(&mut self, to: usize) {
        let task = self.task;
        self.write(&format!("{S}.at_{task} = {to};"));
    }

    pub(super) fn switch(&mut self, to: usize) {
        self.tasks[self.task].at = to;
    }

    /// Ends the block, so that other tasks can run before what comes next.
    pub(super) fn begin(&mut self) {
        let task = &self.tasks[self.task];
        if !task.blocks[task.at].is_empty() {
            let next = self.new_block();
            self.go(next);
            self.switch(next);
        }
    }

    pub(super) fn wait(&mut self, busy: &str) {
        self.write(&format!("if {busy} {{ return {S}; }}"));
    }

    pub(super) fn field(&mut self, name: &str, ty: &str) -> String {
        let task = self.task;
        let taken = |field: &str| self.fields.iter().any(|(held, _)| held == field);
        let mut field = format!("{name}_{task}");
        let mut count = 2;
        while taken(&field) {
            field = format!("{name}_{task}_{count}");
            count += 1;
        }
        self.fields.push((field.clone(), ty.to_string()));
        field
    }

    pub(super) fn find(&self, name: &str) -> Option<&Held> {
        self.scope
            .iter()
            .rev()
            .find(|(held, _)| *held == name)
            .map(|(_, held)| held)
    }

    /// What `node` names, through `&`, `Arc::new`, `Arc::clone` and `.clone()`.
    pub(super) fn named(&self, node: Node<'t>) -> Option<(Held, bool)> {
        let node = plain(node);
        match node.kind() {
            "identifier" => self.find(self.of(node)).cloned().map(|held| (held, false)),
            "reference_expression" => self.named(node.child_by_field_name("value")?),
            "call_expression" => {
                let function = node.child_by_field_name("function")?;
                if function.kind() == "field_expression" {
                    let method = self.of(function.child_by_field_name("field")?);
                    let held = self.named(function.child_by_field_name("value")?)?;
                    return (method == "clone").then_some((held.0, true));
                }
                let name = self.paths.library(self.of(function))?;
                let first = *children(node.child_by_field_name("arguments")?).first()?;
                let copies = name == "std::sync::Arc::clone";
                (copies || name == "std::sync::Arc::new")
                    .then(|| self.named(first))
                    .flatten()
                    .map(|(held, _)| (held, copies))
            }
            _ => None,
        }
    }

    pub(super) fn share(&mut self, name: &str, ty: &str, kind: &Kind) -> usize {
        let field = self.field(name, "");
        self.fields.pop();
        self.shared.push(Shared {
            field: field.clone(),
            ty: ty.to_string(),
            kind: kind.clone(),
        });
        let at = self.shared.len() - 1;
        let mut add = |name: String, ty: String| self.fields.push((name, ty));
        match kind {
            Kind::Atomic => add(field, format!("__carried_{at}")),
            Kind::Lock { .. } => {
                add(format!("{field}_held"), "u8".to_string());
                add(field, format!("__carried_{at}"));
            }
            Kind::Channel { .. } => {
                add(format!("{field}_senders"), "u32".to_string());
                add(format!("{field}_open"), "bool".to_string());
                add(field, format!("Vec<__carried_{at}>"));
            }
        }
        at
    }

    /// The code that `node` starts a task with.
    pub(super) fn started(&self, node: Node<'t>) -> Option<Node<'t>> {
        let node = plain(node);
        let function = node.child_by_field_name("function")?;
        let given = children(node.child_by_field_name("arguments")?);
        let starts = match method(node, self.text) {
            Some((owner, name, _)) => {
                name == "spawn" && matches!(self.find(self.of(owner)), Some(Held::Scope(_)))
            }
            None => self.library(function).is_some_and(|path| {
                ["std::thread::spawn", "tokio::spawn", "tokio::task::spawn"].contains(&&*path)
            }),
        };
        given.first().copied().filter(|_| starts)
    }

    pub(super) fn library(&self, path: Node<'t>) -> Option<String> {
        self.paths.library(self.of(path))
    }

    /// The type of the state and the function `turn`.
    fn turn(&self, inputs: &str) -> String {
        let mut text = "#[derive(Clone, PartialEq)]\nstruct Tasks {".to_string();
        let mut start = String::new();
        for task in 0..self.tasks.len() {
            let _ = write!(text, " at_{task}: u8,");
            let _ = write!(start, " at_{task}: {},", u8::from(task == 0));
        }
        for (field, ty) in &self.fields {
            let _ = write!(text, " {field}: {ty},");
            let _ = write!(start, " {field}: Default::default(),");
        }
        for (at, shared) in self.shared.iter().enumerate().rev() {
            text = text.replace(&format!("__carried_{at}"), &shared.ty);
        }
        let _ = write!(
            text,
            " }}\nfn turn(given_: Option<Tasks>, task_: u8{inputs}) -> Tasks {{\n{}\nlet mut {S} = match given_ {{ None => return Tasks {{{start} }}, Some(given_) => given_ }};\nmatch task_ {{\n",
            self.items.join("\n")
        );
        for (number, task) in self.tasks.iter().enumerate() {
            let _ = writeln!(text, "{number} => match {S}.at_{number} {{");
            for (at, block) in task.blocks.iter().enumerate().skip(1) {
                let _ = writeln!(text, "{at} => {{ {block}}}");
            }
            text.push_str("_ => {}\n},\n");
        }
        let _ = write!(text, "_ => {{}}\n}}\n{S}\n}}");
        text
    }

    /// The lock or the atomic that `node` makes.
    /// `told` is the type that the code gives it.
    pub(super) fn made(
        &mut self,
        name: &str,
        node: Node<'t>,
        told: Option<Node<'t>>,
    ) -> Outcome<Option<usize>> {
        let node = plain(node);
        let (Some(function), Some(arguments)) = (
            node.child_by_field_name("function"),
            node.child_by_field_name("arguments"),
        ) else {
            return Ok(None);
        };
        let given = children(arguments);
        let (Some(path), Some(first)) = (self.library(function), given.first().copied()) else {
            return Ok(None);
        };
        if path == "std::sync::Arc::new" {
            let told = told.map(|told| self.inner_type(told, "Arc")).transpose()?;
            return self.made(name, first, told.flatten());
        }
        let atomic = path
            .strip_prefix("std::sync::atomic::Atomic")
            .and_then(|size| size.strip_suffix("::new"));
        let (ty, kind) = if let Some(size) = atomic {
            (Some(size.to_lowercase()), Kind::Atomic)
        } else if ["std::sync::Mutex::new", "tokio::sync::Mutex::new"].contains(&&*path) {
            let told = told
                .map(|told| self.inner_type(told, "Mutex"))
                .transpose()?;
            let told = told.flatten().map(|told| self.of(told).to_string());
            (
                told.or_else(|| self.type_of(first)),
                Kind::Lock {
                    waits: path.starts_with("tokio"),
                },
            )
        } else {
            return Ok(None);
        };
        let ty = ty.ok_or_else(|| refused(first, "formal needs the type of this value"))?;
        let value = self.step_value(first)?;
        let at = self.share(name, &ty, &kind);
        let field = &self.shared[at].field;
        let code = format!("{S}.{field} = {value};");
        self.write(&code);
        Ok(Some(at))
    }

    /// `T` in a type such as `Arc<T>`, when `told` is one. There is none for `_`.
    pub(super) fn inner_type(&self, told: Node<'t>, owner: &str) -> Outcome<Option<Node<'t>>> {
        if self.of(told) == "_" {
            return Ok(None);
        }
        let name = told
            .child_by_field_name("type")
            .map_or("", |name| self.of(name));
        let given = told.child_by_field_name("type_arguments").map(children);
        match given.as_deref() {
            Some([inner]) if name.rsplit("::").next() == Some(owner) => {
                Ok(Some(*inner).filter(|inner| self.of(*inner) != "_"))
            }
            _ => Err(refused(
                told,
                format!("formal needs `{owner}<..>` as this type"),
            )),
        }
    }

    pub(super) fn type_of(&self, node: Node<'t>) -> Option<String> {
        type_of(node, self.text, &|node| self.known_type(node))
    }
}
