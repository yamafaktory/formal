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
        plain,
    },
    types::type_of,
};
use crate::model::Refusal;

/// The place of a task that is over.
pub(super) const ENDED: usize = 255;
pub(super) const S: &str = "tasks_";
pub(super) const VALUE: &str = "__value";
pub(super) const MOST_TASKS: usize = 8;

pub(super) type Outcome<T> = Result<T, Refusal>;
type Scope<'t> = Vec<(&'t str, Held)>;

#[derive(Clone)]
pub(super) enum Kind {
    Lock,
    Atomic,
    Channel { most: Option<String> },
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

/// The file of `root` with `function` written as the function `turn` of its tasks.
pub(super) fn rewritten<'t>(root: Node<'t>, function: Node<'t>, text: &'t str) -> Outcome<Machine> {
    let part = |name: &str| function.child_by_field_name(name);
    if part("type_parameters").is_some() {
        return Err(refused(
            function,
            "formal needs one type for each value of a function that starts tasks",
        ));
    }
    let mut writer = Writer {
        text,
        root,
        fields: Vec::new(),
        shared: Vec::new(),
        tasks: vec![Task::new()],
        task: 0,
        scope: Vec::new(),
        weak: None,
        untyped: Vec::new(),
        items: Vec::new(),
        choices: None,
    };
    let mut inputs = Vec::new();
    for parameter in part("parameters").map_or_else(Vec::new, children) {
        let (Some(name), Some(ty)) = (
            parameter.child_by_field_name("pattern"),
            parameter.child_by_field_name("type"),
        ) else {
            return Err(refused(
                parameter,
                "formal needs a plain input for a function that starts tasks",
            ));
        };
        let (name, ty) = (writer.of(name), writer.of(ty));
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
        inputs.push((format!("{name} : {}", sample.0), sample.1.to_string(), ty));
        let given = Held::Number(name.to_string(), ty.to_string());
        writer.scope.push((name, given));
    }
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
        format!("{text}, {}: {ty}", name.split(' ').next().unwrap_or(name))
    });
    let last = text.lines().count();
    let text = format!("{text}\n{}\n", writer.turn(&extra));
    Ok(Machine {
        lines: (function.start_position().row + 1, last),
        text,
        tasks: writer.tasks.len(),
        inputs: inputs
            .into_iter()
            .map(|(name, sample, _)| (name, sample))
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
                let name = self.of(function);
                let first = *children(node.child_by_field_name("arguments")?).first()?;
                let copies = name.ends_with("Arc::clone");
                (copies || name.ends_with("Arc::new"))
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
            Kind::Lock => {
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

    /// The lock that `node` takes, when it is nothing but that.
    pub(super) fn lock_of(&self, node: Node<'t>) -> Option<usize> {
        let text = self.of(node);
        let (name, rest) = text.split_once('.')?;
        let Some(Held::Shared(at)) = self.find(name.trim()) else {
            return None;
        };
        let is_lock = matches!(self.shared[*at].kind, Kind::Lock);
        let rest = rest.trim();
        let takes = rest == "lock().unwrap()"
            || rest == "lock().await"
            || rest.starts_with("lock().expect(\"") && rest.ends_with("\")");
        (is_lock && takes).then_some(*at)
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
    pub(super) fn made(&mut self, name: &str, node: Node<'t>) -> Outcome<Option<usize>> {
        let node = plain(node);
        let (Some(function), Some(arguments)) = (
            node.child_by_field_name("function"),
            node.child_by_field_name("arguments"),
        ) else {
            return Ok(None);
        };
        let path = self.of(function);
        let Some(first) = children(arguments).first().copied() else {
            return Ok(None);
        };
        if path.ends_with("Arc::new") {
            return self.made(name, first);
        }
        let Some(owner) = path.strip_suffix("::new") else {
            return Ok(None);
        };
        let owner = owner.rsplit("::").next().unwrap_or(owner);
        let (ty, kind) = if owner == "Mutex" {
            (self.type_of(first), Kind::Lock)
        } else if let Some(size) = owner.strip_prefix("Atomic") {
            (Some(size.to_lowercase()), Kind::Atomic)
        } else {
            return Ok(None);
        };
        let ty = ty.ok_or_else(|| refused(first, "formal needs the type of this value"))?;
        let value = self.rewrite(first)?;
        let at = self.share(name, &ty, &kind);
        let field = &self.shared[at].field;
        let code = format!("{S}.{field} = {value};");
        self.write(&code);
        Ok(Some(at))
    }

    pub(super) fn type_of(&self, node: Node<'t>) -> Option<String> {
        type_of(node, self.text, &|node| self.known_type(node))
    }
}
