//! The state machine of a function that starts threads or tasks. formal writes the function again
//! as one function `turn`, which runs one task from a lock, a channel, an atomic or a join to the next
//! one. The translator then reads `turn` like any other function.
//!
//! Any order of the turns is possible, after Daniel Drodt, "A Complete, Formal Semantics for Rust
//! Source Code", 2026, <https://arxiv.org/abs/2610.06003>.

mod code;
mod flow;
mod names;
mod paths;
mod types;
mod uses;

use std::fmt::Write as _;

use tree_sitter::{
    Node,
    Parser,
};

use super::Refusal;

const WHOLE_TYPES: [&str; 5] = ["i32", "usize", "u64", "u32", "u8"];

/// A file whose function `turn` stands for the tasks of one function.
pub(super) struct Machine {
    text: String,
    /// The first and the last line of the function, and how many lines `turn` adds after it.
    lines: (usize, usize, usize),
    tasks: usize,
    inputs: Vec<(String, String)>,
    answers: bool,
}

/// The machine of the function `name` in `text`. There is none when the function starts no task.
pub(super) fn machine(text: &str, name: &str) -> Option<Result<Machine, Refusal>> {
    if !text.contains("spawn") {
        return None;
    }
    let own = name.rsplit(['.', ':', '#']).next().unwrap_or(name);
    let text = names::plain_checks(text);
    let mut parser = Parser::new();
    parser
        .set_language(&tree_sitter_rust::LANGUAGE.into())
        .ok()?;
    let tree = parser.parse(&text, None)?;
    let function = found(tree.root_node(), &text, own)?;
    let body = function.child_by_field_name("body")?;
    if !names::starts_tasks(body, &text) {
        return None;
    }
    Some(code::rewritten(tree.root_node(), function, &text))
}

fn found<'t>(root: Node<'t>, text: &str, own: &str) -> Option<Node<'t>> {
    let mut left = vec![root];
    let mut functions = Vec::new();
    while let Some(node) = left.pop() {
        let name = node.child_by_field_name("name");
        if node.kind() == "function_item"
            && name.is_some_and(|name| text[name.byte_range()] == *own)
        {
            functions.push(node);
        }
        let mut cursor = node.walk();
        left.extend(node.named_children(&mut cursor));
    }
    match functions.as_slice() {
        [only] => Some(*only),
        _ => None,
    }
}

/// The first name of the machine that `model` declares itself.
fn taken(model: &str) -> Option<&'static str> {
    let own = [
        "State",
        "Action",
        "init",
        "step",
        "no_task_panics",
        "no_deadlock",
    ];
    own.into_iter().find(|own| {
        model.lines().any(|line| {
            let mut words = line
                .split([' ', ':', '(', '{', '.'])
                .filter(|word| !word.is_empty());
            let declares = [
                "def",
                "abbrev",
                "structure",
                "inductive",
                "opaque",
                "instance",
            ];
            words.next().is_some_and(|word| declares.contains(&word)) && words.next() == Some(own)
        })
    })
}

impl Machine {
    /// The Lean machine, once `translate` turns the function `turn` of a file into its model.
    pub(super) fn spec(
        &self,
        name: &str,
        translate: &dyn Fn(&str) -> Result<String, Refusal>,
    ) -> Result<String, Refusal> {
        let open = types::open_types(&self.text);
        let one = open.len() == 1;
        let tried = &WHOLE_TYPES[..if one { WHOLE_TYPES.len() } else { 1 }];
        let mut first = None;
        for ty in tried {
            let text = open
                .iter()
                .fold(self.text.clone(), |text, held| text.replace(held, ty));
            match translate(&text) {
                Ok(model) => {
                    if let Some(word) = taken(&model) {
                        return Err(Refusal {
                            file: None,
                            line: Some(self.lines.0),
                            what: format!("formal needs the name `{word}` for the state machine"),
                        });
                    }
                    return Ok(self.wrapped(name, &model));
                }
                Err(mut why) => {
                    let (own, last, added) = self.lines;
                    why.line = why.line.map(|line| match line {
                        _ if line <= last => line,
                        _ if line <= last + added => own,
                        _ => line - added,
                    });
                    first = first.or(Some(why));
                }
            }
        }
        Err(first.unwrap_or(Refusal {
            file: None,
            line: None,
            what: "formal cannot translate these tasks".to_string(),
        }))
    }

    fn wrapped(&self, name: &str, model: &str) -> String {
        let own = name.rsplit(['.', ':', '#']).next().unwrap_or(name);
        let words = own.split('_').filter(|word| !word.is_empty());
        let space: String = words
            .map(|word| {
                let mut letters = word.chars();
                let first = letters.next().map(char::to_uppercase);
                first
                    .into_iter()
                    .flatten()
                    .chain(letters)
                    .collect::<String>()
            })
            .collect();
        let body = model.split("\ndef turn.valid").next().unwrap_or(model);
        let marks = |line: &&str| !line.starts_with("/-- code: ");
        let body: Vec<&str> = body.lines().filter(marks).collect();
        let body = body.join("\n");
        let mut text = body.replacen("namespace Turn", &format!("namespace {space}"), 1);
        let given = self.given();
        let actions: Vec<String> = (0..self.tasks)
            .map(|task| {
                if task == 0 {
                    "main".to_string()
                } else {
                    format!("task_{task}")
                }
            })
            .collect();
        for (input, sample) in &self.inputs {
            let _ = write!(
                text,
                "\n\n/-- The machine starts with this input. Change it to check another one. -/\ndef {input} := {sample}"
            );
        }
        text.push_str("\n\n/-- The task that runs next, up to its next lock, channel, atomic or join. -/\ninductive Action where\n");
        for action in &actions {
            let _ = writeln!(text, "  | {action}");
        }
        let all = actions.join(", .");
        let _ = write!(
            text,
            "  deriving DecidableEq, Repr\n\ndef Action.samples : List Action := [.{all}]\n\n\
             /-- What each task holds, or `none` when a task panics. -/\n\
             structure State where\n  tasks : Option Tasks\n  deriving DecidableEq, Repr\n\n\
             def init : State := ⟨turn (none, 0{given})⟩\n\n\
             def step (s : State) : Action → State\n"
        );
        for (task, action) in actions.iter().enumerate() {
            let _ = writeln!(
                text,
                "  | .{action} => ⟨s.tasks.bind fun s => turn (some s, {task}{given})⟩"
            );
        }
        let ended = if self.answers {
            "/-- A property of the answer looks like this:\n\
             `def right (s : State) : Prop := s.tasks.all (·.answer.all (· == 2))`. -/\n"
        } else {
            ""
        };
        let _ = write!(
            text,
            "\ndef no_task_panics (s : State) : Prop := s.tasks.isSome\n\n{ended}\
             def no_deadlock (s : State) : Prop :=\n  \
             s.tasks.all (·.at_0 == {}) ∨ Action.samples.any (fun a => decide (step s a ≠ s))\n\n\
             end {space}\n",
            code::ENDED
        );
        text
    }

    fn given(&self) -> String {
        self.inputs.iter().fold(String::new(), |text, (name, _)| {
            let name = name.split(' ').next().unwrap_or(name);
            format!("{text}, {name}")
        })
    }
}
