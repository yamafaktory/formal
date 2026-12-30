//! A function that an `if` or a `match` chooses, such as `let f = if wide { a } else { b };`. The
//! choice becomes a number, and `f` becomes a closure that calls the function of that number. So
//! the condition still runs once, where the code has it.

use tree_sitter::Node;

use super::parted::{
    is_name,
    lines,
};

fn children(node: Node<'_>) -> Vec<Node<'_>> {
    let mut cursor = node.walk();
    node.named_children(&mut cursor).collect()
}

struct Choice<'s> {
    source: &'s str,
    text: String,
    at: usize,
    functions: Vec<&'s str>,
}

impl Choice<'_> {
    fn path(&mut self, node: Node<'_>) -> Option<()> {
        let mut inner = node;
        while inner.kind() == "type_cast_expression" {
            inner = inner.child_by_field_name("value")?;
        }
        let path = &self.source[inner.byte_range()];
        let last = path.split("::<").next()?.rsplit("::").next()?;
        let known = matches!(
            inner.kind(),
            "identifier" | "scoped_identifier" | "generic_function"
        );
        if !known || !last.starts_with(|letter: char| letter.is_lowercase() || letter == '_') {
            return None;
        }
        let known = self.functions.iter().position(|held| *held == path);
        let order = known.unwrap_or_else(|| {
            self.functions.push(path);
            self.functions.len() - 1
        });
        self.text += &self.source[self.at..node.start_byte()];
        self.text += &order.to_string();
        self.at = node.end_byte();
        Some(())
    }

    /// Puts a number in the place of each function that `node` can answer.
    fn read(&mut self, node: Node<'_>) -> Option<()> {
        let part = |name: &str| node.child_by_field_name(name);
        match node.kind() {
            "if_expression" => {
                self.read(part("consequence")?)?;
                let other = part("alternative")?;
                self.read(*children(other).last()?)
            }
            "match_expression" => {
                for arm in children(part("body")?) {
                    if arm.kind() == "match_arm" {
                        self.read(arm.child_by_field_name("value")?)?;
                    }
                }
                Some(())
            }
            "block" | "parenthesized_expression" => self.read(*children(node).last()?),
            "expression_statement" => {
                let inner = *children(node).first()?;
                let ends = !self.source[node.byte_range()].ends_with(';');
                (ends || leaves(inner, self.source)).then_some(())?;
                self.read(inner)
            }
            _ if leaves(node, self.source) => Some(()),
            _ => self.path(node),
        }
    }
}

fn leaves(node: Node<'_>, source: &str) -> bool {
    let text = &source[node.byte_range()];
    match node.kind() {
        "return_expression" | "break_expression" | "continue_expression" => true,
        "macro_invocation" => ["panic!", "unreachable!", "todo!", "unimplemented!"]
            .iter()
            .any(|name| text.starts_with(name)),
        _ => false,
    }
}

/// How many values the code after `node` gives to the function `name`.
fn given_to(name: &str, node: Node<'_>, source: &str) -> Option<usize> {
    if node.kind() == "call_expression"
        && let Some(function) = node.child_by_field_name("function")
        && let Some(arguments) = node.child_by_field_name("arguments")
        && &source[function.byte_range()] == name
    {
        return Some(children(arguments).len());
    }
    children(node)
        .into_iter()
        .find_map(|child| given_to(name, child, source))
}

pub(super) fn chosen_function(node: Node<'_>, source: &str) -> Option<String> {
    let part = |name: &str| node.child_by_field_name(name);
    if node.kind() != "let_declaration" || part("alternative").is_some() {
        return None;
    }
    let value = part("value")?;
    if !matches!(value.kind(), "if_expression" | "match_expression") {
        return None;
    }
    let name = &source[part("pattern")?.byte_range()];
    let held = format!("{name}_chosen");
    if !is_name(name) || source.contains(&held) {
        return None;
    }
    let mut after = std::iter::successors(node.next_named_sibling(), Node::next_named_sibling);
    let count = after.find_map(|node| given_to(name, node, source))?;
    let mut choice = Choice {
        source,
        text: String::new(),
        at: value.start_byte(),
        functions: Vec::new(),
    };
    choice.read(value)?;
    let text = choice.text + &source[choice.at..value.end_byte()];
    let (last, others) = choice.functions.split_last()?;
    let taken: Vec<String> = (0..count).map(|at| format!("{name}_given{at}")).collect();
    let taken = taken.join(", ");
    let calls = others
        .iter()
        .enumerate()
        .map(|(order, function)| format!("if {held} == {order} {{ {function}({taken}) }} else "));
    let calls: String = calls.collect();
    let made = format!(
        "let {held}: usize = {text}; let mut {name} = |{taken}| {calls}{{ {last}({taken}) }};"
    );
    (lines(&made) == lines(&source[node.byte_range()])).then_some(made)
}
