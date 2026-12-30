//! A function that gives back a mutable reference, such as `fn at(&mut self) -> &mut T`. formal
//! writes a second one beside it, which runs the same code and then puts a new value in the place.
//!
//! These are the backward functions of Aeneas: Son Ho and Jonathan Protzenko, "Aeneas: Rust
//! Verification by Functional Translation", ICFP 2022, <https://arxiv.org/abs/2206.07185>.

use tree_sitter::Node;

/// What the name of the second function ends with.
pub(super) const PUTS: &str = "_puts_";

#[derive(Clone, Copy, PartialEq)]
enum Gives {
    Place,
    Slice,
    Maybe(&'static str),
}

/// The type behind the reference that a function of the type `text` gives, and how it gives it.
fn given(text: &str) -> Option<(&str, Gives)> {
    let text = text.trim();
    let whole = |name: &str| {
        let inner = text.strip_prefix(name)?.trim_start().strip_prefix('<')?;
        inner.strip_suffix('>')
    };
    let (text, held) = if let Some(inner) = whole("Option") {
        (inner, Some("Some"))
    } else if let Some(inner) = whole("Result") {
        (first_of(inner), Some("Ok"))
    } else {
        (text, None)
    };
    let inner = text.trim().strip_prefix('&')?.trim_start();
    let inner = match inner.strip_prefix('\'') {
        Some(rest) => rest.split_once(' ')?.1.trim_start(),
        None => inner,
    };
    let inner = inner.strip_prefix("mut ")?.trim();
    let unknown = ["dyn ", "impl ", "(dyn "]
        .iter()
        .any(|word| inner.starts_with(word));
    if unknown || matches!(inner, "str" | "Self") {
        return None;
    }
    let slice = inner.starts_with('[') && !inner.contains(';');
    match (held, slice) {
        (Some(case), false) => Some((inner, Gives::Maybe(case))),
        (Some(_), true) => None,
        (None, true) => Some((inner, Gives::Slice)),
        (None, false) => Some((inner, Gives::Place)),
    }
}

fn first_of(list: &str) -> &str {
    let mut depth = 0;
    for (at, letter) in list.char_indices() {
        match letter {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' | ',' if depth == 0 => return &list[..at],
            '>' | ')' | ']' => depth -= 1,
            _ => {}
        }
    }
    list
}

struct Writer<'s> {
    source: &'s str,
    gives: Gives,
    new: String,
    found: Vec<(usize, usize, String)>,
}

impl Writer<'_> {
    fn text(&self, node: Node<'_>) -> &str {
        &self.source[node.byte_range()]
    }

    /// What stands in the place of an answer: it puts the new value there.
    fn written(&self, node: Node<'_>) -> String {
        let (text, new) = (self.text(node), &self.new);
        match self.gives {
            Gives::Place if node.kind() == "reference_expression" => {
                let inner = node.child_by_field_name("value");
                format!(
                    "{{ {} = {new}; }}",
                    inner.map_or(text, |inner| self.text(inner))
                )
            }
            Gives::Place => format!("{{ *{text} = {new}; }}"),
            Gives::Slice => format!("{{ let put_ = {text}; put_.copy_from_slice({new}); }}"),
            Gives::Maybe("Some") => {
                format!("{{ if let Some(put_) = {text} {{ *put_ = {new}; }} Some(()) }}")
            }
            Gives::Maybe(_) => format!("{{ let put_ = {text}?; *put_ = {new}; Ok(()) }}"),
        }
    }

    fn case(&self, node: Node<'_>) -> Option<String> {
        let Gives::Maybe(case) = self.gives else {
            return None;
        };
        let text = self.text(node);
        if text == "None" || text.starts_with("Err(") {
            return Some(text.to_string());
        }
        let function = node.child_by_field_name("function")?;
        let arguments = node.child_by_field_name("arguments")?;
        let place = arguments.named_child(0)?;
        (self.text(function) == case && arguments.named_child_count() == 1).then(|| {
            let place = Writer {
                source: self.source,
                gives: Gives::Place,
                new: self.new.clone(),
                found: Vec::new(),
            }
            .written(place);
            let place = place.trim_start_matches('{').trim_end_matches('}').trim();
            format!("{{ {place} {case}(()) }}")
        })
    }

    fn last(&mut self, node: Node<'_>) {
        let part = |name: &str| node.child_by_field_name(name);
        match node.kind() {
            "block" | "unsafe_block" | "expression_statement" | "else_clause" => {
                let mut cursor = node.walk();
                let mut inner = node.named_children(&mut cursor);
                if let Some(last) = inner.by_ref().filter(|held| !held.is_extra()).last() {
                    self.last(last);
                }
            }
            "if_expression" => {
                for held in ["consequence", "alternative"].into_iter().filter_map(part) {
                    self.last(held);
                }
            }
            "match_expression" => {
                let Some(body) = part("body") else {
                    return;
                };
                let mut cursor = body.walk();
                for arm in body.named_children(&mut cursor) {
                    if let Some(value) = arm.child_by_field_name("value") {
                        self.last(value);
                    }
                }
            }
            "return_expression" | "let_declaration" | "macro_invocation" | "loop_expression" => {}
            _ => {
                let text = self.case(node).unwrap_or_else(|| self.written(node));
                self.found.push((node.start_byte(), node.end_byte(), text));
            }
        }
    }

    /// Each `return` of the function itself.
    fn returns(&mut self, node: Node<'_>) {
        if matches!(
            node.kind(),
            "closure_expression" | "function_item" | "async_block"
        ) {
            return;
        }
        if node.kind() == "return_expression"
            && let Some(value) = node.named_child(0)
        {
            let text = self.case(value).unwrap_or_else(|| self.written(value));
            let text = match self.gives {
                Gives::Maybe(_) => format!("return {text}"),
                _ => format!("{{ {text}; return; }}"),
            };
            self.found.push((node.start_byte(), node.end_byte(), text));
            return;
        }
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            self.returns(child);
        }
    }
}

/// Which parameter of the function `node` holds the place that its answer refers to, when the
/// lifetimes leave one.
fn holder(node: Node<'_>, source: &str) -> Option<usize> {
    let part = |name: &str| node.child_by_field_name(name);
    let text = |name: &str| part(name).map_or("", |held| &source[held.byte_range()]);
    let mut cursor = node.walk();
    let parameters = part("parameters")?;
    let written: Vec<&str> = parameters
        .named_children(&mut cursor)
        .filter(|held| matches!(held.kind(), "self_parameter" | "parameter"))
        .map(|held| {
            let ty = held.child_by_field_name("type").unwrap_or(held);
            source[ty.byte_range()].trim()
        })
        .collect();
    let answer = text("return_type");
    let life = answer.split_once("&'").map(|(_, rest)| {
        let end = rest.find(|letter: char| !letter.is_alphanumeric() && letter != '_');
        format!("'{}", &rest[..end.unwrap_or(rest.len())])
    });
    let outlives =
        text("type_parameters").contains(": '") || source_of_bounds(node, source).contains(": '");
    let names = |held: &str, life: &str| {
        held.match_indices(life).any(|(at, _)| {
            let next = held[at + life.len()..].chars().next();
            next.is_none_or(|next| !next.is_alphanumeric() && next != '_')
        })
    };
    let may_hold = |held: &str| match &life {
        Some(life) => names(held, life),
        None => held.contains('&') || held.contains('\''),
    };
    let own = life.is_none() && written.first().is_some_and(|first| first.ends_with("self"));
    let mut found = (0..written.len()).filter(|at| {
        if own {
            *at == 0
        } else {
            may_hold(written[*at])
        }
    });
    let at = found
        .next()
        .filter(|_| found.next().is_none() && !outlives)?;
    let held = written[at].strip_prefix('&')?.trim_start();
    let held = match held.strip_prefix('\'') {
        Some(rest) => rest.split_once(' ')?.1.trim_start(),
        None => held,
    };
    held.starts_with("mut ").then_some(at)
}

fn source_of_bounds<'s>(node: Node<'_>, source: &'s str) -> &'s str {
    let mut cursor = node.walk();
    let bounds = node
        .named_children(&mut cursor)
        .find(|held| held.kind() == "where_clause");
    bounds.map_or("", |held| &source[held.byte_range()])
}

/// The place in the list of parameters that the name of the new value tells.
pub(super) fn held_at(name: &str) -> Option<usize> {
    name.strip_prefix("new_")?.strip_suffix('_')?.parse().ok()
}

/// The function that puts a new value where the answer of the function `node` refers to.
pub(super) fn with_puts(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "function_item" {
        return None;
    }
    let text = |node: Node<'_>| &source[node.byte_range()];
    let part = |name: &str| node.child_by_field_name(name);
    let (ty, gives) = given(text(part("return_type")?))?;
    let (name, body, parameters) = (
        text(part("name")?),
        part("body")?,
        text(part("parameters")?),
    );
    let before = &source[node.start_byte()..part("name")?.start_byte()];
    let odd = ["async ", "extern ", "const "]
        .iter()
        .any(|word| before.contains(word));
    let after = source[node.end_byte()..].trim_start();
    if odd || name.ends_with(PUTS) || after.starts_with(&format!("fn {name}{PUTS}")) {
        return None;
    }
    let new = format!("new_{}_", holder(node, source)?);
    let mut writer = Writer {
        source,
        gives,
        new: new.clone(),
        found: Vec::new(),
    };
    writer.last(body);
    writer.returns(body);
    writer.found.sort_by_key(|(start, _, _)| *start);
    let (mut made, mut at) = (String::new(), body.start_byte());
    for (start, end, new) in &writer.found {
        if *start < at {
            return None;
        }
        made += &source[at..*start];
        made += new;
        at = *end;
    }
    made += &source[at..body.end_byte()];
    let generics = part("type_parameters").map_or("", text);
    let bounds = source_of_bounds(node, source);
    let parameters = parameters
        .strip_suffix(')')?
        .trim_end()
        .trim_end_matches(',');
    let result = match gives {
        Gives::Maybe("Some") => "-> Option<()>".to_string(),
        Gives::Maybe(_) => {
            let whole = text(part("return_type")?);
            let error = whole
                .trim()
                .strip_prefix("Result")?
                .trim_start()
                .strip_prefix('<')?;
            let error = &error[first_of(error).len()..];
            format!("-> Result<(){error}")
        }
        _ => String::new(),
    };
    let ty = if gives == Gives::Slice {
        format!("&{ty}")
    } else {
        ty.to_string()
    };
    let made =
        format!("fn {name}{PUTS}{generics}{parameters}, {new}: {ty}) {result} {bounds} {made}");
    Some(format!(" {}", one_line(&made)?))
}

/// A loop over the list that such a function gives, with a name for that list.
pub(super) fn named_list(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "for_expression" {
        return None;
    }
    let text = |node: Node<'_>| &source[node.byte_range()];
    let walked = node.child_by_field_name("value")?;
    let list = text(walked).strip_suffix(".iter_mut()")?;
    let call = walked
        .child_by_field_name("function")?
        .child_by_field_name("value")?;
    let function = call
        .child_by_field_name("function")
        .filter(|_| call.kind() == "call_expression")?;
    let name = function.child_by_field_name("field").unwrap_or(function);
    if !source.contains(&format!("fn {}{PUTS}", text(name))) {
        return None;
    }
    let before = &source[node.start_byte()..walked.start_byte()];
    let after = &source[walked.end_byte()..node.end_byte()];
    let labelled = node
        .named_child(0)
        .is_some_and(|first| first.kind() == "label");
    (!labelled).then(|| format!("{{ let list_ = {list}; {before}list_.iter_mut(){after} }}"))
}

/// The text on one line and without comments, so that each line of the code stays where it is.
fn one_line(text: &str) -> Option<String> {
    let mut made = String::new();
    let mut rest = text;
    let mut quoted = false;
    while let Some(letter) = rest.chars().next() {
        let before = made.ends_with('\\') && !made.ends_with("\\\\") || made.ends_with('\'');
        if !quoted && (rest.starts_with("/*") || rest.starts_with("r#\""))
            || quoted && letter == '\n'
        {
            return None;
        }
        if !quoted && rest.starts_with("//") {
            rest = &rest[rest.find('\n').unwrap_or(rest.len())..];
            continue;
        }
        if letter == '"' && !before {
            quoted = !quoted;
        }
        made.push(if letter == '\n' { ' ' } else { letter });
        rest = &rest[letter.len_utf8()..];
    }
    Some(made)
}
