//! Which names of a function can hold a reference that changes a value of the code.

use std::collections::HashSet;

use tree_sitter::{
    Node,
    Tree,
};

use super::{
    blanks::is_known,
    passed::is_function,
    referenced::for_reference,
    syntax::{
        Known,
        Syntax,
    },
};

const READS: [&str; 23] = [
    "as_bytes",
    "as_deref",
    "as_ref",
    "as_slice",
    "as_str",
    "chars",
    "clone",
    "cloned",
    "contains",
    "copied",
    "display",
    "ends_with",
    "is_empty",
    "is_err",
    "is_none",
    "is_ok",
    "is_some",
    "iter",
    "len",
    "starts_with",
    "to_owned",
    "to_string",
    "to_vec",
];

fn children(node: Node<'_>) -> Vec<Node<'_>> {
    let mut cursor = node.walk();
    node.named_children(&mut cursor).collect()
}

const KEPT: [&str; 18] = [
    "async_trait",
    "automatically_derived",
    "bench",
    "builder",
    "diesel",
    "export_name",
    "ignore",
    "instrument",
    "link_name",
    "link_section",
    "no_mangle",
    "schema",
    "should_panic",
    "sqlx",
    "strum",
    "target_feature",
    "test",
    "validate",
];

const PATHS: [&str; 8] = [
    "async_trait::async_trait",
    "axum::debug_handler",
    "tokio::main",
    "tokio::test",
    "tracing::instrument",
    "utoipa::path",
    "unsafe",
    "test_log::test",
];

fn keeps_code(text: &str) -> bool {
    let inner = text.trim_start_matches(['#', '[', '!', ' ']);
    let end = inner.find(|letter: char| !(letter.is_alphanumeric() || "_:".contains(letter)));
    let name = &inner[..end.unwrap_or(inner.len())];
    KEPT.contains(&name) || PATHS.contains(&name)
}

/// The names of the functions that are `unsafe` or hold `unsafe` code.
pub(super) fn risky(tree: &Tree, whole: &str) -> HashSet<String> {
    let mut found = HashSet::new();
    let mut left = vec![tree.root_node()];
    while let Some(node) = left.pop() {
        if node.kind() == "unsafe" {
            let mut around = std::iter::successors(node.parent(), Node::parent);
            let function = around.find(|held| held.kind() == "function_item");
            let name = function.and_then(|function| function.child_by_field_name("name"));
            found.extend(name.map(|name| whole[name.byte_range()].to_string()));
        }
        let mut cursor = node.walk();
        left.extend(node.children(&mut cursor));
    }
    found
}

pub(super) fn trusted(tree: &Tree, whole: &str) -> Option<String> {
    let mut found = Vec::new();
    let mut left = vec![tree.root_node()];
    while let Some(node) = left.pop() {
        if node.kind() == "unsafe" {
            found.push((node.byte_range(), " ".repeat(node.byte_range().len())));
        }
        let text = &whole[node.byte_range()];
        if node.kind() == "attribute_item" && text != "#[default]" && keeps_code(text) {
            let blank = |letter: char| if letter == '\n' { '\n' } else { ' ' };
            found.push((node.byte_range(), text.chars().map(blank).collect()));
            continue;
        }
        if node.kind() == "macro_invocation"
            && let Some(text) = left_early(node, whole)
        {
            found.push((node.byte_range(), text));
            continue;
        }
        if node.kind() == "impl_item" {
            found.extend(for_reference(node, whole));
        }
        let mut cursor = node.walk();
        left.extend(node.children(&mut cursor));
    }
    found.sort_by_key(|(range, _)| range.start);
    let mut text = whole.to_string();
    for (range, new) in found.iter().rev() {
        text.replace_range(range.clone(), new);
    }
    (!found.is_empty()).then_some(text)
}

fn left_early(node: Node<'_>, whole: &str) -> Option<String> {
    let path = &whole[node.child_by_field_name("macro")?.byte_range()];
    let name = path.rsplit("::").next().unwrap_or(path);
    if !["bail", "ensure"].contains(&name) || whole.contains(&format!("macro_rules! {name}")) {
        return None;
    }
    let tokens = children(node)
        .into_iter()
        .find(|child| child.kind() == "token_tree")?;
    let inner = tokens.start_byte() + 1..tokens.end_byte() - 1;
    if name == "bail" {
        return Some(format!("return Err(anyhow!({}))", &whole[inner]));
    }
    let mut cursor = tokens.walk();
    let comma = tokens
        .children(&mut cursor)
        .find(|child| child.kind() == ",");
    let end = comma.map_or(inner.end, |comma| comma.start_byte());
    let rest = comma.map_or("", |comma| &whole[comma.end_byte()..inner.end]);
    let test = &whole[inner.start..end];
    Some(format!("if !({test}) {{ return Err(anyhow!({rest})); }}"))
}

/// The words of a type whose values give no way to change another value.
const PLAIN: [&str; 20] = [
    "Option", "Result", "String", "Vec", "bool", "char", "f32", "f64", "i128", "i16", "i32", "i64",
    "i8", "isize", "str", "u128", "u16", "u32", "u64", "u8",
];

/// The calls that stand for the macros of the library that write a text.
const LABELLED: [&str; 8] = [
    "eprint_",
    "eprintln_",
    "format_",
    "format_args_",
    "print_",
    "println_",
    "write_",
    "writeln_",
];

/// Whether no value of the type that `text` writes can change another value.
pub(super) fn is_plain_type(text: &str) -> bool {
    let words = text.split(|letter: char| !letter.is_alphanumeric() && !"_'".contains(letter));
    let mut words = words.filter(|word| !word.is_empty() && !word.starts_with('\''));
    !text.contains('*') && words.all(|word| PLAIN.contains(&word) || word == "usize")
}

/// The names that can write, and the calls and loops whose answers cannot.
pub(super) struct Writers<'t>(HashSet<&'t str>, HashSet<usize>);

/// The call that gives `closure` to a function of the code, when that function can do nothing with
/// an answer of the closure but give it back.
fn given_on<'t>(syntax: &Syntax<'t>, closure: Node<'t>) -> Option<Node<'t>> {
    let arguments = closure.parent().filter(|held| held.kind() == "arguments")?;
    let call = arguments.parent()?;
    let name = call.child_by_field_name("function")?;
    let name = name.child_by_field_name("field").unwrap_or(name);
    let functions = syntax.named("function", syntax.text(name));
    let [function] = functions.as_slice() else {
        return None;
    };
    let plain = |node: Node<'t>| {
        let text = syntax.text(node);
        text.split_once(':')
            .is_none_or(|(_, bounds)| is_function(bounds))
    };
    let parts = children(*function).into_iter();
    let parts = parts.filter(|part| matches!(part.kind(), "type_parameters" | "where_clause"));
    parts.flat_map(children).all(plain).then_some(call)
}

impl<'t> Writers<'t> {
    pub(super) fn of(syntax: &Syntax<'t>, function: Node<'t>, plain: &HashSet<usize>) -> Self {
        Self::without(syntax, function, plain, &[])
    }

    /// The names that can write to a value other than what the parameters `skipped` refer to.
    pub(super) fn without(
        syntax: &Syntax<'t>,
        function: Node<'t>,
        plain: &HashSet<usize>,
        skipped: &[&str],
    ) -> Self {
        let mut known = syntax.writers.borrow_mut();
        let known = known.entry(function.id()).or_default();
        let same = |held: &&Known<'t>| held.1 == *plain && held.2 == skipped;
        if let Some((names, ..)) = known.iter().find(same) {
            return Self(names.clone(), plain.clone());
        }
        let mut held = Self(HashSet::new(), plain.clone());
        loop {
            let known = held.0.len();
            held.gather(syntax, function, skipped);
            if held.0.len() == known {
                break;
            }
        }
        let skipped = skipped.iter().map(|name| (*name).to_string()).collect();
        known.push((held.0.clone(), plain.clone(), skipped));
        held
    }

    fn gather(&mut self, syntax: &Syntax<'t>, node: Node<'t>, skipped: &[&str]) {
        let part = |name: &str| node.child_by_field_name(name);
        let value = part("value");
        match (node.kind(), part("pattern")) {
            ("parameter", Some(pattern)) => {
                let ty = part("type").map_or("", |ty| syntax.text(ty));
                let outer = skipped.contains(&syntax.text(pattern));
                if ty.contains('&') && ty.contains("mut ") && !outer {
                    self.name(syntax, pattern);
                }
            }
            ("self_parameter", _) => {
                let text = syntax.text(node);
                if text.starts_with('&') && text.contains("mut ") {
                    self.0.insert("self");
                }
            }
            ("match_arm", Some(pattern)) => {
                let whole = node.parent().and_then(|arms| arms.parent());
                let whole = whole.and_then(|whole| whole.child_by_field_name("value"));
                if whole.is_some_and(|value| self.carries(syntax, value))
                    || syntax.text(pattern).contains("ref mut ")
                {
                    self.name(syntax, pattern);
                }
            }
            ("closure_expression", _) => {
                let call = node.parent().and_then(|arguments| arguments.parent());
                let function = call.and_then(|call| call.child_by_field_name("function"));
                let receiver = function.and_then(|name| name.child_by_field_name("value"));
                if let Some(parameters) = part("parameters")
                    && receiver.is_some_and(|receiver| self.carries(syntax, receiver))
                {
                    self.name(syntax, parameters);
                }
            }
            ("let_declaration", Some(_))
                if part("type").is_some_and(|ty| is_plain_type(syntax.text(ty))) => {}
            ("for_expression", _) if self.1.contains(&node.id()) => {}
            (_, Some(pattern)) => {
                if value.is_some_and(|value| self.carries(syntax, value))
                    || syntax.text(pattern).contains("ref mut ")
                {
                    self.name(syntax, pattern);
                }
            }
            ("assignment_expression", None) if !is_label(syntax, node) => {
                if let (Some(left), Some(right)) = (part("left"), part("right"))
                    && self.carries(syntax, right)
                {
                    self.name(syntax, left);
                }
            }
            _ => {}
        }
        for child in within(node) {
            self.gather(syntax, child, skipped);
        }
    }

    fn name(&mut self, syntax: &Syntax<'t>, node: Node<'t>) {
        if matches!(
            node.kind(),
            "identifier" | "shorthand_field_identifier" | "self"
        ) {
            self.0.insert(syntax.text(node));
        }
        if node.kind() == "scoped_identifier" {
            return;
        }
        let skipped = ["type", "condition"].map(|name| node.child_by_field_name(name));
        for child in children(node) {
            if !skipped.contains(&Some(child)) {
                self.name(syntax, child);
            }
        }
    }

    /// Every variable that the local `name` can hold a reference to, with the locals between them.
    /// There is no answer when a value reaches one of these locals from no variable of the function.
    fn behind(
        &self,
        syntax: &Syntax<'t>,
        function: Node<'t>,
        name: &'t str,
        (open, lent): (&HashSet<&'t str>, &[&'t str]),
    ) -> Option<Vec<&'t str>> {
        let mut found = vec![name];
        let mut at = 0;
        while let Some(name) = found.get(at).copied() {
            at += 1;
            if lent.contains(&name) || !self.0.contains(name) {
                continue;
            }
            let mut from = HashSet::new();
            bound_from(syntax, function, name, &mut from);
            let mut from: Vec<&str> = from
                .into_iter()
                .filter(|word| open.contains(word) || self.0.contains(word) || lent.contains(word))
                .collect();
            if from.iter().all(|word| *word == name) {
                return None;
            }
            from.sort_unstable();
            for word in from {
                if !found.contains(&word) {
                    found.push(word);
                }
            }
        }
        Some(found)
    }

    pub(super) fn changed(
        &self,
        syntax: &Syntax<'t>,
        node: Node<'t>,
        lent: &[&'t str],
    ) -> Option<Vec<&'t str>> {
        let mut function = node;
        while function.kind() != "function_item" {
            function = function.parent()?;
        }
        let mut open = HashSet::new();
        mutable(syntax, function, &mut open);
        let mut changed = Vec::new();
        let mut rest = vec![node];
        while let Some(held) = rest.pop() {
            rest.extend(children(held));
            let name = syntax.text(held);
            let is_name = matches!(held.kind(), "identifier" | "self");
            let carrier = self.0.contains(name);
            if !is_name
                || !(carrier || open.contains(name))
                || Self::is_bound(held, node)
                || Self::is_inner(syntax, held, node)
            {
                continue;
            }
            if can_change(syntax, held, node, carrier) {
                if carrier && !lent.contains(&name) {
                    changed.extend(self.behind(syntax, function, name, (&open, lent))?);
                }
                changed.push(name);
            }
        }
        Some(changed)
    }

    /// The names that `node` can change if each of them is a reference.
    pub(super) fn passed(syntax: &Syntax<'t>, node: Node<'t>) -> Vec<&'t str> {
        if let Some(names) = syntax.passed.borrow().get(&node.id()) {
            return names.clone();
        }
        let mut names = Vec::new();
        let mut rest = vec![node];
        while let Some(held) = rest.pop() {
            rest.extend(children(held));
            let name = syntax.text(held);
            if matches!(held.kind(), "identifier" | "self")
                && !names.contains(&name)
                && !Self::is_bound(held, node)
                && !Self::is_inner(syntax, held, node)
                && can_change(syntax, held, node, true)
            {
                names.push(name);
            }
        }
        let mut known = syntax.passed.borrow_mut();
        known.insert(node.id(), names.clone());
        names
    }

    pub(super) fn strangers(
        syntax: &Syntax<'t>,
        nodes: &[Node<'t>],
        known: impl Fn(&str) -> bool,
    ) -> bool {
        let Some(mut function) = nodes.first().copied() else {
            return false;
        };
        while function.kind() != "function_item" {
            let Some(outer) = function.parent() else {
                return true;
            };
            function = outer;
        }
        let mut names = Self(HashSet::new(), HashSet::new());
        names.bound(syntax, function);
        let mut inner = Self(HashSet::new(), HashSet::new());
        let mut words = HashSet::new();
        for node in nodes {
            inner.bound(syntax, *node);
            mentioned(syntax, *node, &mut words);
        }
        let mut words = words.into_iter();
        words.any(|word| names.0.contains(word) && !inner.0.contains(word) && !known(word))
    }

    pub(super) fn names(syntax: &Syntax<'t>, pattern: Node<'t>) -> Vec<&'t str> {
        let mut held = Self(HashSet::new(), HashSet::new());
        held.name(syntax, pattern);
        let mut names: Vec<&str> = held.0.into_iter().collect();
        names
            .retain(|name| name.starts_with(|letter: char| letter.is_lowercase() || letter == '_'));
        names.sort_unstable();
        names
    }

    fn bound(&mut self, syntax: &Syntax<'t>, node: Node<'t>) {
        for name in ["pattern", "parameters"] {
            if let Some(pattern) = node.child_by_field_name(name) {
                self.name(syntax, pattern);
            }
        }
        for child in children(node) {
            self.bound(syntax, child);
        }
    }

    /// Whether a pattern in `whole` binds the name `held` there.
    fn is_bound(held: Node<'t>, whole: Node<'t>) -> bool {
        let mut below = held;
        while below != whole
            && let Some(above) = below.parent()
        {
            let part = |name: &str| above.child_by_field_name(name) == Some(below);
            if part("condition") {
                return false;
            }
            if part("pattern") || part("parameters") {
                return true;
            }
            below = above;
        }
        false
    }

    /// Whether a name stands for something that `whole` itself binds around it.
    fn is_inner(syntax: &Syntax<'t>, held: Node<'t>, whole: Node<'t>) -> bool {
        let name = syntax.text(held);
        let binds = |node: Option<Node<'t>>| {
            node.is_some_and(|node| {
                let mut names = Self(HashSet::new(), HashSet::new());
                names.name(syntax, node);
                names.0.contains(name)
            })
        };
        let mut below = held;
        while below != whole {
            let Some(above) = below.parent() else {
                return false;
            };
            let part = |name: &str| above.child_by_field_name(name);
            let inner = match above.kind() {
                "closure_expression" => binds(part("parameters")),
                "match_arm" => binds(part("pattern")),
                "for_expression" => part("body") == Some(below) && binds(part("pattern")),
                "if_expression" | "while_expression" => {
                    let body = part("consequence").or_else(|| part("body"));
                    let condition = part("condition").filter(|_| body == Some(below));
                    condition.is_some_and(|condition| {
                        let mut names = Self(HashSet::new(), HashSet::new());
                        names.bound(syntax, condition);
                        names.0.contains(name)
                    })
                }
                "block" => children(above)
                    .into_iter()
                    .take_while(|child| child.start_byte() < below.start_byte())
                    .any(|child| {
                        child.kind() == "let_declaration"
                            && binds(child.child_by_field_name("pattern"))
                    }),
                _ => false,
            };
            if inner {
                return true;
            }
            below = above;
        }
        false
    }

    pub(super) fn is_read(syntax: &Syntax<'t>, node: Node<'t>, function: Node<'t>) -> bool {
        let cast = node.child_by_field_name("type");
        if node.kind() == "type_cast_expression"
            && cast.is_some_and(|ty| ty.kind() == "primitive_type")
        {
            return true;
        }
        let mut below = node;
        while let Some(above) = below.parent() {
            match above.kind() {
                "let_declaration" | "let_condition" => {
                    let Some(pattern) = above.child_by_field_name("pattern") else {
                        return false;
                    };
                    return Self::only_read(syntax, pattern, function);
                }
                "if_expression" | "while_expression"
                    if above.child_by_field_name("condition") == Some(below) =>
                {
                    return true;
                }
                "parenthesized_expression"
                | "try_expression"
                | "await_expression"
                | "block"
                | "else_clause"
                | "if_expression" => below = above,
                "closure_expression" => match given_on(syntax, above) {
                    Some(call) => below = call,
                    None => return false,
                },
                _ if is_passed_up(syntax, above, below) => below = above,
                "binary_expression"
                | "type_cast_expression"
                | "expression_statement"
                | "function_item"
                | "return_expression" => return true,
                _ => return false,
            }
        }
        false
    }

    pub(super) fn only_read(syntax: &Syntax<'t>, pattern: Node<'t>, function: Node<'t>) -> bool {
        let mut held = Self(HashSet::new(), HashSet::new());
        held.name(syntax, pattern);
        !held.writes_in(syntax, function)
    }

    fn writes_in(&self, syntax: &Syntax<'t>, node: Node<'t>) -> bool {
        let is_name = matches!(node.kind(), "identifier" | "self");
        let is_bound = node.parent().is_some_and(|above| {
            above.child_by_field_name("pattern") == Some(node)
                || matches!(
                    above.kind(),
                    "tuple_struct_pattern" | "tuple_pattern" | "reference_pattern" | "mut_pattern"
                )
        });
        is_name
            && !is_bound
            && self.0.contains(syntax.text(node))
            && !is_answered(syntax, node)
            && can_change(syntax, node, node, true)
            || children(node)
                .into_iter()
                .any(|child| self.writes_in(syntax, child))
    }

    /// Whether `node` holds one of these names, or a value that comes from one. What a closure gets as
    /// a parameter comes from its caller, so the names of its parameters do not count.
    pub(super) fn can_reach(mut self, syntax: &Syntax<'t>, node: Node<'t>) -> bool {
        if node.kind() == "closure_expression"
            && let Some(parameters) = node.child_by_field_name("parameters")
        {
            for name in Self::names(syntax, parameters) {
                self.0.remove(name);
            }
            let body = node.child_by_field_name("body");
            return body.is_none_or(|body| self.carries(syntax, body));
        }
        self.carries(syntax, node)
    }

    pub(super) fn carries(&self, syntax: &Syntax<'t>, node: Node<'t>) -> bool {
        match node.kind() {
            "identifier" | "self" | "shorthand_field_identifier" => {
                self.0.contains(syntax.text(node))
            }
            "reference_expression" => is_marked(node),
            "unary_expression" | "binary_expression" | "index_expression" => false,
            "field_expression" => node.child_by_field_name("value").is_some_and(|value| {
                value.kind() != "self"
                    && value.kind() != "identifier"
                    && self.carries(syntax, value)
            }),
            "call_expression" if self.1.contains(&node.id()) => false,
            "call_expression" => {
                let function = node.child_by_field_name("function");
                let name = function.and_then(|name| name.child_by_field_name("field"));
                let name = name.map(|name| syntax.text(name));
                if name.is_some_and(|name| only_reads(syntax, name)) {
                    return false;
                }
                let receiver = function.and_then(|name| name.child_by_field_name("value"));
                let arguments = node.child_by_field_name("arguments");
                name.is_some_and(|name| name.ends_with("_mut"))
                    || receiver.is_some_and(|value| self.carries(syntax, value))
                    || arguments.is_some_and(|held| self.carries(syntax, held))
            }
            _ => given_on_by(syntax, node)
                .into_iter()
                .any(|child| self.carries(syntax, child)),
        }
    }
}

/// The parts of `node` that can hold its value, or a part of it.
fn given_on_by<'t>(syntax: &Syntax<'t>, node: Node<'t>) -> Vec<Node<'t>> {
    let part = |name: &str| node.child_by_field_name(name);
    match node.kind() {
        "return_expression" | "continue_expression" | "for_expression" | "while_expression" => {
            Vec::new()
        }
        "expression_statement" if syntax.text(node).ends_with(';') => Vec::new(),
        "block" if !syntax.text(node).contains("break") => {
            children(node).last().copied().into_iter().collect()
        }
        "if_expression" => {
            let sides = [part("consequence"), part("alternative")];
            sides.into_iter().flatten().collect()
        }
        "match_expression" => part("body").into_iter().collect(),
        "match_arm" => part("value").into_iter().collect(),
        _ => children(node),
    }
}

/// The names in `node` that can mean a local. A method, a field and a part of a path cannot.
pub(super) fn mentioned<'t>(syntax: &Syntax<'t>, node: Node<'t>, found: &mut HashSet<&'t str>) {
    match node.kind() {
        "identifier" | "self" | "shorthand_field_identifier" => {
            let before = node.prev_sibling().map(|before| before.kind());
            if before != Some(".") {
                found.insert(syntax.text(node));
            }
        }
        "scoped_identifier" => {}
        "string_literal" | "raw_string_literal" => {
            let inside = syntax.text(node).split('{').skip(1);
            let inside = inside.map(|part| part.split('}').next().unwrap_or(part));
            let letter = |letter: char| !letter.is_alphanumeric() && letter != '_';
            found.extend(inside.flat_map(|part| part.split(letter)));
        }
        _ => {
            for child in children(node) {
                mentioned(syntax, child, found);
            }
        }
    }
}

/// Whether a `mut` stands in `node` itself, such as in `&mut v` or in `&raw mut v`.
fn is_marked(node: Node<'_>) -> bool {
    let mut cursor = node.walk();
    node.children(&mut cursor)
        .any(|child| child.kind() == "mutable_specifier")
}

/// The parts of `node`, without the functions that it declares. Those have names of their own.
fn within(node: Node<'_>) -> Vec<Node<'_>> {
    let mut parts = children(node);
    parts.retain(|child| child.kind() != "function_item");
    parts
}

pub(super) fn mutable<'t>(syntax: &Syntax<'t>, node: Node<'t>, found: &mut HashSet<&'t str>) {
    if is_marked(node) && node.kind() != "reference_expression" && node.kind() != "reference_type" {
        let mut names = Writers(HashSet::new(), HashSet::new());
        names.name(syntax, node.child_by_field_name("pattern").unwrap_or(node));
        found.extend(names.0);
    }
    for child in within(node) {
        mutable(syntax, child, found);
    }
}

/// Whether the value of `node` becomes the value of `above`, or a part of it.
fn is_passed_up<'t>(syntax: &Syntax<'t>, above: Node<'t>, node: Node<'t>) -> bool {
    let part = |name: &str| above.child_by_field_name(name) == Some(node);
    match above.kind() {
        "match_arm" | "field_initializer" => part("value"),
        "match_expression" | "struct_expression" => part("body"),
        "match_block"
        | "field_initializer_list"
        | "shorthand_field_initializer"
        | "tuple_expression" => true,
        "arguments" => {
            let call = above
                .parent()
                .and_then(|call| call.child_by_field_name("function"));
            call.is_some_and(|name| ["Err", "Ok", "Some"].contains(&syntax.text(name)))
        }
        "call_expression" => part("arguments"),
        _ => false,
    }
}

/// Whether the function answers with `node`, perhaps inside another value, and does nothing more
/// with it.
fn is_answered<'t>(syntax: &Syntax<'t>, node: Node<'t>) -> bool {
    let mut below = node;
    while let Some(above) = below.parent() {
        let ends = children(above).last() == Some(&below);
        let goes_on = match above.kind() {
            "return_expression" | "function_item" => return true,
            "expression_statement" => !syntax.text(above).ends_with(';'),
            "block" => ends,
            "if_expression" => above.child_by_field_name("condition") != Some(below),
            "else_clause" | "parenthesized_expression" => true,
            _ => is_passed_up(syntax, above, below),
        };
        if !goes_on {
            return false;
        }
        below = above;
    }
    false
}

/// Whether a call of `name` leaves its receiver as it is. A function of the code with that name can
/// do anything.
fn only_reads(syntax: &Syntax<'_>, name: &str) -> bool {
    READS.contains(&name) && syntax.named("function", name).is_empty()
}

/// Whether `node` gives a name to one value of a text, as in `format!("{n}", n = 3)`.
pub(super) fn is_label<'t>(syntax: &Syntax<'t>, node: Node<'t>) -> bool {
    let call = node
        .parent()
        .filter(|above| above.kind() == "arguments")
        .and_then(|above| above.parent());
    let name = call.and_then(|call| call.child_by_field_name("function"));
    node.kind() == "assignment_expression"
        && name.is_some_and(|name| LABELLED.contains(&syntax.text(name)))
}

/// The words in each value that `name` gets a part of, anywhere in `node`.
fn bound_from<'t>(syntax: &Syntax<'t>, node: Node<'t>, name: &str, found: &mut HashSet<&'t str>) {
    let part = |field: &str| node.child_by_field_name(field);
    let source = match node.kind() {
        "match_arm" => {
            let whole = node.parent().and_then(|arms| arms.parent());
            whole.and_then(|whole| whole.child_by_field_name("value"))
        }
        "closure_expression" => {
            let call = node.parent().and_then(|arguments| arguments.parent());
            call.and_then(|call| call.child_by_field_name("function"))
        }
        "assignment_expression" => part("right"),
        _ => part("value"),
    };
    let target = part("pattern").or(part("parameters")).or(part("left"));
    if let (Some(target), Some(source)) = (target, source)
        && Writers::names(syntax, target).contains(&name)
    {
        mentioned(syntax, source, found);
    }
    for child in children(node) {
        bound_from(syntax, child, name, found);
    }
}

/// Whether a part of a pattern is what an assignment in `whole` writes to.
fn is_target(node: Node<'_>, whole: Node<'_>) -> bool {
    let mut below = node;
    while below != whole
        && let Some(above) = below.parent()
    {
        match above.kind() {
            "assignment_expression" => return above.child_by_field_name("left") == Some(below),
            "block" | "closure_expression" | "arguments" => return false,
            _ => below = above,
        }
    }
    false
}

fn can_change<'t>(syntax: &Syntax<'t>, name: Node<'t>, whole: Node<'t>, carrier: bool) -> bool {
    let mut below = name;
    while let Some(above) = below.parent() {
        let part = |name: &str| above.child_by_field_name(name);
        match above.kind() {
            "field_expression" => {
                let call = above.parent().filter(|call| {
                    call.kind() == "call_expression"
                        && call.child_by_field_name("function") == Some(above)
                });
                if call.is_some() {
                    let method = part("field").map_or("", |name| syntax.text(name));
                    return !only_reads(syntax, method);
                }
            }
            "index_expression" => {
                if above.named_child(0) != Some(below) {
                    return false;
                }
            }
            "unary_expression" => {
                if !syntax.text(above).starts_with('*') {
                    return false;
                }
            }
            "parenthesized_expression" | "try_expression" => {}
            "reference_expression" => {
                return is_marked(above);
            }
            "assignment_expression" if is_label(syntax, above) => return false,
            "assignment_expression" | "compound_assignment_expr" => {
                return part("left") == Some(below) || carrier && below == name;
            }
            "binary_expression" | "type_cast_expression" | "range_expression" => return false,
            "token_tree" => return token_changes(syntax, name, carrier),
            "match_expression" | "let_condition" | "let_declaration" | "for_expression" => {
                return carrier && below == name || syntax.text(above).contains("ref mut ");
            }
            _ => return carrier && below == name || is_target(above, whole),
        }
        if below == whole {
            return carrier && below == name;
        }
        below = above;
    }
    true
}

pub(super) fn without_literals<'t>(syntax: &Syntax<'t>, node: Node<'t>) -> String {
    if matches!(
        node.kind(),
        "string_literal" | "raw_string_literal" | "char_literal"
    ) {
        return "\"\"".to_string();
    }
    let text = syntax.text(node);
    let mut found = String::new();
    let mut at = node.start_byte();
    for child in children(node) {
        found += &text[at - node.start_byte()..child.start_byte() - node.start_byte()];
        found += &without_literals(syntax, child);
        at = child.end_byte();
    }
    found + &text[at - node.start_byte()..]
}

fn token_changes<'t>(syntax: &Syntax<'t>, name: Node<'t>, carrier: bool) -> bool {
    let mut around = std::iter::successors(name.parent(), Node::parent);
    let Some(call) = around.find(|node| node.kind() == "macro_invocation") else {
        return true;
    };
    let word = call
        .child_by_field_name("macro")
        .map_or("", |word| syntax.text(word));
    if !is_known(word.rsplit("::").next().unwrap_or(word)) {
        return true;
    }
    let whole = syntax.text(call);
    let start = name.start_byte() - call.start_byte();
    let nested = name.parent().and_then(|tokens| tokens.parent()) != Some(call);
    let before = whole[..start].trim_end();
    let marked = before.ends_with("mut") && !before.ends_with("_mut");
    let after = &whole[start + name.end_byte() - name.start_byte()..];
    marked || followed_by_change(syntax, after).unwrap_or(carrier && nested)
}

fn followed_by_change(syntax: &Syntax<'_>, after: &str) -> Option<bool> {
    let mut rest = after.trim_start();
    let mut whole = true;
    loop {
        if let Some(inner) = rest
            .strip_prefix('.')
            .filter(|inner| !inner.starts_with('.'))
        {
            let inner = inner.trim_start();
            let plain = |letter: char| !letter.is_alphanumeric() && letter != '_';
            let end = inner.find(plain).unwrap_or(inner.len());
            rest = inner[end..].trim_start();
            if rest.starts_with('(') || rest.starts_with("::") {
                return Some(!only_reads(syntax, &inner[..end]));
            }
        } else if rest.starts_with('[') {
            let mut depth = 0;
            let end = rest.find(|letter| {
                depth += i32::from(letter == '[') - i32::from(letter == ']');
                depth == 0
            });
            rest = rest[end? + 1..].trim_start();
        } else {
            break;
        }
        whole = false;
    }
    let shifted = rest.strip_prefix("<<").or(rest.strip_prefix(">>"));
    let operated = rest.strip_prefix(['+', '-', '*', '/', '%', '&', '|', '^']);
    let set = shifted.or(operated).unwrap_or(rest).strip_prefix('=');
    let set = set.is_some_and(|then| !then.starts_with(['=', '>']));
    (set || !whole).then_some(set)
}

pub(super) fn never_stops<'t>(syntax: &Syntax<'t>, node: Node<'t>) -> bool {
    let quiet = match node.kind() {
        "closure_expression"
        | "closure_parameters"
        | "identifier"
        | "self"
        | "field_identifier"
        | "field_expression"
        | "reference_expression"
        | "parenthesized_expression"
        | "tuple_expression"
        | "tuple_pattern"
        | "reference_pattern"
        | "integer_literal"
        | "boolean_literal"
        | "string_literal"
        | "string_content"
        | "char_literal"
        | "arguments" => true,
        "unary_expression" => !syntax.text(node).starts_with('-'),
        "binary_expression" => node.child_by_field_name("operator").is_some_and(|mark| {
            ["==", "!=", "<", "<=", ">", ">=", "&&", "||"].contains(&mark.kind())
        }),
        "call_expression" => node
            .child_by_field_name("function")
            .and_then(|name| name.child_by_field_name("field"))
            .is_some_and(|name| only_reads(syntax, syntax.text(name))),
        _ => false,
    };
    quiet
        && children(node)
            .into_iter()
            .all(|child| never_stops(syntax, child))
}
