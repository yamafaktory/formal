//! What formal rewrites before it reads the code: it blanks what changes no answer, and turns a known
//! macro into a call of the same length.

use std::collections::HashSet;

use tree_sitter::{
    Node,
    Tree,
};

use super::{
    apart::{
        told_apart,
        with_paths,
    },
    branches::{
        is_decided,
        taken_branches,
    },
    build::{
        Build,
        Kept,
        subject,
    },
    chosen::chosen_function,
    edits::{
        Call,
        Near,
        Rewritten,
        applied,
    },
    language::Language,
    macros::Expander,
    modules::imports,
    moving::standing,
    named::Named,
    parted::{
        each_lent,
        ended_range,
        held_first,
        named_fields,
        named_patterns,
        over_mapped,
        over_places,
        split_in_two,
    },
    pinned::unpinned,
    plainer::{
        called_in_place,
        called_on_first,
        with_a_name,
        without_declarations,
    },
    putting::{
        named_list,
        with_puts,
    },
    quoted::quoted,
    shares::shared,
    temporary::named_guard,
    waiting::{
        awaited_block,
        joined,
    },
};

pub(super) const INNER: &str = "inner_attribute_item";

type Macros<'l> = Vec<(&'l str, &'l str)>;

fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|letter: char| !(letter.is_alphanumeric() || letter == '_'))
}

pub(super) fn usable<'l>(tree: &Tree, language: &'l Language, source: &str) -> Macros<'l> {
    if language.macros.is_empty() {
        return Vec::new();
    }
    let held: HashSet<&str> = words(source).collect();
    let mut own = HashSet::new();
    let mut renamed = Vec::new();
    redefined(
        tree.root_node(),
        source,
        (&language.standard, &crates(&language.standard, source)),
        &mut own,
        &mut renamed,
    );
    if own.contains(EACH) {
        return Vec::new();
    }
    let mut known = 0;
    while known != own.len() {
        known = own.len();
        let hides = |from: &str| own.contains(ANY) || own.contains(from);
        let more: Vec<&str> = renamed
            .iter()
            .filter(|(from, _)| hides(from))
            .map(|(_, name)| *name)
            .collect();
        own.extend(more);
    }
    let macros = language.macros.iter();
    macros
        .map(|(name, call)| (name.as_str(), call.as_str()))
        .filter(|(name, call)| {
            (*call == CHOICE || !held.contains(call)) && !own.contains(name.trim_end_matches('!'))
        })
        .collect()
}

/// Writes the default value that a choice derives as the function that the derive stands for.
fn first_cases(node: Node<'_>, near: Option<&Near>, source: &str, found: &mut Vec<Call>) {
    if node.kind() == "enum_item" {
        found.extend(first_case(node, source));
        return;
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if is_near(near, child) && !matches!(child.kind(), "function_item" | "impl_item") {
            first_cases(child, near, source, found);
        }
    }
}

fn first_case(node: Node<'_>, source: &str) -> Option<Call> {
    let part = |name: &str| node.child_by_field_name(name);
    let text = |node: Node<'_>| &source[node.byte_range()];
    if part("type_parameters").is_some() {
        return None;
    }
    let cases = part("body")?;
    let mut cursor = cases.walk();
    let cases: Vec<Node<'_>> = cases.named_children(&mut cursor).collect();
    let mut marked = (0..cases.len()).filter(|at| text(cases[*at]) == "#[default]");
    let (Some(at), None) = (marked.next(), marked.next()) else {
        return None;
    };
    let case = cases[at..]
        .iter()
        .find(|held| held.kind() == "enum_variant")?;
    if case.child_by_field_name("body").is_some() {
        return None;
    }
    let (own, case) = (text(part("name")?), text(case.child_by_field_name("name")?));
    let text = format!(" impl Default for {own} {{ fn default() -> Self {{ {own}::{case} }} }}");
    Some(Call::of(node.end_byte(), node.end_byte(), text))
}

pub(super) fn is_near(near: Option<&Near>, node: Node<'_>) -> bool {
    near.is_none_or(|near| near.holds(node))
}

type Ranges = Vec<(usize, usize)>;

/// What goes away in the code of `near`, and what another text replaces there.
fn passed<'b>(
    (tree, near): (&Tree, Option<&Near>),
    language: &Language,
    source: &str,
    macros: &[(&str, &str)],
    build: &(dyn Fn(usize) -> Build<'b> + Sync),
    expander: &Expander<'_>,
) -> (Ranges, Vec<Call>) {
    let mut found = Vec::new();
    gather(tree.root_node(), near, language, source, &mut found);
    let mut calls = Vec::new();
    if language.modules.is_some() {
        conditions(tree.root_node(), near, source, build, &mut found);
        if source.contains("cfg_if") {
            taken_branches(tree.root_node(), near, source, build, &mut calls);
        }
    }
    first_cases(tree.root_node(), near, source, &mut calls);
    if !macros.is_empty() || language.modules.is_some() {
        expanded(
            (tree.root_node(), None),
            near,
            source,
            macros,
            expander,
            &mut calls,
        );
    }
    (found, calls)
}

pub(super) fn erased<'b>(
    (tree, near): (&Tree, Option<&Near>),
    language: &Language,
    source: &str,
    macros: &[(&str, &str)],
    build: &(dyn Fn(usize) -> Build<'b> + Sync),
    expander: &Expander<'_>,
) -> Option<Rewritten> {
    let pass =
        |near: Option<&Near>| passed((tree, near), language, source, macros, build, expander);
    let (found, mut calls) = if near.is_some() {
        pass(near)
    } else {
        let mut whole = (Vec::new(), Vec::new());
        for (found, calls) in shared(tree.root_node(), |share| {
            let all = share == tree.root_node().byte_range();
            pass((!all).then(|| Near::only(&share)).as_ref())
        }) {
            whole.0.extend(found);
            whole.1.extend(calls);
        }
        whole
    };
    calls.sort_by_key(|call: &Call| (call.start, call.end));
    let mut widest: Vec<(usize, usize)> = Vec::new();
    let mut ordered = found.clone();
    ordered.sort_unstable();
    for (start, end) in ordered {
        if widest.last().is_none_or(|(_, last)| *last < end) {
            widest.push((start, end));
        }
    }
    calls.retain(|call| {
        let after = widest.partition_point(|(start, _)| *start <= call.start);
        let around = after.checked_sub(1).map(|at| widest[at]);
        around.is_none_or(|(_, end)| end < call.end)
    });
    if found.is_empty() && calls.is_empty() {
        return None;
    }
    Some(applied(source, found, calls))
}

const CHOICE: &str = "match";

fn chosen(text: &str) -> Option<String> {
    let inner = text.strip_prefix('(')?.strip_suffix(')')?;
    let mut depth = 0;
    let mut letters = inner.char_indices().peekable();
    while let Some((at, letter)) = letters.next() {
        match letter {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '"' | '\'' | '|' => return None,
            '/' if matches!(letters.peek(), Some((_, '/' | '*'))) => return None,
            ',' if depth == 0 => {
                let (value, pattern) = (&inner[..at], inner[at + 1..].trim_end());
                let lines = inner.len() - inner.trim_end().len();
                let after = "\n".repeat(inner[inner.len() - lines..].matches('\n').count());
                let pattern = pattern.strip_suffix(',').unwrap_or(pattern);
                return Some(format!(
                    "(match {value} {{{pattern} => true, _ => false{after}}})"
                ));
            }
            _ => {}
        }
    }
    None
}

/// Stands for all the names that a crate outside the files can bring through `use other::*`.
const ANY: &str = "*";

/// The crates whose sources define no macro with a name of the standard library.
const APART: [&str; 18] = [
    "approx",
    "arrayref",
    "bitflags",
    "cfg_if",
    "downcast_rs",
    "float_cmp",
    "lazy_static",
    "libc",
    "log",
    "memoffset",
    "num_derive",
    "quick_error",
    "scoped_tls",
    "serde",
    "serde_derive",
    "smallvec",
    "static_assertions",
    "winapi",
];

/// Stands for all the macros of a crate that `macro_use` brings, which hide those of the language.
const EACH: &str = "#";

/// The names of the macros that the files define or import. `renamed` gets each name that the crate
/// imports from itself, with the name it has there.
fn redefined<'s>(
    node: Node<'_>,
    source: &'s str,
    (standard, open): (&[String], &[Crate<'_>]),
    found: &mut HashSet<&'s str>,
    renamed: &mut Vec<(&'s str, &'s str)>,
) {
    let mut cursor = node.walk();
    match node.kind() {
        "macro_definition" => {
            let name = node.child_by_field_name("name");
            found.extend(
                name.into_iter()
                    .flat_map(|name| words(&source[name.byte_range()])),
            );
        }
        "extern_crate_declaration" => {
            let name = node.child_by_field_name("name");
            let name = name.map_or("", |name| &source[name.byte_range()]);
            if !standard.iter().any(|held| held == name) && !APART.contains(&name) {
                let above = std::iter::successors(node.prev_sibling(), Node::prev_sibling);
                let above = above.take_while(|above| above.kind() == "attribute_item");
                for attribute in above.map(|above| &source[above.byte_range()]) {
                    let names = attribute.split_once("macro_use").map(|(_, names)| names);
                    match names.and_then(|names| names.split_once('(')) {
                        Some((_, names)) => found.extend(words(names)),
                        None => found.extend(names.map(|_| EACH)),
                    }
                }
            }
        }
        "use_declaration" => {
            let path = node.child_by_field_name("argument");
            let path = path.map_or("", |path| &source[path.byte_range()]);
            let own = ["crate", "self", "super"];
            let home = path.split("::").next().unwrap_or_default().trim();
            let library = is_standard(path, open);
            let word = |wanted: &str| {
                let all = wanted == ANY;
                let found = words(path).find(|word| *word == wanted);
                if all { Some(ANY) } else { found }
            };
            for import in imports(path) {
                let from = import.path.last().and_then(|last| word(last));
                let (Some(from), Some(name)) = (from, word(&import.name)) else {
                    continue;
                };
                if own.contains(&home) {
                    renamed.push((from, name));
                } else if !library || from != name {
                    found.insert(name);
                }
            }
        }
        _ => {
            for child in node.named_children(&mut cursor) {
                redefined(child, source, (standard, open), found, renamed);
            }
        }
    }
}

/// A crate of the standard library that no module of the files hides. `named` says that the files
/// name it with `extern crate`.
struct Crate<'l> {
    name: &'l str,
    named: bool,
}

fn crates<'l>(standard: &'l [String], source: &str) -> Vec<Crate<'l>> {
    let open = standard
        .iter()
        .filter(|name| !source.contains(&format!("mod {name}")));
    open.map(|name| Crate {
        name,
        named: source.contains(&format!("extern crate {name};")),
    })
    .collect()
}

/// Whether an import takes its names from the standard library, perhaps through the name that
/// `extern crate` gives it at the top of the crate.
fn is_standard(path: &str, open: &[Crate<'_>]) -> bool {
    let mut roots = path.split("::").map(str::trim);
    let first = roots.next().unwrap_or_default();
    let through = first == "crate";
    let root = if through { roots.next() } else { Some(first) };
    root.is_some_and(|root| {
        let known = open.iter().find(|held| held.name == root);
        known.is_some_and(|held| !through || held.named)
    })
}

/// Whether `path` calls a function of a trait that the file declares, so that the trait decides
/// which function runs.
fn through_own_trait(path: Node<'_>, inner: Node<'_>, source: &str) -> bool {
    let Some(alias) = inner.child_by_field_name("alias") else {
        return false;
    };
    let calls = path.parent().is_some_and(|above| {
        let called = above.child_by_field_name("function") == Some(path);
        called && matches!(above.kind(), "call_expression" | "generic_function")
    });
    let alias = &source[alias.byte_range()];
    let alias = alias.split('<').next().unwrap_or(alias).trim();
    let name = alias.rsplit("::").next().unwrap_or(alias);
    let after = |at: usize| source[at..].chars().next();
    let whole = |at: usize| !after(at).is_some_and(|next| next.is_alphanumeric() || next == '_');
    let declared = format!("trait {name}");
    let mut places = source.match_indices(&declared);
    calls && places.any(|(at, _)| whole(at + declared.len()))
}

fn unbracketed(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "bracketed_type" {
        return None;
    }
    let path = node.parent()?;
    let inner = node.named_child(0)?;
    if !path.kind().starts_with("scoped_") {
        return None;
    }
    let ty = match inner.kind() {
        "qualified_type" if through_own_trait(path, inner, source) => return None,
        "qualified_type" => inner.child_by_field_name("type")?,
        _ => inner,
    };
    let text = &source[ty.byte_range()];
    let lines = source[node.byte_range()].matches('\n').count();
    let after = "\n".repeat(lines - text.matches('\n').count());
    match ty.kind() {
        "type_identifier" | "primitive_type" | "scoped_type_identifier" => {
            Some(format!("{text}{after}"))
        }
        "generic_type" => {
            let given = ty.child_by_field_name("type_arguments")?;
            let name = &source[ty.start_byte()..given.start_byte()];
            let given = &source[given.byte_range()];
            Some(format!("{name}::{given}{after}"))
        }
        _ => None,
    }
}

const PASSED: [&str; 7] = [
    "AsRef::as_ref",
    "Clone::clone",
    "Default::default",
    "Into::into",
    "IntoIterator::into_iter",
    "ToOwned::to_owned",
    "ToString::to_string",
];

/// The methods whose one function takes one value.
const TAKERS: [&str; 11] = [
    "and_then",
    "any",
    "all",
    "filter_map",
    "find_map",
    "flat_map",
    "for_each",
    "is_some_and",
    "map",
    "map_err",
    "map_while",
];

/// The methods whose one function takes nothing.
const MAKERS: [&str; 5] = [
    "get_or_insert_with",
    "get_or_init",
    "ok_or_else",
    "or_insert_with",
    "then",
];

/// Whether the node below `above` is the one argument of one of `methods`.
fn is_taken(above: Option<Node<'_>>, source: &str, methods: &[&str]) -> bool {
    let given = above.filter(|given| given.kind() == "arguments" && given.named_child_count() == 1);
    let method = given.and_then(|given| given.parent()?.child_by_field_name("function"));
    let method = method.and_then(|function| function.child_by_field_name("field"));
    method.is_some_and(|method| methods.contains(&&source[method.byte_range()]))
}

/// Whether `node` is the path of a function that the file does not declare, given to a method that
/// calls it.
fn is_passed_outside(
    node: Node<'_>,
    above: Option<Node<'_>>,
    source: &str,
    named: &Named<'_>,
) -> bool {
    let path = matches!(node.kind(), "identifier" | "scoped_identifier");
    if !path || !is_taken(above, source, &TAKERS) && !is_taken(above, source, &MAKERS) {
        return false;
    }
    let path = &source[node.byte_range()];
    if node.kind() == "identifier" {
        return named.imports(path) && !named.declares(&["fn", "struct"], path);
    }
    let mut words = path.rsplit("::");
    let (Some(_), Some(owner)) = (words.next(), words.next()) else {
        return false;
    };
    let owner = owner.trim();
    let known = [
        "Self", "Some", "String", "Vec", "bool", "char", "crate", "f32", "f64", "self", "str",
        "super",
    ];
    let number = |owner: &str| {
        let width = owner.strip_prefix(['i', 'u']);
        width.is_some_and(|width| width == "size" || width.parse::<u8>().is_ok())
    };
    node.kind() == "scoped_identifier"
        && !PASSED.contains(&path)
        && !known.contains(&owner)
        && !number(owner)
        && path
            .chars()
            .all(|letter| letter.is_alphanumeric() || "_:".contains(letter))
        && !named.declares(&["struct", "enum", "union", "trait", "mod", "type"], owner)
}

/// A call of `for_each` on the items of a list that the code can change, written as a loop.
fn for_items(node: Node<'_>, source: &str) -> Option<String> {
    let text = |node: Node<'_>| &source[node.byte_range()];
    if node.kind() != "call_expression" || !text(node).contains(".for_each(") {
        return None;
    }
    let above = node.parent()?;
    let alone = above.kind() == "expression_statement"
        || above.kind() == "block" && node.next_named_sibling().is_none();
    if !alone {
        return None;
    }
    let function = node.child_by_field_name("function")?;
    let list = function.child_by_field_name("value")?;
    let name = function.child_by_field_name("field")?;
    let given = node.child_by_field_name("arguments")?;
    let closure = given
        .named_child(0)
        .filter(|_| given.named_child_count() == 1)?;
    let changing = [".iter_mut()", ".chunks_mut(", ".chunks_exact_mut("];
    let changes = changing.iter().any(|call| text(list).contains(call));
    let changes = changes && text(name) == "for_each";
    if !changes || closure.kind() != "closure_expression" || text(closure).starts_with("move") {
        return None;
    }
    let parameters = closure.child_by_field_name("parameters")?;
    let pattern = parameters.named_child(0)?;
    let body = closure.child_by_field_name("body")?;
    let leaves = text(body).contains("return") || text(body).contains('?');
    let plain = parameters.named_child_count() == 1 && pattern.kind() != "parameter";
    if leaves || !plain || source.contains("fn for_each") {
        return None;
    }
    let body = match body.kind() {
        "block" => text(body).to_string(),
        _ => format!("{{ {}; }}", text(body)),
    };
    let written = format!("for {} in {} {body}", text(pattern), text(list));
    let lines = |text: &str| text.matches('\n').count();
    let more = lines(text(node)).saturating_sub(lines(&written));
    Some(format!("{written}{}", "\n".repeat(more)))
}

/// The names that the pattern `node` makes mutable, with the place of the word that does it. There
/// are none when the pattern also borrows.
fn mixed<'s>(node: Node<'_>, source: &'s str, found: &mut Vec<(usize, usize, &'s str)>) -> bool {
    if matches!(node.kind(), "ref_pattern" | "macro_invocation") {
        return false;
    }
    if node.kind() == "mut_pattern" {
        let (Some(word), Some(name)) = (node.child(0), node.named_child(1)) else {
            return false;
        };
        found.push((
            word.start_byte(),
            name.start_byte(),
            &source[name.byte_range()],
        ));
        return name.kind() == "identifier" && !source[node.byte_range()].contains('\n');
    }
    let mut cursor = node.walk();
    node.named_children(&mut cursor)
        .all(|child| mixed(child, source, found))
}

const CHOICES: usize = 16;

/// A branch with a guard whose pattern holds a choice, written with one whole pattern for each
/// way through it. The code tries the guard again for each way.
fn spread(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "match_arm" {
        return None;
    }
    let whole = node.child_by_field_name("pattern")?;
    whole.child_by_field_name("condition")?;
    let pattern = whole.named_child(0)?;
    if !has_inner_choice(pattern, source, false) {
        return None;
    }
    let ways = ways_through(pattern, source)?;
    let text = ways.join(" | ").replace('\n', " ");
    let lines = source[pattern.byte_range()].matches('\n').count();
    let after = &source[pattern.end_byte()..node.end_byte()];
    Some(format!("{text}{}{after}", "\n".repeat(lines)))
}

fn has_inner_choice(node: Node<'_>, source: &str, inside: bool) -> bool {
    let choice = node.kind() == "or_pattern";
    if choice && inside {
        return gives_name(node, source);
    }
    let mut cursor = node.walk();
    let mut children = node.named_children(&mut cursor);
    children.any(|child| has_inner_choice(child, source, !choice))
}

fn gives_name(node: Node<'_>, source: &str) -> bool {
    let text = &source[node.byte_range()];
    let own = match node.kind() {
        "shorthand_field_identifier" => true,
        "identifier" => text.starts_with(|letter: char| letter.is_lowercase() || letter == '_'),
        _ => false,
    };
    let mut cursor = node.walk();
    let mut children = node.named_children(&mut cursor);
    own || children.any(|child| gives_name(child, source))
}

/// Each way through the choices of the pattern `node`, in the order in which the code tries them.
fn ways_through(node: Node<'_>, source: &str) -> Option<Vec<String>> {
    let mut cursor = node.walk();
    let children = node.named_children(&mut cursor);
    let kept = node.kind().contains("comment") || node.kind().contains("string");
    if kept && source[node.byte_range()].contains(['\n', '/']) {
        return None;
    }
    if node.kind() == "or_pattern" {
        let ways = children.map(|child| ways_through(child, source));
        let ways: Vec<Vec<String>> = ways.collect::<Option<_>>()?;
        return Some(ways.concat()).filter(|ways| ways.len() <= CHOICES);
    }
    let mut ways = vec![String::new()];
    let mut at = node.start_byte();
    for child in children {
        let between = &source[at..child.start_byte()];
        let inner = ways_through(child, source)?;
        if ways.len() * inner.len() > CHOICES {
            return None;
        }
        let longer = |way: &String| {
            let ways = inner.iter().map(|text| format!("{way}{between}{text}"));
            ways.collect::<Vec<_>>()
        };
        ways = ways.iter().flat_map(longer).collect();
        at = child.end_byte();
    }
    let end = &source[at..node.end_byte()];
    for way in &mut ways {
        way.push_str(end);
    }
    Some(ways)
}

/// A branch whose pattern makes a name mutable, written with a copy that the branch changes.
fn unmixed(node: Node<'_>, source: &str) -> Option<String> {
    let part = |name: &str| node.child_by_field_name(name);
    let (pattern, body) = match node.kind() {
        "match_arm" => {
            let whole = part("pattern")?;
            let guard = whole.child_by_field_name("condition");
            let pattern = whole.named_child(0).filter(|held| Some(*held) != guard)?;
            (pattern, part("value")?)
        }
        "if_expression" | "while_expression" => {
            let held = part("condition").filter(|held| held.kind() == "let_condition")?;
            let body = part("consequence").or(part("body"))?;
            (held.child_by_field_name("pattern")?, body)
        }
        "closure_expression" => (part("parameters")?, part("body")?),
        "for_expression" => (part("pattern")?, part("body")?),
        "let_declaration" => {
            part("alternative")?;
            (part("pattern")?, node)
        }
        _ => return None,
    };
    let mut names = Vec::new();
    if !mixed(pattern, source, &mut names) || names.is_empty() {
        return None;
    }
    let mut text = String::new();
    let mut at = node.start_byte();
    let mut seen: Vec<&str> = Vec::new();
    for (start, end, name) in names {
        text += &source[at..start];
        at = end;
        if !seen.contains(&name) {
            seen.push(name);
        }
    }
    let copies = seen.iter().map(|name| format!(" let mut {name} = {name};"));
    let copies: String = copies.collect();
    if body == node {
        return Some(format!("{text}{}{copies}", &source[at..node.end_byte()]));
    }
    let (start, end) = (body.start_byte(), body.end_byte());
    let inner = &source[start..end];
    text += &source[at..start];
    let changed = match inner.strip_prefix('{').filter(|_| body.kind() == "block") {
        Some(rest) => format!("{{{copies}{rest}"),
        None => format!("{{{copies} {inner} }}"),
    };
    Some(text + &changed + &source[end..node.end_byte()])
}

/// A function of a trait of the library that is given by its path, written as a closure.
fn closed(
    node: Node<'_>,
    above: Option<Node<'_>>,
    source: &str,
    named: &Named<'_>,
) -> Option<String> {
    if is_passed_outside(node, above, source, named) {
        let path = &source[node.byte_range()];
        return Some(if is_taken(above, source, &MAKERS) {
            format!("|| {path}()")
        } else {
            format!("|formal_held| {path}(formal_held)")
        });
    }
    let path = &source[node.byte_range()];
    let given = node.kind() == "scoped_identifier"
        && PASSED.contains(&path)
        && above.is_some_and(|above| above.kind() == "arguments");
    let (held, name) = path.split_once("::").filter(|_| given)?;
    if source.contains(&format!("trait {held}")) {
        return None;
    }
    Some(match held {
        "Default" => format!("|| {path}()"),
        _ => format!("|formal_held| formal_held.{name}()"),
    })
}

/// A `let` that only declares the names of a tuple, such as `let (mut a, b);`, with one `let` for each.
fn declaring(node: Node<'_>, source: &str) -> Option<String> {
    let pattern = node.child_by_field_name("pattern")?;
    let bare = node.kind() == "let_declaration"
        && pattern.kind() == "tuple_pattern"
        && node.child_by_field_name("value").is_none()
        && node.child_by_field_name("type").is_none();
    let text = source[pattern.byte_range()].strip_prefix('(')?;
    let names = text.strip_suffix(')')?.split(',').map(str::trim);
    let names: Vec<&str> = names.filter(|name| !name.is_empty()).collect();
    let word = |letter: char| letter.is_alphanumeric() || letter == '_' || letter == ' ';
    let plain = names
        .iter()
        .all(|name| name.chars().all(word) && *name != "_");
    let lets = names.iter().map(|name| format!("let {name};"));
    (bare && plain).then(|| lets.collect::<Vec<_>>().join(" "))
}

/// A closure that only assigns, such as `|a| n = a`, with its body in a block.
fn assigning(node: Node<'_>, above: Option<Node<'_>>, source: &str) -> Option<String> {
    let above = above?;
    let assigns = matches!(
        node.kind(),
        "assignment_expression" | "compound_assignment_expr"
    );
    let whole = above.kind() == "closure_expression"
        && above.child_by_field_name("body") == Some(node)
        && above.child_by_field_name("return_type").is_none();
    (assigns && whole).then(|| format!("{{ {}; }}", &source[node.byte_range()]))
}

fn open_range(call: Node<'_>) -> Option<(usize, usize)> {
    if call.kind() != "call_expression" {
        return None;
    }
    let closure = call.child_by_field_name("function")?;
    let body = closure.child_by_field_name("body")?;
    let misread = closure.kind() == "closure_expression" && body.kind() == "range_expression";
    misread.then(|| (body.start_byte(), call.end_byte()))
}

/// An item read without a check, written as one read with a check. Both give the same item where
/// the code keeps the rules of the language, and the second one stops elsewhere.
fn indexed(whole: Node<'_>, source: &str) -> Option<String> {
    let behind = whole.kind() == "unary_expression" && source[whole.byte_range()].starts_with('*');
    let node = if behind { whole.named_child(0)? } else { whole };
    if node.kind() != "call_expression" {
        return None;
    }
    let function = node.child_by_field_name("function")?;
    let list = function.child_by_field_name("value")?;
    let name = function.child_by_field_name("field")?;
    let lent = match &source[name.byte_range()] {
        "get_unchecked" => "&",
        "get_unchecked_mut" => "&mut ",
        _ => return None,
    };
    let arguments = node.child_by_field_name("arguments")?;
    let at = arguments.named_child(0)?;
    let own = source.contains("fn get_unchecked")
        || source.contains("Deref for") && source.contains("Index");
    if own || arguments.named_child_count() != 1 {
        return None;
    }
    let item = format!(
        "{}[{}]",
        &source[list.byte_range()],
        &source[at.byte_range()]
    );
    let text = if behind {
        item
    } else {
        format!("({lent}{item})")
    };
    let lines = |text: &str| text.matches('\n').count();
    let more = lines(&source[whole.byte_range()]) - lines(&text);
    Some(format!("{text}{}", "\n".repeat(more)))
}

/// A call of a function that a value holds, written with a name for that function.
fn named_first(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "call_expression" {
        return None;
    }
    let function = node.child_by_field_name("function")?;
    let held = function.named_child(0)?;
    if function.kind() != "parenthesized_expression" || function.named_child_count() != 1 {
        return None;
    }
    let arguments = &source[node.child_by_field_name("arguments")?.byte_range()];
    let text = &source[held.byte_range()];
    let more = source[function.byte_range()].matches('\n').count() - text.matches('\n').count();
    let more = "\n".repeat(more);
    match held.kind() {
        "identifier" => Some(format!("{text}{more}{arguments}")),
        "if_expression" | "match_expression" | "closure_expression" | "field_expression" => {
            let early = text.contains("return") || text.contains('?');
            if held.kind() == "closure_expression" && (!early || text.starts_with("async")) {
                return None;
            }
            let at = held.start_position();
            let name = format!("called_{}_{}", at.row, at.column);
            Some(format!(
                "({{ let {name} = {text}; {name}{more}{arguments} }})"
            ))
        }
        _ => None,
    }
}

/// The macros of the standard library that formal reads.
const LIBRARY: [&str; 21] = [
    "assert",
    "assert_eq",
    "assert_ne",
    "debug_assert",
    "debug_assert_eq",
    "debug_assert_ne",
    "eprint",
    "eprintln",
    "format",
    "format_args",
    "matches",
    "panic",
    "print",
    "println",
    "stringify",
    "todo",
    "unimplemented",
    "unreachable",
    "vec",
    "write",
    "writeln",
];

/// A macro of the standard library without its path, which the prelude makes needless.
fn without_library(node: Node<'_>, source: &str) -> Option<String> {
    let path = node.child_by_field_name("macro")?;
    let whole = source[path.byte_range()].trim_start_matches("::");
    let (library, name) = whole.split_once("::")?;
    let own = [format!("mod {library} "), format!("mod {library};")];
    let hidden = source.contains(&format!("macro_rules! {name}"))
        || own.iter().any(|own| source.contains(own));
    let known = ["std", "core", "alloc"].contains(&library) && LIBRARY.contains(&name);
    (known && !hidden).then(|| format!("{name}{}", &source[path.end_byte()..node.end_byte()]))
}

/// The operator that `addr_of_mut!(place)` and `addr_of!(place)` stand for.
fn raw_address(node: Node<'_>, source: &str) -> Option<String> {
    let path = &source[node.child_by_field_name("macro")?.byte_range()];
    let path = path.trim_start_matches("::");
    let (before, name) = path.rsplit_once("::").unwrap_or(("", path));
    let operator = match name {
        "addr_of" => "&raw const",
        "addr_of_mut" => "&raw mut",
        _ => return None,
    };
    let known = ["", "ptr", "std::ptr", "core::ptr"].contains(&before)
        && !source.contains(&format!("macro_rules! {name}"));
    let text = &source[node.byte_range()];
    let place = text.split_once('(')?.1.strip_suffix(')')?.trim();
    known.then(|| format!("({operator} {place})"))
}

/// The text of one name, written as a literal.
fn spelled(node: Node<'_>, source: &str) -> Option<String> {
    let text = &source[node.byte_range()];
    let inner = text.strip_prefix("stringify!")?.trim();
    if node.kind() != "macro_invocation" || source.contains("macro_rules! stringify") {
        return None;
    }
    let name = inner.strip_prefix('(')?.strip_suffix(')')?.trim();
    let letter = |letter: char| letter.is_alphanumeric() || letter == '_';
    let plain = !name.is_empty() && name.chars().all(letter) && !text.contains('\n');
    plain.then(|| format!("\"{name}\""))
}

/// A macro of a block that no code there calls any more, written as nothing.
fn spent(node: Node<'_>, source: &str) -> Option<String> {
    if node.kind() != "macro_definition" {
        return None;
    }
    let block = node.parent().filter(|block| block.kind() == "block")?;
    let name = &source[node.child_by_field_name("name")?.byte_range()];
    let (before, after) = (
        block.start_byte()..node.start_byte(),
        node.end_byte()..block.end_byte(),
    );
    let calls = |text: &str| {
        let mut words = text.split(|letter: char| !letter.is_alphanumeric() && letter != '_');
        words.any(|word| word == name)
    };
    let left = calls(&source[before]) || calls(&source[after]);
    let lines = source[node.byte_range()].matches('\n').count();
    (!left).then(|| "\n".repeat(lines))
}

fn expanded(
    (node, above): (Node<'_>, Option<Node<'_>>),
    near: Option<&Near>,
    source: &str,
    macros: &[(&str, &str)],
    expander: &Expander<'_>,
    found: &mut Vec<Call>,
) {
    if let Some(text) = with_puts(node, source) {
        found.push(Call::of(node.end_byte(), node.end_byte(), text));
    }
    if let Some(text) = spelled(node, source).or_else(|| named_guard(node, source)) {
        found.push(Call::of(node.start_byte(), node.end_byte(), text));
        return;
    }
    if node.kind() == "macro_invocation" {
        let text = &source[node.byte_range()];
        let start = node.start_byte();
        if let Some(text) = expander.expanded(node, source) {
            let end = node.end_byte();
            found.push(Call::of(start, end, text));
            return;
        }
        let known = without_library(node, source).or_else(|| raw_address(node, source));
        if let Some(text) = known {
            found.push(Call::of(start, node.end_byte(), text));
            return;
        }
        if let Some(text) = joined(node, source).or_else(|| quoted(node, source)) {
            let end = node.end_byte();
            found.push(Call::of(start, end, text));
            return;
        }
        for (name, call) in macros {
            let Some(rest) = text.strip_prefix(name) else {
                continue;
            };
            let wanted = if call.trim().is_empty() { '[' } else { '(' };
            if *call == CHOICE {
                found.extend(chosen(rest).map(|text| Call::of(start, node.end_byte(), text)));
            } else if rest.starts_with(wanted) {
                found.push(Call {
                    start,
                    end: start + call.len(),
                    whole: node.end_byte(),
                    text: (*call).to_string(),
                });
            }
        }
        return;
    }
    if let Some(text) = unbracketed(node, source)
        .or_else(|| closed(node, above, source, &expander.named))
        .or_else(|| assigning(node, above, source))
        .or_else(|| declaring(node, source))
        .or_else(|| with_a_name(node, source))
        .or_else(|| split_in_two(node, source))
        .or_else(|| each_lent(node, source))
        .or_else(|| named_patterns(node, source))
        .or_else(|| named_fields(node, source))
        .or_else(|| held_first(node, source))
        .or_else(|| chosen_function(node, source))
        .or_else(|| ended_range(node, above, source))
        .or_else(|| named_list(node, source))
        .or_else(|| over_places(node, source))
        .or_else(|| over_mapped(node, source))
        .or_else(|| called_in_place(node, above, source))
        .or_else(|| called_on_first(node, source))
        .or_else(|| without_declarations(node, source))
        .or_else(|| awaited_block(node, source))
        .or_else(|| unpinned(node, source))
        .or_else(|| indexed(node, source))
        .or_else(|| standing(node, source))
        .or_else(|| told_apart(node, source))
        .or_else(|| with_paths(node, source))
        .or_else(|| named_first(node, source))
        .or_else(|| unmixed(node, source))
        .or_else(|| for_items(node, source))
        .or_else(|| spread(node, source))
        .or_else(|| spent(node, source))
    {
        let (start, end) = (node.start_byte(), node.end_byte());
        found.push(Call::of(start, end, text));
        return;
    }
    if let Some((start, end)) = open_range(node) {
        let text = format!("{{{}}}", &source[start..end]);
        found.push(Call::of(start, end, text));
        return;
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if !is_near(near, child) {
            continue;
        }
        expanded((child, Some(node)), near, source, macros, expander, found);
    }
}

pub(super) fn conditioned<'b>(
    node: Node<'_>,
    source: &str,
    build: &dyn Fn(usize) -> Build<'b>,
) -> bool {
    if matches!(node.kind(), "attribute_item" | INNER) {
        let text = &source[node.byte_range()];
        let build = build(node.start_position().row);
        let kept = build.keeps(text);
        return (text.contains("feature") || text.contains("target") || build.assumes())
            && matches!(kept, Some(Kept::All | Kept::None));
    }
    if node.kind() == "macro_invocation" {
        return is_decided(node, source, &build(node.start_position().row));
    }
    let mut cursor = node.walk();
    node.named_children(&mut cursor)
        .any(|child| conditioned(child, source, build))
}

/// The first of the attributes that stand together with `node`.
fn first_attribute(node: Node<'_>) -> Node<'_> {
    let mut first = node;
    let mut before = node.prev_named_sibling();
    while let Some(held) = before.filter(|held| held.is_extra() || held.kind() == node.kind()) {
        if held.kind() == node.kind() {
            first = held;
        }
        before = held.prev_named_sibling();
    }
    first
}

fn conditions<'b>(
    node: Node<'_>,
    near: Option<&Near>,
    source: &str,
    build: &dyn Fn(usize) -> Build<'b>,
    found: &mut Vec<(usize, usize)>,
) {
    if matches!(node.kind(), "attribute_item" | INNER) {
        let text = &source[node.byte_range()];
        let kept = build(node.start_position().row).keeps(text);
        match kept {
            Some(Kept::All) => found.push((node.start_byte(), node.end_byte())),
            Some(Kept::None) if node.kind() != INNER => {
                if let Some(subject) = subject(node) {
                    let comma = subject.next_sibling().filter(|next| next.kind() == ",");
                    let end = comma.map_or(subject.end_byte(), |comma| comma.end_byte());
                    let first = first_attribute(node);
                    found.push((first.start_byte().min(subject.start_byte()), end));
                }
            }
            _ => {}
        }
        return;
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if !is_near(near, child) {
            continue;
        }
        conditions(child, near, source, build, found);
    }
}

fn chained(function: Node<'_>, source: &str) -> Option<[(usize, usize); 2]> {
    if function.kind() != "function_item" {
        return None;
    }
    let result = function.child_by_field_name("return_type")?;
    let plain = |node: Node<'_>| -> String {
        let words = source[node.byte_range()].trim_start_matches('&');
        let words = words.split_whitespace();
        words.filter(|word| !word.starts_with('\'')).collect()
    };
    if result.kind() != "reference_type" || !plain(result).starts_with("mut") {
        return None;
    }
    let owner = function.parent().and_then(|held| held.parent());
    let owner = owner.filter(|owner| owner.kind() == "impl_item");
    let owner = owner.and_then(|owner| owner.child_by_field_name("type"));
    let own = |name: &str| name == "Self" || owner.is_some_and(|owner| plain(owner) == name);
    let body = function.child_by_field_name("body")?;
    let mut cursor = body.walk();
    let last = body.named_children(&mut cursor).last()?;
    let given =
        result.kind() == "reference_type" && plain(result).strip_prefix("mut").is_some_and(own);
    if !given || last.kind() != "self" || returns(body) {
        return None;
    }
    let arrow = result.prev_sibling().filter(|arrow| arrow.kind() == "->")?;
    Some([
        (arrow.start_byte(), result.end_byte()),
        (last.start_byte(), last.end_byte()),
    ])
}

pub(super) fn returns(node: Node<'_>) -> bool {
    let mut cursor = node.walk();
    matches!(node.kind(), "return_expression" | "try_expression")
        || node.named_children(&mut cursor).any(returns)
}

fn gather(
    node: Node<'_>,
    near: Option<&Near>,
    language: &Language,
    source: &str,
    found: &mut Vec<(usize, usize)>,
) {
    let text = &source[node.byte_range()];
    let harmless = language.quiet.iter().any(|kind| kind == node.kind())
        && !text.contains("derive(")
        && language.harmless(node.kind(), text);
    if harmless || empty(node, language) {
        found.push((node.start_byte(), node.end_byte()));
        return;
    }
    found.extend(chained(node, source).into_iter().flatten());
    let mut cursor = node.walk();
    let children: Vec<Node<'_>> = node.children(&mut cursor).collect();
    for (at, child) in children.iter().enumerate() {
        if !is_near(near, *child) {
            continue;
        }
        gather(*child, near, language, source, found);
        if empty(*child, language) && child.is_named() {
            let next = children.get(at + 1).filter(|next| next.kind() == ",");
            found.extend(next.map(|next| (next.start_byte(), next.end_byte())));
            let after = children.get(at + 1).filter(|next| next.kind() == "+");
            let before = at.checked_sub(1).and_then(|at| children.get(at));
            let plus = after.or(before.filter(|held| held.kind() == "+"));
            found.extend(plus.map(|plus| (plus.start_byte(), plus.end_byte())));
            let lead = before.filter(|held| matches!(held.kind(), "for" | "::"));
            found.extend(lead.map(|lead| (lead.start_byte(), lead.end_byte())));
        }
    }
}

fn empty(node: Node<'_>, language: &Language) -> bool {
    let holds = |kinds: &[String]| kinds.iter().any(|kind| kind == node.kind());
    if !node.is_named() {
        return false;
    }
    if holds(&language.erased) {
        return true;
    }
    if node.named_child_count() == 0 || !holds(&language.hollow) {
        return false;
    }
    if let Some(bounds) = node.child_by_field_name("bounds") {
        return empty(bounds, language);
    }
    let mut cursor = node.walk();
    node.named_children(&mut cursor)
        .all(|child| empty(child, language))
}
