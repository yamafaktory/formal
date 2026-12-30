//! The part of a project that one function can reach. formal follows the names from the function,
//! and leaves out the body of each function and the value of each constant that no name reaches.
//! The declarations all stay. The text that stands in place of a body calls a macro that does not
//! exist. So when a translation reaches one after all, formal starts again with the whole project.

use std::{
    collections::{
        HashMap,
        HashSet,
    },
    ops::Range,
    path::Path,
};

use tree_sitter::{
    Node,
    Parser,
};

use super::{
    Part,
    shadowed::children,
};

/// Stands in the place of the code that formal leaves out.
pub(super) const LEFT_OUT: &str = "formal_left_out";

/// A project below this many bytes is read whole.
const SMALL: usize = 200_000;

/// How many `use` formal follows for one name.
const DEEPEST: usize = 8;

const DECLARES: [&str; 7] = ["const", "enum", "fn", "static", "struct", "trait", "type"];

/// A name that code uses.
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Word<'s> {
    Name(&'s str),
    /// A method or a field, which never stands for a function outside of a type.
    Dotted(&'s str),
    /// A name with the one before it in its path.
    Path(&'s str, &'s str),
    /// A name that a pattern of the same item binds.
    Local(&'s str),
}

impl<'s> Word<'s> {
    fn text(self) -> &'s str {
        match self {
            Self::Name(text) | Self::Dotted(text) | Self::Path(_, text) | Self::Local(text) => text,
        }
    }
}

/// Stands for a name that always counts.
const ALWAYS: &str = "*";

/// An item, which counts once the function reaches one of `names`, and with it `owner` when it has
/// one.
struct Unit<'s> {
    names: Vec<&'s str>,
    owner: Option<&'s str>,
    /// What the code around the body names. It counts together with the item.
    head: HashSet<Word<'s>>,
    /// What the body names. It counts one call later.
    inner: HashSet<Word<'s>>,
    item: Range<usize>,
    body: Option<Range<usize>>,
    /// Whether the body is the value of a constant, which counts together with the item.
    is_value: bool,
    /// Whether it holds the function that the model is for.
    is_wanted: bool,
    /// Whether its name is the one of the type that it is for.
    is_by_type: bool,
    at: usize,
}

#[derive(Default)]
struct Found<'s> {
    units: Vec<Unit<'s>>,
    /// The traits that the project declares.
    traits: Vec<&'s str>,
    /// The types that the project declares.
    types: Vec<&'s str>,
    /// The names that a `use` brings in, with the name before each one in its path.
    uses: HashMap<&'s str, &'s str>,
    /// The units of an `impl` of a trait, with the trait and whether they are its methods.
    given: Vec<(usize, &'s str, bool)>,
}

fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|letter: char| !(letter.is_alphanumeric() || letter == '_'))
        .filter(|word| !word.is_empty())
}

/// The names that the text of a macro declares.
fn declared(text: &str) -> Vec<&str> {
    let mut words = words(text).filter(|word| *word != "mut");
    let mut found = Vec::new();
    while let Some(word) = words.next() {
        if DECLARES.contains(&word) {
            found.extend(words.next());
        }
    }
    found
}

/// The names between braces, as a format string holds them.
fn formatted(text: &str) -> impl Iterator<Item = &str> {
    let held = text.split('{').skip(1);
    held.filter_map(|held| {
        let end = held.find(|letter: char| !(letter.is_alphanumeric() || letter == '_'))?;
        let is_name = held.starts_with(|letter: char| letter.is_alphabetic() || letter == '_');
        is_name.then(|| &held[..end])
    })
}

/// The last name of the path of a type, without its arguments.
fn head(text: &str) -> Option<&str> {
    words(text.split('<').next().unwrap_or(text)).last()
}

/// Where an item starts, with the attributes before it.
fn start_of(item: Node<'_>) -> usize {
    let before = std::iter::successors(item.prev_named_sibling(), Node::prev_named_sibling);
    let before = before.take_while(|node| {
        matches!(
            node.kind(),
            "attribute_item" | "line_comment" | "block_comment"
        )
    });
    before
        .last()
        .map_or(item.start_byte(), |node| node.start_byte())
}

struct Reader<'s> {
    /// The declaration of the function that the model is for.
    wanted: &'s str,
    at: usize,
    source: &'s str,
    found: Found<'s>,
}

impl<'s> Reader<'s> {
    fn text(&self, node: Node<'_>) -> &'s str {
        &self.source[node.byte_range()]
    }

    fn named(&self, node: Node<'_>, part: &str) -> Option<&'s str> {
        node.child_by_field_name(part).map(|name| self.text(name))
    }

    /// The names that `node` uses, without those of `but`.
    fn words(&self, node: Node<'_>, but: &[Option<Node<'_>>]) -> HashSet<Word<'s>> {
        let mut found = HashSet::new();
        let mut bound = HashSet::new();
        let mut left = vec![(node, false)];
        while let Some((node, binds)) = left.pop() {
            if but.contains(&Some(node)) {
                continue;
            }
            let kind = node.kind();
            let text = self.text(node);
            if kind == "string_literal" {
                found.extend(formatted(text).map(Word::Name));
            } else if kind == "field_identifier" {
                found.insert(Word::Dotted(text));
            } else if kind.ends_with("identifier") && node.named_child_count() == 0 {
                let is_step = node.prev_sibling().filter(|step| step.kind() == "::");
                let before = is_step.and_then(|step| step.prev_sibling());
                if binds && before.is_none() && !text.starts_with(char::is_uppercase) {
                    bound.insert(text);
                }
                found.insert(match before.and_then(|before| head(self.text(before))) {
                    Some(before) => Word::Path(before, text),
                    None => Word::Name(text),
                });
            } else {
                let pattern = node.child_by_field_name("pattern");
                let inner = children(node).into_iter();
                left.extend(inner.map(|child| (child, binds || Some(child) == pattern)));
                if kind == "closure_parameters" {
                    left.extend(children(node).into_iter().map(|child| (child, true)));
                }
            }
        }
        let meant = |word| match word {
            Word::Name(name) if bound.contains(name) => Word::Local(name),
            _ => word,
        };
        found.into_iter().map(meant).collect()
    }

    /// Notes what the `use` below `node` brings in, after the name `before`.
    fn uses(&mut self, node: Node<'_>, before: Option<&'s str>) {
        let name = head(self.text(node));
        match node.kind() {
            "identifier" => self.found.uses.extend(name.zip(before)),
            "scoped_identifier" => {
                let path = self.named(node, "path").and_then(|path| words(path).last());
                self.found
                    .uses
                    .extend(self.named(node, "name").zip(path.or(before)));
            }
            "scoped_use_list" => {
                let path = self.named(node, "path").and_then(|path| words(path).last());
                if let Some(list) = node.child_by_field_name("list") {
                    self.uses(list, path.or(before));
                }
            }
            "use_list" => {
                for child in children(node) {
                    self.uses(child, before);
                }
            }
            _ => {}
        }
    }

    fn unit(&mut self, names: Vec<&'s str>, item: Node<'_>, body: Option<Node<'_>>) {
        self.found.units.push(Unit {
            names,
            owner: None,
            head: self.words(item, &[body, item.child_by_field_name("name")]),
            inner: body.map_or_else(HashSet::new, |body| self.words(body, &[])),
            item: start_of(item)..item.end_byte(),
            body: body.map(|body| body.byte_range()),
            is_value: item.kind() != "function_item",
            is_by_type: item.kind() == "impl_item",
            is_wanted: self.at == 0 && self.declares_wanted(item),
            at: self.at,
        });
    }

    /// The name of the type that an `impl` is for. There is none for a type that every code can
    /// have without a name for it, as a number or a type parameter.
    fn owner(&self, item: Node<'_>) -> Option<&'s str> {
        let ty = item.child_by_field_name("type")?;
        let named = ["type_identifier", "generic_type", "scoped_type_identifier"];
        let name = head(self.text(ty)).filter(|_| named.contains(&ty.kind()))?;
        let own = item.child_by_field_name("type_parameters");
        let is_own =
            own.is_some_and(|own| self.words(own, &[]).iter().any(|word| word.text() == name));
        (!is_own).then_some(name)
    }

    fn declares_wanted(&self, item: Node<'_>) -> bool {
        let mut found = self.text(item).split(self.wanted).skip(1);
        found
            .any(|rest| !rest.starts_with(|letter: char| letter.is_alphanumeric() || letter == '_'))
    }

    /// Whether `item` is a module of tests, which no build that formal reads holds.
    fn is_test(&self, item: Node<'_>) -> bool {
        let around = &self.source[start_of(item)..item.start_byte()];
        around.contains("#[cfg(test)]") && !self.declares_wanted(item)
    }

    /// Reads the items of `node`, which stand in an `impl` or a trait for the type `owner`, and
    /// give the methods of the trait `from`.
    fn items(&mut self, node: Node<'_>, owner: Option<&'s str>, from: Option<&'s str>) {
        for item in children(node) {
            self.item(item, owner, from);
        }
    }

    fn item(&mut self, item: Node<'_>, owner: Option<&'s str>, from: Option<&'s str>) {
        let name = self.named(item, "name");
        let names: Vec<&str> = name.into_iter().collect();
        let at = self.found.units.len();
        match item.kind() {
            "function_item" | "const_item" | "static_item" => {
                let is_function = item.kind() == "function_item";
                let part = if is_function { "body" } else { "value" };
                self.unit(names, item, item.child_by_field_name(part));
                self.found.units[at].owner = owner;
                self.found.given.extend(from.map(|from| (at, from, true)));
            }
            "impl_item" | "trait_item" => {
                let body = item.child_by_field_name("body");
                if item.kind() == "trait_item" {
                    self.found.traits.extend(name);
                    self.unit(names, item, body);
                    self.found.units[at].inner.clear();
                    self.found.units[at].body = None;
                    if let Some(body) = body {
                        self.items(body, name, None);
                    }
                    return;
                }
                let owner = self.owner(item).unwrap_or(ALWAYS);
                let from = self.named(item, "trait").and_then(head);
                self.unit(vec![owner], item, body);
                self.found.units[at].inner.clear();
                self.found.units[at].body = None;
                self.found.given.extend(from.map(|from| (at, from, false)));
                if let Some(body) = body {
                    self.items(body, Some(owner), from);
                }
            }
            "mod_item" if self.is_test(item) => self.unit(Vec::new(), item, None),
            "mod_item" => {
                if let Some(body) = item.child_by_field_name("body") {
                    self.items(body, None, None);
                }
            }
            "use_declaration" => {
                let text = self.text(item);
                let others = text.split(" as ").skip(1);
                let mut others: Vec<&str> = others.filter_map(|held| words(held).next()).collect();
                let path = text.rsplit_once("::").map_or("", |(path, _)| path);
                let mut path = path.split("::").filter_map(|part| words(part).last());
                if path.any(|name| name.starts_with(char::is_uppercase)) {
                    others = vec![ALWAYS];
                }
                self.unit(others, item, None);
                self.found.units[at].item = 0..0;
                if let Some(argument) = item.child_by_field_name("argument") {
                    self.uses(argument, None);
                }
            }
            "function_signature_item" | "associated_type" | "type_item" if owner.is_some() => {
                self.unit(owner.into_iter().collect(), item, None);
                self.found.units[at].is_by_type = true;
            }
            "attribute_item" | "inner_attribute_item" | "line_comment" | "block_comment" => {}
            _ => {
                self.found.types.extend(name);
                let names = match name {
                    Some(_) => names,
                    None => declared(self.text(item)),
                };
                let names = if names.is_empty() {
                    vec![ALWAYS]
                } else {
                    names
                };
                self.unit(names, item, None);
            }
        }
    }
}

fn read<'s>(at: usize, source: &'s str, wanted: &'s str) -> Option<Found<'s>> {
    let mut parser = Parser::new();
    parser
        .set_language(&tree_sitter_rust::LANGUAGE.into())
        .ok()?;
    let tree = parser.parse(source, None)?;
    if tree.root_node().has_error() {
        return None;
    }
    let mut reader = Reader {
        wanted,
        at,
        source,
        found: Found::default(),
    };
    reader.items(tree.root_node(), None, None);
    Some(reader.found)
}

/// What each of `parts` holds, read on several threads. A part with an error gives no answer.
fn every<'s>(parts: &'s [Part], wanted: &'s str) -> Option<Vec<Found<'s>>> {
    let threads = std::thread::available_parallelism().map_or(1, |count| count.get().min(8));
    std::thread::scope(|scope| {
        let work = move |first: usize| {
            let own = parts.iter().enumerate().skip(first).step_by(threads);
            own.map(|(at, part)| read(at, &part.text, wanted))
                .collect::<Option<Vec<_>>>()
        };
        let running: Vec<_> = (0..threads)
            .map(|first| scope.spawn(move || work(first)))
            .collect();
        let mut found = Vec::new();
        for thread in running {
            found.extend(thread.join().ok()??);
        }
        Some(found)
    })
}

/// An `impl` of a trait of the project counts once code names the trait. The method of a trait of
/// the library can run without a word for it, as `Drop` and `Add` do. So it counts as soon as its
/// type does. Code can have a type of the library without a word for it, so its `impl` always counts.
fn implied(found: &mut [Found<'_>]) {
    let traits: HashSet<&str> = found
        .iter()
        .flat_map(|found| found.traits.clone())
        .collect();
    let types = found.iter().flat_map(|found| found.types.clone());
    let types: HashSet<&str> = types.chain(traits.iter().copied()).collect();
    for found in found {
        for unit in &mut found.units {
            if unit.owner.is_some_and(|owner| !types.contains(owner)) {
                unit.owner = Some(ALWAYS);
            }
            if unit.is_by_type && !types.contains(unit.names[0]) {
                unit.names = vec![ALWAYS];
            }
        }
        for (at, from, is_method) in &found.given {
            let unit = &mut found.units[*at];
            match (traits.contains(from), is_method) {
                (true, false) => unit.names.push(from),
                (false, true) => unit.names = vec![unit.owner.take().unwrap_or(ALWAYS)],
                _ => {}
            }
        }
    }
}

/// Whether the function reaches a unit, and whether it reaches its body.
#[derive(Clone, Copy, Default)]
struct Reached {
    item: bool,
    body: bool,
}

/// Which item a name means.
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Meaning {
    /// Each one of that name.
    Each,
    /// The one of this part.
    Of(usize),
    /// None that formal can tell. Each one of that name keeps only what is around its body.
    Unknown,
}

struct Places<'s> {
    /// The parts that declare a function or a constant outside of a type, by its name.
    declared: HashSet<(usize, &'s str)>,
    uses: Vec<&'s HashMap<&'s str, &'s str>>,
    /// The parts of each module, by the last name of its path.
    modules: HashMap<&'s str, Vec<usize>>,
}

impl<'s> Places<'s> {
    fn of(parts: &'s [Part], found: &'s [Found<'s>]) -> Self {
        let mut places = Self {
            declared: HashSet::new(),
            uses: found.iter().map(|found| &found.uses).collect(),
            modules: HashMap::new(),
        };
        for (at, part) in parts.iter().enumerate() {
            let name = part.module.last().map_or("crate", String::as_str);
            places.modules.entry(name).or_default().push(at);
        }
        for unit in found.iter().flat_map(|found| &found.units) {
            if unit.owner.is_none() {
                let names = unit.names.iter().map(|name| (unit.at, *name));
                places.declared.extend(names);
            }
        }
        places
    }

    fn meaning(&self, at: usize, word: Word<'s>) -> Meaning {
        match word {
            Word::Name(ALWAYS) | Word::Dotted(_) | Word::Path("super" | "crate", _) => {
                Meaning::Each
            }
            Word::Name(name) | Word::Path("self" | "Self", name) => {
                self.seen_from(at, name, DEEPEST)
            }
            Word::Path(before, name) => self.within(before, name, DEEPEST),
            Word::Local(_) => Meaning::Unknown,
        }
    }

    fn seen_from(&self, at: usize, name: &'s str, left: usize) -> Meaning {
        if self.declared.contains(&(at, name)) {
            return Meaning::Of(at);
        }
        match self.uses[at].get(name) {
            Some(&("super" | "crate" | "self")) => Meaning::Each,
            Some(before) if left > 0 => self.within(before, name, left - 1),
            _ => Meaning::Unknown,
        }
    }

    /// What `name` means after the module `before`.
    fn within(&self, before: &str, name: &'s str, left: usize) -> Meaning {
        let modules = self.modules.get(before).into_iter().flatten();
        let mut found = modules
            .map(|at| self.seen_from(*at, name, left))
            .filter(|meaning| *meaning != Meaning::Unknown);
        match (found.next(), found.next()) {
            (Some(meaning), None) => meaning,
            (Some(_), Some(_)) => Meaning::Each,
            (None, _) => Meaning::Unknown,
        }
    }
}

/// What the names from `name` reach within `calls` calls.
fn reached<'s>(
    units: &[&Unit<'s>],
    places: &Places<'s>,
    name: &'s str,
    calls: usize,
) -> Vec<Reached> {
    let mut waits: HashMap<&str, Vec<usize>> = HashMap::new();
    for (at, unit) in units.iter().enumerate() {
        for name in unit.names.iter().chain(&unit.owner) {
            waits.entry(name).or_default().push(at);
        }
    }
    let mut dotted: HashSet<&str> = HashSet::new();
    let mut named: HashSet<&str> = HashSet::new();
    let mut seen: HashSet<(Word<'_>, Meaning)> = HashSet::new();
    let mut left: Vec<(Word<'_>, Meaning)> = words(name)
        .map(|name| (Word::Name(name), Meaning::Of(0)))
        .chain([(Word::Name(ALWAYS), Meaning::Each)])
        .collect();
    let mut done = vec![Reached::default(); units.len()];
    for (at, unit) in units.iter().enumerate().filter(|(_, unit)| unit.is_wanted) {
        done[at] = Reached {
            item: true,
            body: true,
        };
        let words = unit.head.iter().chain(&unit.inner).copied();
        let words = words.chain(unit.owner.map(Word::Name));
        left.extend(words.map(|word| (word, places.meaning(unit.at, word))));
    }
    for call in 0..=calls {
        let mut next = Vec::new();
        while let Some((word, meaning)) = left.pop() {
            if !seen.insert((word, meaning)) {
                continue;
            }
            dotted.insert(word.text());
            if !matches!(word, Word::Dotted(_)) {
                named.insert(word.text());
            }
            for at in waits.get(word.text()).into_iter().flatten().copied() {
                let unit = units[at];
                let is_known = |name: &&str| match unit.owner {
                    Some(owner) => dotted.contains(name) && named.contains(owner),
                    None => *name == word.text() && !matches!(word, Word::Dotted(_)),
                };
                if !unit.names.iter().any(is_known) {
                    continue;
                }
                let with = |word: &Word<'s>| (*word, places.meaning(unit.at, *word));
                if !done[at].item {
                    done[at].item = true;
                    left.extend(unit.head.iter().map(with));
                }
                let is_meant = unit.owner.is_some()
                    || matches!(meaning, Meaning::Each)
                    || meaning == Meaning::Of(unit.at);
                if (call < calls || unit.is_value) && is_meant && !done[at].body {
                    done[at].body = true;
                    let to = if unit.is_value { &mut left } else { &mut next };
                    to.extend(unit.inner.iter().map(with));
                }
            }
        }
        left = next;
    }
    done
}

/// The parts with what `name` reaches within `calls` calls, when the project is large enough for it.
pub(super) fn needed(parts: &[Part], name: &str, calls: usize) -> Option<Vec<Part>> {
    let size: usize = parts.iter().map(|part| part.text.len()).sum();
    let is_rust = |part: &Part| {
        Path::new(&part.file)
            .extension()
            .is_some_and(|end| end == "rs")
    };
    if size < SMALL || !parts.iter().all(is_rust) {
        return None;
    }
    let last = words(name).last().unwrap_or(name);
    let wanted = format!("fn {last}");
    let mut found = every(parts, &wanted)?;
    implied(&mut found);
    let units: Vec<&Unit<'_>> = found.iter().flat_map(|found| &found.units).collect();
    let places = Places::of(parts, &found);
    let mut out: Vec<(usize, Range<usize>, bool)> = Vec::new();
    for (unit, done) in units.iter().zip(reached(&units, &places, name, calls)) {
        if !done.item {
            out.push((unit.at, unit.item.clone(), false));
        } else if let Some(body) = unit.body.clone().filter(|_| !done.body) {
            out.push((unit.at, body, true));
        }
    }
    out.sort_by_key(|(at, range, _)| (*at, range.start, std::cmp::Reverse(range.end)));
    let mut kept: Vec<Part> = parts.to_vec();
    for part in &mut kept {
        part.text.clear();
    }
    let mut upto = vec![0; parts.len()];
    for (at, range, is_body) in out {
        if range.start < upto[at] || range.is_empty() {
            continue;
        }
        let old = &parts[at].text[range.clone()];
        let text = &mut kept[at].text;
        text.push_str(&parts[at].text[upto[at]..range.start]);
        let mark = if old.contains("unsafe") {
            "unsafe "
        } else {
            ""
        };
        match (is_body, old.starts_with('{')) {
            (true, true) => text.extend(["{ ", mark, "{ ", LEFT_OUT, "!() } }"]),
            (true, false) => text.extend([LEFT_OUT, "!()"]),
            (false, _) => {}
        }
        text.extend(old.chars().filter(|letter| *letter == '\n'));
        upto[at] = range.end;
    }
    for ((part, kept), upto) in parts.iter().zip(&mut kept).zip(upto) {
        kept.text.push_str(&part.text[upto..]);
    }
    Some(kept)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn part(module: &[&str], text: &str) -> Part {
        Part {
            file: format!("{}.rs", module.join("/")),
            text: text.to_string(),
            module: module.iter().map(ToString::to_string).collect(),
            features: None,
        }
    }

    /// The parts that stay for the function `name` of the first one, in a project that is large.
    fn kept(first: &str, others: &[(&str, &str)], name: &str, calls: usize) -> Vec<String> {
        let mut parts = vec![part(&["a"], first)];
        parts.extend(
            others
                .iter()
                .map(|(module, text)| part(&["a", module], text)),
        );
        parts.push(part(
            &["a", "large"],
            &"const LARGE: u8 = 1;\n".repeat(SMALL / 20),
        ));
        let kept = needed(&parts, name, calls).expect("a large project");
        let lines = kept.iter().zip(&parts);
        for (kept, part) in lines {
            assert_eq!(
                kept.text.matches('\n').count(),
                part.text.matches('\n').count()
            );
        }
        kept.into_iter()
            .map(|part| part.text.trim().to_string())
            .collect()
    }

    #[test]
    fn a_small_project_is_read_whole() {
        assert!(needed(&[part(&["a"], "fn f() {}")], "f", 4).is_none());
    }

    #[test]
    fn an_item_that_no_name_reaches_goes_away() {
        let found = kept("fn f() { g() }\nfn g() {}\nfn h() {}", &[], "f", 4);
        assert_eq!(found[0], "fn f() { g() }\nfn g() {}");
        assert_eq!(found[1], "");
    }

    #[test]
    fn a_body_that_is_too_many_calls_away_says_so() {
        let found = kept("fn f() { g() }\nfn g() { h() }\nfn h() { 1; }", &[], "f", 1);
        let left = format!("fn h() {{ {{ {LEFT_OUT}!() }} }}");
        assert_eq!(
            found[0],
            format!("fn f() {{ g() }}\nfn g() {{ h() }}\n{left}")
        );
    }

    #[test]
    fn a_body_that_goes_away_keeps_that_it_was_unsafe() {
        let found = kept("fn f() { g() }\nfn g() { unsafe { h() } }", &[], "f", 0);
        assert!(found[0].ends_with(&format!("fn g() {{ unsafe {{ {LEFT_OUT}!() }} }}")));
    }

    #[test]
    fn a_name_means_the_item_that_its_path_or_its_import_says() {
        let others = [("b", "pub fn g() { 1; }"), ("c", "pub fn g() { 2; }")];
        let by_path = kept("fn f() { b::g() }", &others, "f", 4);
        let by_import = kept("use crate::c::g;\nfn f() { g() }", &others, "f", 4);
        let left = format!("pub fn g() {{ {{ {LEFT_OUT}!() }} }}");
        assert_eq!(by_path[1..3], ["pub fn g() { 1; }", &left]);
        assert_eq!(by_import[1..3], [&left, "pub fn g() { 2; }"]);
    }

    #[test]
    fn a_method_of_the_library_stays_with_its_type() {
        let code =
            "fn f(p: P) {}\nstruct P;\nimpl Drop for P { fn drop(&mut self) { g() } }\nfn g() {}";
        assert_eq!(kept(code, &[], "f", 4)[0], code);
    }

    #[test]
    fn a_method_of_the_project_stays_when_code_names_it() {
        let rest = "struct P;\ntrait T { fn g(&self); fn h(&self); }";
        let code = format!(
            "fn f(p: P) {{ p.g() }}\n{rest}\nimpl T for P {{ fn g(&self) {{ 1; }} fn h(&self) {{ 2; }} }}"
        );
        let found = kept(&code, &[], "f", 4);
        assert!(found[0].contains("fn g(&self) { 1; }"), "{}", found[0]);
        assert!(!found[0].contains("2;"), "{}", found[0]);
    }

    #[test]
    fn an_impl_for_a_number_or_for_each_type_stays() {
        let code = "trait T { fn g(&self); }\nimpl T for u8 { fn g(&self) {} }\nimpl<X: Copy> T for X { fn g(&self) {} }";
        let found = kept("fn f(n: u8) { n.g() }", &[("b", code)], "f", 4);
        assert_eq!(found[1], code);
    }

    #[test]
    fn an_impl_for_a_type_of_the_library_stays() {
        let code =
            "trait T { type A; fn g(&self); }\nimpl T for Vec<u8> { type A = u8; fn g(&self) {} }";
        let found = kept("fn f() { vec![1].g() }", &[("b", code)], "f", 4);
        assert_eq!(found[1], code);
    }

    #[test]
    fn a_name_in_a_format_string_counts() {
        let code = "fn f() -> String { format!(\"{A} {C:?}\") }\nconst A: u8 = 1;\nconst B: u8 = 2;\nconst C: u8 = 3;";
        assert_eq!(
            kept(code, &[], "f", 4)[0],
            code.replace("const B: u8 = 2;", "")
        );
    }

    #[test]
    fn the_wanted_function_stays_when_it_is_a_method_or_inside_another_one() {
        let method = "struct P;\nimpl P { fn f(&self) { g() } }\nfn g() {}";
        assert_eq!(kept(method, &[], "f", 4)[0], method);
        let inside = "fn g() { fn f() {} }";
        assert_eq!(kept(inside, &[], "f", 4)[0], inside);
    }

    #[test]
    fn a_module_of_tests_goes_away() {
        let code = "fn f() {}\n#[cfg(test)]\nmod tests { fn g() { super::f() } }";
        assert_eq!(kept(code, &[], "f", 4)[0], "fn f() {}");
    }

    #[test]
    fn the_value_of_a_constant_stays_with_its_name() {
        let code = "fn f() -> u8 { A }\nconst A: u8 = B;\nconst B: u8 = 1;";
        assert_eq!(kept(code, &[], "f", 0)[0], code);
    }
}
