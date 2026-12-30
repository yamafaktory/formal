//! The part of a project that one function can reach. formal follows the names from the function,
//! and leaves out the body of each function and the value of each constant that no name reaches.
//! The declarations all stay. The text that stands in place of a body calls a macro that does not
//! exist. So when a translation reaches one after all, formal starts again with the whole project.

use std::{
    cell::RefCell,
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
    shares::each,
};

/// Stands in the place of the code that formal leaves out.
pub(super) const LEFT_OUT: &str = "formal_left_out";

/// A project below this many bytes is read whole.
pub(super) const SMALL: usize = 200_000;

/// How many `use` formal follows for one name.
const DEEPEST: usize = 8;

/// The traits of the library whose methods run without a word for them.
const IMPLIED: [&str; 58] = [
    "Add",
    "AddAssign",
    "AsMut",
    "AsRef",
    "Binary",
    "BitAnd",
    "BitAndAssign",
    "BitOr",
    "BitOrAssign",
    "BitXor",
    "BitXorAssign",
    "Borrow",
    "Clone",
    "Debug",
    "Default",
    "Deref",
    "DerefMut",
    "Display",
    "Div",
    "DivAssign",
    "DoubleEndedIterator",
    "Drop",
    "Eq",
    "ExactSizeIterator",
    "Extend",
    "Fn",
    "FnMut",
    "FnOnce",
    "From",
    "FromIterator",
    "FromStr",
    "Future",
    "Hash",
    "Hasher",
    "Index",
    "IndexMut",
    "Into",
    "IntoFuture",
    "IntoIterator",
    "Iterator",
    "Mul",
    "MulAssign",
    "Neg",
    "Not",
    "Ord",
    "PartialEq",
    "PartialOrd",
    "Product",
    "Rem",
    "RemAssign",
    "Shl",
    "ShlAssign",
    "Shr",
    "ShrAssign",
    "Sub",
    "SubAssign",
    "Sum",
    "TryFrom",
];

/// The types that every module can use without a `use`.
const PRELUDE: [&str; 5] = ["Box", "Option", "Result", "String", "Vec"];

/// The types that code can have without a word for them.
const PRIMITIVE: [&str; 17] = [
    "bool", "char", "f32", "f64", "i8", "i16", "i32", "i64", "i128", "isize", "str", "u8", "u16",
    "u32", "u64", "u128", "usize",
];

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

impl<'s> Unit<'s> {
    /// Counts with each of `types` too, together with its body.
    fn counts_with(&mut self, types: impl IntoIterator<Item = &'s str>) {
        self.names.extend(types);
        self.names.extend(self.owner.take());
        self.head.extend(std::mem::take(&mut self.inner));
        self.body = None;
    }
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

/// The call of a macro in the place of an item, or in a body or a value.
struct Call<'s> {
    at: usize,
    /// The macros in its text, with `impl` when the text holds that word.
    macros: Vec<&'s str>,
    /// The pieces of its text, without the comments and the strings.
    code: Vec<&'s str>,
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
    /// The other names of a type, with the names in the type.
    aliases: Vec<(&'s str, Vec<&'s str>)>,
    /// The units that hold an `impl` inside a macro, a body or a value, with the type that it is for.
    buried: Vec<(usize, &'s str)>,
    /// The units that call a macro.
    calls: Vec<Call<'s>>,
    /// The macros of the project, with their text.
    macros: Vec<(&'s str, &'s str)>,
}

fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|letter: char| !(letter.is_alphanumeric() || letter == '_'))
        .filter(|word| !word.is_empty())
}

/// The names that the text of a macro declares.
fn declared(text: &str) -> Vec<&str> {
    let marks = ["async", "extern", "mut", "ref", "unsafe"];
    let mut words = words(text).filter(|word| !marks.contains(word)).peekable();
    let mut found = Vec::new();
    while let Some(word) = words.next() {
        if DECLARES.contains(&word) {
            found.extend(words.next_if(|name| !DECLARES.contains(name)));
        }
    }
    found
}

/// The words and the marks of `text`.
fn tokens(text: &str) -> Vec<&str> {
    let letter = |letter: char| letter.is_alphanumeric() || letter == '_';
    let mut found = Vec::new();
    let mut rest = text.trim_start();
    while let Some(first) = rest.chars().next() {
        let end = if letter(first) {
            rest.find(|held| !letter(held)).unwrap_or(rest.len())
        } else {
            first.len_utf8()
        };
        found.push(&rest[..end]);
        rest = rest[end..].trim_start();
    }
    found
}

/// The types that each `impl` in the text of a macro is for. A type that the text does not tell is
/// `ALWAYS`. The `impl` of a type as `impl Fn()` is none of them.
fn implemented<'s>(pieces: &[&'s str]) -> Vec<&'s str> {
    let tokens: Vec<&str> = pieces.iter().flat_map(|piece| tokens(piece)).collect();
    let mut found = Vec::new();
    for at in (0..tokens.len()).filter(|at| tokens[*at] == "impl") {
        let mut before = tokens[..at].iter().rev();
        let before = before.find(|word| !["unsafe", "default"].contains(word));
        let head = tokens[at + 1..]
            .iter()
            .take_while(|word| !["{", "where"].contains(word));
        let head: Vec<&str> = head.copied().collect();
        let is_for = |pair: &[&str]| pair[0] == "for" && pair[1] != "<";
        let is_inside = [",", "(", "<", "&", ":", "=", ">", "+"];
        if before.is_some_and(|before| is_inside.contains(before)) && !head.windows(2).any(is_for) {
            continue;
        }
        let mut depth = 0;
        let mut ty = Vec::new();
        for (at, word) in head.iter().enumerate() {
            let is_arrow = *word == ">" && at > 0 && head[at - 1] == "-";
            match *word {
                "<" => depth += 1,
                ">" if !is_arrow => depth -= 1,
                "for" if depth == 0 => ty.clear(),
                word if depth == 0 => ty.push(word),
                _ => {}
            }
        }
        let is_name = |word: &str| word == ":" || words(word).next().is_some();
        let is_path = ty.iter().all(|word| is_name(word));
        found.push(ty.last().copied().filter(|_| is_path).unwrap_or(ALWAYS));
    }
    found
}

fn is_type_name(name: &str) -> bool {
    name.starts_with(char::is_uppercase)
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

/// The attributes and the comments before an item.
fn before(item: Node<'_>) -> impl Iterator<Item = Node<'_>> {
    let before = std::iter::successors(item.prev_named_sibling(), Node::prev_named_sibling);
    before.take_while(|node| {
        matches!(
            node.kind(),
            "attribute_item" | "line_comment" | "block_comment"
        )
    })
}

/// Where an item starts, with the attributes before it.
fn start_of(item: Node<'_>) -> usize {
    before(item)
        .last()
        .map_or(item.start_byte(), |node| node.start_byte())
}

/// Whether `text` holds the declaration `wanted`, and not only a longer one.
fn declares(text: &str, wanted: &str) -> bool {
    let mut found = text.split(wanted).skip(1);
    found.any(|rest| !rest.starts_with(|letter: char| letter.is_alphanumeric() || letter == '_'))
}

/// Whether the function `wanted` of `part` can be the one of a test, which needs the test modules.
fn is_tested(part: &Part, wanted: &str) -> bool {
    let marked = part.text.split_once("#[cfg(test)]");
    part.module.iter().any(|name| name.starts_with("test"))
        || marked.is_some_and(|(_, after)| declares(after, wanted))
}

struct Reader<'s> {
    /// Whether the modules of tests stay.
    keeps_tests: bool,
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
            if matches!(kind, "string_literal" | "raw_string_literal") {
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
            "use_as_clause" => {
                let path = self.named(node, "path").and_then(|path| words(path).last());
                let alias = self.named(node, "alias").zip(path);
                let alias = alias.map(|(alias, path)| (alias, vec![path]));
                self.found.aliases.extend(alias);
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
        declares(self.text(item), self.wanted)
    }

    /// Whether `item` is a module of tests, which no build that formal reads holds.
    fn is_test(&self, item: Node<'_>) -> bool {
        if self.keeps_tests {
            return false;
        }
        before(item).any(|node| self.text(node) == "#[cfg(test)]") && !self.declares_wanted(item)
    }

    /// Whether a body around the `impl` `node` declares its type `owner`. No other code can name that
    /// type then.
    fn is_declared_around(&self, node: Node<'_>, owner: &str) -> bool {
        let around = std::iter::successors(node.parent(), Node::parent);
        let mut around = around.take_while(|held| held.kind() != "source_file");
        around.any(|held| {
            let is_body = held.kind() == "block";
            let mut items = children(held).into_iter().filter(|_| is_body);
            items.any(|item| {
                matches!(item.kind(), "struct_item" | "enum_item" | "union_item")
                    && self.named(item, "name") == Some(owner)
            })
        })
    }

    /// The pieces of the text of `node`, without its comments and its strings.
    fn code(&self, node: Node<'_>) -> Vec<&'s str> {
        let skips = |node: Node<'_>| {
            node.kind().ends_with("_comment") || node.kind().ends_with("string_literal")
        };
        let mut found = Vec::new();
        let mut from = node.start_byte();
        let mut left = vec![node];
        while let Some(node) = left.pop() {
            if skips(node) {
                found.push(&self.source[from..node.start_byte()]);
                from = node.end_byte();
            } else {
                left.extend(children(node).into_iter().rev());
            }
        }
        found.push(&self.source[from..node.end_byte()]);
        found
    }

    /// The types of each `impl` inside the body or the value `node`.
    fn buried(&self, node: Node<'_>) -> Vec<&'s str> {
        if !self.text(node).contains("impl") {
            return Vec::new();
        }
        if node.kind() != "impl_item" {
            let inner = children(node).into_iter();
            return inner.flat_map(|child| self.buried(child)).collect();
        }
        let owner = self.owner(node).unwrap_or(ALWAYS);
        let is_inside = self.is_declared_around(node, owner);
        (!is_inside).then_some(owner).into_iter().collect()
    }

    /// Notes what the call of a macro in the place of an item declares.
    fn called(&mut self, item: Node<'_>, at: usize) {
        let own = declared(self.text(item)).into_iter();
        let own = own.filter(|name| is_type_name(name));
        self.found.types.extend(own);
        self.calls(item, at);
    }

    /// Notes the calls of macros in `node`.
    fn calls(&mut self, node: Node<'_>, at: usize) {
        if !self.text(node).contains('!') {
            return;
        }
        if node.kind() == "macro_definition" {
            let name = self.named(node, "name");
            let held = name.map(|name| (name, self.text(node)));
            self.found.macros.extend(held);
            return;
        }
        if node.kind() != "macro_invocation" {
            for child in children(node) {
                self.calls(child, at);
            }
            return;
        }
        let code = self.code(node);
        let tokens: Vec<&str> = code.iter().flat_map(|piece| tokens(piece)).collect();
        let pairs = tokens.windows(2);
        let macros = pairs.filter(|pair| pair[0] == "impl" || pair[1] == "!");
        let macros = macros.map(|pair| pair[0]).collect();
        self.found.calls.push(Call { at, macros, code });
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
                let body = item.child_by_field_name(part);
                let buried = body.map_or_else(Vec::new, |body| self.buried(body));
                let buried = buried.into_iter().map(|ty| (at, ty));
                self.found.buried.extend(buried);
                if let Some(body) = body {
                    self.calls(body, at);
                }
                self.unit(names, item, body);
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
            "attribute_item"
            | "extern_crate_declaration"
            | "inner_attribute_item"
            | "line_comment"
            | "block_comment" => {}
            _ if owner.is_some() => {
                self.unit(owner.into_iter().collect(), item, None);
                self.found.units[at].is_by_type = true;
            }
            _ => {
                self.found.types.extend(name);
                if item.kind() == "type_item" {
                    let held = self.named(item, "type").unwrap_or_default();
                    let held = words(held).filter(|name| is_type_name(name)).collect();
                    self.found.aliases.extend(name.map(|name| (name, held)));
                }
                if item.kind() == "macro_definition" {
                    let held = name.map(|name| (name, self.text(item)));
                    self.found.macros.extend(held);
                } else if name.is_none() {
                    self.called(item, at);
                }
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

fn read<'s>(at: usize, source: &'s str, wanted: &'s str, keeps_tests: bool) -> Option<Found<'s>> {
    let mut parser = Parser::new();
    parser
        .set_language(&tree_sitter_rust::LANGUAGE.into())
        .ok()?;
    let tree = parser.parse(source, None)?;
    if tree.root_node().has_error() {
        return None;
    }
    let mut reader = Reader {
        keeps_tests,
        wanted,
        at,
        source,
        found: Found::default(),
    };
    reader.items(tree.root_node(), None, None);
    Some(reader.found)
}

/// The names of the types behind each alias, through the aliases in between.
fn aliases<'s>(found: &[Found<'s>]) -> HashMap<&'s str, Vec<&'s str>> {
    let mut all: HashMap<&str, Vec<&str>> = HashMap::new();
    for (name, held) in found.iter().flat_map(|found| &found.aliases) {
        all.entry(name).or_default().extend(held);
    }
    let names: Vec<&str> = all.keys().copied().collect();
    for name in names {
        let mut held = all[name].clone();
        let mut at = 0;
        while let Some(next) = held.get(at).copied() {
            let more = all.get(next).into_iter().flatten();
            let more: Vec<&str> = more.filter(|name| !held.contains(name)).copied().collect();
            held.extend(more);
            at += 1;
        }
        all.insert(name, held);
    }
    all
}

/// The macros of the project that write an `impl` or call such a macro, with the names in their text.
fn writers<'s>(found: &[Found<'s>]) -> HashMap<&'s str, HashSet<&'s str>> {
    let mut left: Vec<(&str, HashSet<&str>)> = found
        .iter()
        .flat_map(|found| &found.macros)
        .map(|(name, text)| (*name, words(text).skip(2).collect()))
        .collect();
    let mut known: HashMap<&str, HashSet<&str>> = HashMap::from([("impl", HashSet::new())]);
    loop {
        let writes = |held: &HashSet<&str>| held.iter().any(|word| known.contains_key(word));
        let (new, others): (Vec<_>, Vec<_>) = left.into_iter().partition(|(_, held)| writes(held));
        if new.is_empty() {
            return known;
        }
        for (name, held) in new {
            let inner = held.iter().filter_map(|word| known.get(word)).flatten();
            let held: HashSet<&str> = inner.chain(&held).copied().collect();
            known.entry(name).or_default().extend(held);
        }
        left = others;
    }
}

/// An `impl` of a trait of the project counts once code names the trait. The method of a trait of
/// the library can run without a word for it, as `Drop` and `Add` do. So it counts as soon as its
/// type does. Code can have a type of the library without a word for it, so its `impl` always counts.
fn implied<'s>(found: &mut [Found<'s>]) {
    let traits: HashSet<&str> = found
        .iter()
        .flat_map(|found| found.traits.clone())
        .collect();
    let types = found.iter().flat_map(|found| found.types.clone());
    let types: HashSet<&str> = types
        .chain(traits.iter().copied())
        .filter(|name| !PRELUDE.contains(name))
        .collect();
    let writers = writers(found);
    let aliases = aliases(found);
    let meant = |name: &'s str| -> Vec<&'s str> {
        let held = aliases.get(name).into_iter().flatten().copied();
        let is_only_alias = aliases.contains_key(name) && !types.contains(name);
        let names = (!is_only_alias).then_some(name).into_iter().chain(held);
        let own = |name| if types.contains(name) { name } else { ALWAYS };
        names.map(own).collect()
    };
    for found in found {
        for unit in &mut found.units {
            if unit.owner.is_some_and(|owner| !types.contains(owner)) {
                unit.owner = Some(ALWAYS);
            }
            if unit.is_by_type && !types.contains(unit.names[0]) {
                unit.names = vec![ALWAYS];
            }
            if unit.is_by_type
                && let Some(held) = aliases.get(unit.names[0])
            {
                let is_own = !held.is_empty() && held.iter().all(|name| types.contains(name));
                unit.names.extend(held.iter().filter(|_| is_own));
                if !is_own {
                    unit.names.push(ALWAYS);
                }
            }
        }
        for (at, from, is_method) in &found.given {
            let unit = &mut found.units[*at];
            let is_implied = IMPLIED.contains(from);
            match (traits.contains(from), is_method) {
                (true, false) => unit.names.push(from),
                (own, true) if is_implied || !own => {
                    unit.names = vec![unit.owner.take().unwrap_or(ALWAYS)];
                }
                _ => {}
            }
        }
        for (at, ty) in &found.buried {
            found.units[*at].counts_with(meant(ty));
        }
        for call in &found.calls {
            let written = call.macros.iter().filter_map(|name| writers.get(name));
            let written: Vec<&HashSet<&str>> = written.collect();
            if written.is_empty() {
                continue;
            }
            let is_own = |name: &&str| types.contains(name) || aliases.contains_key(name);
            let mut names: HashSet<&str> =
                call.code.iter().flat_map(|piece| words(piece)).collect();
            let calls_writer = written.iter().any(|held| !held.is_empty());
            let is_plain = calls_writer && PRIMITIVE.iter().any(|name| names.contains(name));
            names.retain(|name| is_own(name));
            let is_plain = is_plain || calls_writer && names.is_empty();
            names.extend(written.into_iter().flatten().copied().filter(is_own));
            let always = implemented(&call.code).into_iter();
            let always = always.filter(|ty| !is_own(ty)).map(|_| ALWAYS);
            let always = always.chain(is_plain.then_some(ALWAYS));
            let names = names.into_iter().flat_map(&meant).chain(always);
            found.units[call.at].counts_with(names);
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
    /// What a name means in a part, with the number of `use` that were left for it.
    known: RefCell<HashMap<(usize, &'s str, usize), Meaning>>,
}

impl<'s> Places<'s> {
    fn of(parts: &'s [Part], found: &'s [Found<'s>]) -> Self {
        let mut places = Self {
            declared: HashSet::new(),
            uses: found.iter().map(|found| &found.uses).collect(),
            modules: HashMap::new(),
            known: RefCell::default(),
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
        if let Some(known) = self.known.borrow().get(&(at, name, left)) {
            return *known;
        }
        let found = match self.uses[at].get(name) {
            Some(&("super" | "crate" | "self")) => Meaning::Each,
            Some(before) if left > 0 => self.within(before, name, left - 1),
            _ => Meaning::Unknown,
        };
        self.known.borrow_mut().insert((at, name, left), found);
        found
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
    let keeps_tests = is_tested(&parts[0], &wanted);
    let found = each(parts.len(), |at| {
        read(at, &parts[at].text, &wanted, keeps_tests)
    });
    let mut found = found.into_iter().collect::<Option<Vec<_>>>()?;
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
    let holds_code = kept.iter().any(|part| !part.text.trim().is_empty());
    holds_code.then_some(kept)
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
    fn an_impl_that_a_macro_a_constant_or_a_body_holds_stays_with_its_type() {
        let given = "impl P { fn g(&self) -> u8 { 2 } }";
        for held in [
            format!("const _: () = {{ {given} }};"),
            format!("fn setup() {{ {given} }}"),
            format!("cfg_rt! {{ {given} }}"),
            format!("cfg_if! {{ if #[cfg(unix)] {{ {given} }} }}"),
            format!("fn setup() {{ cfg_rt! {{ {given} }} }}"),
            "impl P { mk! { fn g => 2; } }".to_string(),
            "impl T for P { mk! { fn g => 2; } }".to_string(),
            "macro_rules! make { ($t:ty, $n:ident) => { impl $t { fn $n(&self) -> u8 { 2 } } } }\nmake! { P, g }".to_string(),
            "macro_rules! outer { ($($t:tt)*) => { make! { $($t)* } } }\nmacro_rules! make { ($t:ty; fn $n:ident) => { impl $t { fn $n(&self) -> u8 { 2 } } } }\nouter! { P; fn g }".to_string(),
        ] {
            let code = format!("fn f(p: &P) -> u8 {{ p.g() }}\nstruct P;\n{held}");
            assert_eq!(kept(&code, &[], "f", 4)[0], code);
            if held.contains("macro_rules") {
                continue;
            }
            let code = format!("fn f() -> u8 {{ 1 }}\nstruct P;\n{held}");
            let found = kept(&code, &[], "f", 4);
            assert!(!found[0].contains("struct P"), "{}", found[0]);
        }
    }

    #[test]
    fn a_macro_call_declares_what_follows_the_marks_of_an_item() {
        let text = "x! { const fn g() {} static ref A: u8 = 1; pub unsafe extern fn h() {} static mut B: u8 = 1; const C: u8 = 1; }";
        assert_eq!(declared(text), ["g", "A", "h", "B", "C"]);
    }

    #[test]
    fn a_crate_that_code_names_stays() {
        let code = "extern crate alloc;\nfn f() { crate::alloc::go() }";
        assert_eq!(kept(code, &[], "f", 4)[0], code);
    }

    #[test]
    fn a_function_of_a_test_module_keeps_the_other_ones() {
        let code = "#[cfg(test)]\nmod tests { fn f() { crate::b::tests::g() } }";
        let other = "#[cfg(test)]\nmod tests { pub fn g() {} }";
        let found = kept(code, &[("b", other)], "f", 4);
        assert!(found[1].contains("pub fn g()"), "{}", found[1]);
    }

    #[test]
    fn the_text_of_a_macro_tells_the_type_of_each_impl() {
        for (text, types) in [
            ("impl P { }", vec!["P"]),
            (
                "impl<T: Fn() -> u8> a::T<u8> for b::P<T> where T: Copy { }",
                vec!["P"],
            ),
            (
                "unsafe impl Send for P {} impl Q { fn a() -> impl Fn(u8) { } }",
                vec!["P", "Q"],
            ),
            ("impl T for $t { }", vec![ALWAYS]),
            ("impl T for &P { }", vec![ALWAYS]),
            ("impl T for (P, Q) { }", vec![ALWAYS]),
            ("impl T for [u8] { }", vec![ALWAYS]),
            ("fn g(a: impl Fn(u8), b: &impl T) -> impl T { }", vec![]),
        ] {
            assert_eq!(implemented(&[text]), types, "{text}");
        }
    }

    #[test]
    fn a_type_that_a_body_declares_for_itself_keeps_no_other_code() {
        let code = "fn f() -> u8 { 1 }\nfn g() { struct P; { impl Drop for P { fn drop(&mut self) {} } } }";
        assert_eq!(kept(code, &[], "f", 4)[0], "fn f() -> u8 { 1 }");
        let code = "fn f(p: P) -> u8 { 1 }\nstruct P;\nfn g() { { struct P; } impl Drop for P { fn drop(&mut self) {} } }";
        assert_eq!(kept(code, &[], "f", 4)[0], code);
    }

    #[test]
    fn modules_of_one_name_that_import_each_other_take_no_time() {
        let mut parts = vec![part(&["a"], "fn f() { m::g() }")];
        for at in 0..30 {
            let above = format!("n{at}");
            parts.push(part(&["a", &above, "m"], "pub use super::m::g;"));
        }
        parts.push(part(
            &["a", "large"],
            &"const LARGE: u8 = 1;\n".repeat(SMALL / 20),
        ));
        assert!(needed(&parts, "f", 4).is_some());
    }

    #[test]
    fn a_project_that_keeps_nothing_is_read_whole() {
        let text = format!("fn g() {{}}{}", "\n".repeat(SMALL));
        assert!(needed(&[part(&["a"], &text)], "f", 4).is_none());
    }

    #[test]
    fn a_comment_in_a_macro_call_holds_no_impl() {
        let code = "fn f() -> u8 { 1 }\nfn g() { x! { // the impl of it\n a, \"impl P\" } }";
        assert_eq!(kept(code, &[], "f", 4)[0], "fn f() -> u8 { 1 }");
    }

    #[test]
    fn the_impl_of_a_type_in_a_signature_holds_nothing() {
        let code = "fn f() -> u8 { 1 }\ncfg_rt! { fn g(a: impl Fn(u8)) -> impl Iterator<Item = u8> { a } }";
        assert_eq!(kept(code, &[], "f", 4)[0], "fn f() -> u8 { 1 }");
    }

    #[test]
    fn a_trait_named_like_one_of_the_library_still_runs_by_itself() {
        let code = "fn f(p: P) {}\nstruct P;\nimpl std::ops::Drop for P { fn drop(&mut self) { g() } }\nfn g() {}";
        let found = kept(code, &[("b", "trait Drop { fn drop(&mut self); }")], "f", 4);
        assert_eq!(found[0], code);
    }

    #[test]
    fn an_impl_for_a_type_of_the_prelude_stays_beside_another_type_of_that_name() {
        let code = "trait T { fn g(&self); }\nimpl T for Option<u8> { fn g(&self) {} }";
        let others = [("b", code), ("c", "struct Option;")];
        assert_eq!(kept("fn f() { Some(3).g() }", &others, "f", 4)[1], code);
    }

    #[test]
    fn a_comment_about_tests_and_a_raw_format_string_change_nothing() {
        let code = "fn f() { m::g(); format!(r\"{A}\") }\nconst A: u8 = 1;\n// not #[cfg(test)] any more\nmod m { fn g() {} }";
        let found = kept(code, &[], "f", 4);
        assert!(found[0].contains("const A: u8 = 1;"), "{}", found[0]);
        assert!(found[0].contains("mod m { fn g()"), "{}", found[0]);
    }

    #[test]
    fn each_file_of_many_keeps_its_own_imports() {
        let names: Vec<String> = (0..40).map(|at| format!("m{at}")).collect();
        let texts: Vec<String> = (0..40)
            .map(|at| match at {
                0 | 1 => format!("pub fn g() {{ {at}; }}"),
                _ => format!("use crate::m{}::g;\npub fn h{at}() {{ g() }}", at % 2),
            })
            .collect();
        let others: Vec<(&str, &str)> = names
            .iter()
            .map(String::as_str)
            .zip(texts.iter().map(String::as_str))
            .collect();
        let found = kept("fn f() { crate::m17::h17() }", &others, "f", 4);
        assert!(found[1].contains(LEFT_OUT), "{}", found[1]);
        assert_eq!(found[2], texts[1]);
        assert_eq!(found[18], texts[17]);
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
