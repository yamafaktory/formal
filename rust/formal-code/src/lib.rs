//! What formal reads from the code a spec describes: its functions, the uses between them and
//! their constants, through the tree-sitter grammar of the language.

pub mod model;

use std::{
    collections::BTreeSet,
    ops::Range,
    sync::OnceLock,
};

use streaming_iterator::StreamingIterator;
use tree_sitter::{
    Language,
    Parser,
    Query,
    QueryCursor,
};

const LONGEST_STRING: usize = 64;

struct Grammar {
    name: &'static str,
    extensions: &'static [&'static str],
    language: fn() -> Language,
    query: &'static str,
}

macro_rules! grammar {
    ($name:literal, [$($extension:literal),+], $language:expr) => {
        grammar!($name, [$name], [$($extension),+], $language)
    };
    ($name:literal, [$($query:literal),+], [$($extension:literal),+], $language:expr) => {
        Grammar {
            name: $name,
            extensions: &[$($extension),+],
            language: || $language.into(),
            query: concat!($(include_str!(concat!("../queries/", $query, ".scm"))),+),
        }
    };
}

const GRAMMARS: [Grammar; 24] = [
    grammar!("c", ["c", "h"], tree_sitter_c::LANGUAGE),
    grammar!("c_sharp", ["cs"], tree_sitter_c_sharp::LANGUAGE),
    grammar!(
        "cpp",
        ["cc", "cpp", "cxx", "c++", "hh", "hpp", "hxx"],
        tree_sitter_cpp::LANGUAGE
    ),
    grammar!("dart", ["dart"], tree_sitter_dart::LANGUAGE),
    grammar!("elixir", ["ex", "exs"], tree_sitter_elixir::LANGUAGE),
    grammar!(
        "fortran",
        ["f90", "f95", "f03", "f08", "f18"],
        tree_sitter_fortran::LANGUAGE
    ),
    grammar!("go", ["go"], tree_sitter_go::LANGUAGE),
    grammar!("haskell", ["hs"], tree_sitter_haskell::LANGUAGE),
    grammar!("java", ["java"], tree_sitter_java::LANGUAGE),
    grammar!(
        "javascript",
        ["js", "mjs", "cjs", "jsx"],
        tree_sitter_javascript::LANGUAGE
    ),
    grammar!("julia", ["jl"], tree_sitter_julia::LANGUAGE),
    grammar!("kotlin", ["kt", "kts"], tree_sitter_kotlin_ng::LANGUAGE),
    grammar!("lua", ["lua"], tree_sitter_lua::LANGUAGE),
    grammar!("ocaml", ["ml"], tree_sitter_ocaml::LANGUAGE_OCAML),
    grammar!("php", ["php"], tree_sitter_php::LANGUAGE_PHP),
    grammar!("python", ["py", "pyi"], tree_sitter_python::LANGUAGE),
    grammar!("r", ["r", "R"], tree_sitter_r::LANGUAGE),
    grammar!("ruby", ["rb"], tree_sitter_ruby::LANGUAGE),
    grammar!("rust", ["rs"], tree_sitter_rust::LANGUAGE),
    grammar!("scala", ["scala", "sc"], tree_sitter_scala::LANGUAGE),
    grammar!("swift", ["swift"], tree_sitter_swift::LANGUAGE),
    grammar!(
        "tsx",
        ["javascript", "typescript"],
        ["tsx"],
        tree_sitter_typescript::LANGUAGE_TSX
    ),
    grammar!(
        "typescript",
        ["javascript", "typescript"],
        ["ts", "mts", "cts"],
        tree_sitter_typescript::LANGUAGE_TYPESCRIPT
    ),
    grammar!("zig", ["zig"], tree_sitter_zig::LANGUAGE),
];

/// What formal reads of one function of the code.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Function {
    /// The functions of the same file it names, as a call or as a value, in the order they
    /// first appear.
    pub uses: Vec<String>,
    /// Its integer literals, in the order they first appear.
    pub numbers: Vec<i128>,
    /// Its floating-point literals as decimal text, in the order they first appear.
    pub floats: Vec<String>,
    /// Whether it names a 32 bit floating-point type, or holds a literal of one.
    pub single: bool,
    /// Whether it names a 64 bit floating-point type, or holds a literal of one.
    pub double: bool,
    /// Its string and character literals without escapes, in the order they first appear.
    pub strings: Vec<String>,
    /// The fixed-width integer types it names, such as `i64` or `u32`, in the order they first
    /// appear.
    pub integers: Vec<&'static str>,
    /// Whether a parameter names a type that holds integers past 64 bits.
    pub wide: bool,
}

/// Why formal could not read a function.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Unread {
    /// formal has no grammar for the file.
    Language,
    /// The file defines no function of that name.
    Name,
}

/// The languages formal has a grammar for.
#[must_use]
pub fn languages() -> Vec<&'static str> {
    GRAMMARS.iter().map(|grammar| grammar.name).collect()
}

/// The language of `file`, from its extension, when formal has a grammar for it.
#[must_use]
pub fn language(file: &str) -> Option<&'static str> {
    grammar(file).map(|index| GRAMMARS[index].name)
}

/// What `source`, the text of `file`, says of the function `name`. A name such as `Ring::wrap`
/// or `Ring.wrap` names `wrap`. Each definition of that name counts, as the clauses of a Haskell
/// or Elixir function do.
///
/// # Errors
///
/// [`Unread::Language`] when formal has no grammar for the extension of `file`, and
/// [`Unread::Name`] when no function of the file has that name.
pub fn read(file: &str, source: &str, name: &str) -> Result<Function, Unread> {
    let index = grammar(file).ok_or(Unread::Language)?;
    let found = found(index, source).ok_or(Unread::Language)?;
    let name = bare(name);
    let ranges = found.ranges_of(name);
    if ranges.is_empty() {
        return Err(Unread::Name);
    }
    let within = |at: &Range<usize>| ranges.iter().any(|range| range.contains(&at.start));
    Ok(Function {
        uses: found
            .uses_of(name)
            .into_iter()
            .filter(|used| *used != name)
            .map(str::to_string)
            .collect(),
        numbers: unique(
            found
                .numbers
                .iter()
                .filter(|(at, _)| within(at))
                .flat_map(|(_, text)| numbers(text)),
        ),
        floats: unique(
            found
                .numbers
                .iter()
                .filter(|(at, _)| within(at))
                .filter_map(|(_, text)| float(text)),
        ),
        wide: found.takes_wide(&ranges),
        single: found.singles.iter().any(within),
        double: found.doubles.iter().any(within),
        strings: unique(
            found
                .strings
                .iter()
                .filter(|(at, _)| within(at))
                .filter_map(|(_, text)| plain(text)),
        ),
        integers: unique(
            found
                .integers
                .iter()
                .filter(|(at, _)| within(at))
                .map(|(_, width)| *width),
        ),
    })
}

/// The function a qualified name such as `Ring::wrap`, `Ring.wrap` or `Ring#wrap` names.
#[must_use]
pub fn bare(name: &str) -> &str {
    name.rsplit(['.', ':', '#']).next().unwrap_or(name)
}

fn grammar(file: &str) -> Option<usize> {
    let extension = file.rsplit_once('.')?.1;
    GRAMMARS
        .iter()
        .position(|grammar| grammar.extensions.contains(&extension))
}

fn query(index: usize) -> &'static Query {
    static QUERIES: [OnceLock<Query>; GRAMMARS.len()] = [const { OnceLock::new() }; GRAMMARS.len()];
    QUERIES[index].get_or_init(|| {
        let grammar = &GRAMMARS[index];
        Query::new(&(grammar.language)(), grammar.query).expect("each query of formal compiles")
    })
}

struct Found<'a> {
    definitions: Vec<(&'a str, Range<usize>)>,
    methods: BTreeSet<usize>,
    uses: Vec<(Range<usize>, &'a str)>,
    members: BTreeSet<usize>,
    numbers: Vec<(Range<usize>, String)>,
    singles: Vec<Range<usize>>,
    doubles: Vec<Range<usize>>,
    wide: Vec<Range<usize>>,
    parameters: Vec<Range<usize>>,
    bodies: Vec<Range<usize>>,
    strings: Vec<(Range<usize>, String)>,
    integers: Vec<(Range<usize>, &'static str)>,
}

impl<'a> Found<'a> {
    fn ranges_of(&self, name: &str) -> Vec<Range<usize>> {
        self.definitions
            .iter()
            .filter(|(defined, _)| *defined == name)
            .map(|(_, range)| range.clone())
            .collect()
    }

    fn takes_wide(&self, ranges: &[Range<usize>]) -> bool {
        self.parameters.iter().any(|parameters| {
            ranges.iter().any(|range| {
                holds(range, parameters)
                    && !self.definitions.iter().any(|(_, inner)| {
                        inner != range && holds(range, inner) && holds(inner, parameters)
                    })
                    && !self
                        .bodies
                        .iter()
                        .any(|body| holds(range, body) && holds(body, parameters))
            }) && self.wide.iter().any(|wide| holds(parameters, wide))
        })
    }

    fn uses_of(&self, name: &str) -> Vec<&'a str> {
        let ranges = self.ranges_of(name);
        let mut uses: Vec<&'a str> = Vec::new();
        for (at, used) in &self.uses {
            if ranges.iter().any(|range| range.contains(&at.start))
                && self.definitions.iter().any(|(defined, body)| {
                    defined == used
                        && (!self.methods.contains(&body.start) || self.members.contains(&at.start))
                })
                && !uses.contains(used)
            {
                uses.push(used);
            }
        }
        uses
    }
}

fn holds(outer: &Range<usize>, inner: &Range<usize>) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

fn found(index: usize, source: &str) -> Option<Found<'_>> {
    let mut parser = Parser::new();
    parser.set_language(&(GRAMMARS[index].language)()).ok()?;
    let tree = parser.parse(source, None)?;
    let query = query(index);
    let names = query.capture_names();
    let text = |range: &Range<usize>| source.get(range.clone()).unwrap_or_default();
    let mut found = Found {
        definitions: Vec::new(),
        methods: BTreeSet::new(),
        uses: Vec::new(),
        members: BTreeSet::new(),
        numbers: Vec::new(),
        singles: Vec::new(),
        doubles: Vec::new(),
        wide: Vec::new(),
        parameters: Vec::new(),
        bodies: Vec::new(),
        strings: Vec::new(),
        integers: Vec::new(),
    };
    let mut cursor = QueryCursor::new();
    let mut matches = cursor.matches(query, tree.root_node(), source.as_bytes());
    while let Some(found_match) = matches.next() {
        let mut function = None;
        let mut name = None;
        for capture in found_match.captures {
            let range = capture.node.byte_range();
            match names[capture.index as usize] {
                "function" => function = Some(range),
                "name" => name = Some(range),
                "use" => found.uses.push((range.clone(), text(&range))),
                "member" => {
                    found.members.insert(range.start);
                }
                "method" => {
                    found.methods.insert(range.start);
                }
                "number" => {
                    let language = GRAMMARS[index].name;
                    let number = text(&range).trim_start_matches('-').to_ascii_lowercase();
                    match is_single(&number, language) {
                        Some(true) => found.singles.push(range.clone()),
                        Some(false) => found.doubles.push(range.clone()),
                        None => {}
                    }
                    found
                        .numbers
                        .push((range.clone(), literal(&number, language)));
                }
                "float.f32" => found.singles.push(range),
                "float.f64" => found.doubles.push(range),
                "wide" => found.wide.push(range),
                "parameters" => found.parameters.push(range),
                "body" => found.bodies.push(range),
                "string" => found
                    .strings
                    .push((range.clone(), text(&range).to_string())),
                "string.quoted" => found
                    .strings
                    .push((range.clone(), unquoted(text(&range)).to_string())),
                other => {
                    if let Some(width) = other.strip_prefix("int.") {
                        if width.ends_with("128") {
                            found.wide.push(range.clone());
                        }
                        found.integers.push((range, width));
                    }
                }
            }
        }
        if let (Some(function), Some(name)) = (function, name) {
            found.definitions.push((text(&name), function));
        }
    }
    found.uses.sort_by_key(|(at, _)| at.start);
    outermost(&mut found.numbers);
    found.strings.sort_by_key(|(at, _)| at.start);
    outermost(&mut found.integers);
    Some(found)
}

fn outermost<T>(captures: &mut Vec<(Range<usize>, T)>) {
    captures.sort_by_key(|(at, _)| (at.start, std::cmp::Reverse(at.end)));
    let mut end = 0;
    captures.retain(|(at, _)| {
        let outermost = at.end > end;
        end = end.max(at.end);
        outermost
    });
}

fn unique<T: Ord + Clone>(items: impl Iterator<Item = T>) -> Vec<T> {
    let mut seen = BTreeSet::new();
    items.filter(|item| seen.insert(item.clone())).collect()
}

fn literal(text: &str, language: &str) -> String {
    match language {
        "fortran" => text.split('_').next().unwrap_or_default().replace('d', "e"),
        "julia" if !text.starts_with("0x") => text.replace('_', "").replace('f', "e"),
        _ => text.replace(['_', '\''], ""),
    }
}

fn is_single(text: &str, language: &str) -> Option<bool> {
    if text.starts_with("0x") {
        return None;
    }
    match language {
        "fortran" => {
            let (number, kind) = text.split_once('_').unwrap_or((text, "4"));
            number
                .contains(['.', 'e', 'd'])
                .then(|| !number.contains('d') && matches!(kind, "4" | "sp" | "real32"))
        }
        "julia" => text.contains('f').then_some(true),
        _ if text.ends_with("f64") => Some(false),
        _ => (text.ends_with('f') || text.ends_with("f32")).then_some(true),
    }
}

fn numbers(text: &str) -> Vec<i128> {
    let (radices, digits): (&[u32], &str) = [("0x", 16), ("0o", 8), ("0b", 2)]
        .iter()
        .find_map(|(prefix, radix)| {
            text.strip_prefix(prefix)
                .map(|rest| (std::slice::from_ref(radix), rest))
        })
        .unwrap_or(if text.len() > 1 && text.starts_with('0') {
            (&[8, 10], text)
        } else {
            (&[10], text)
        });
    radices
        .iter()
        .filter_map(|radix| {
            let end = digits
                .find(|c: char| !c.is_digit(*radix))
                .unwrap_or(digits.len());
            let (value, rest) = digits.split_at(end);
            let float = rest.starts_with(['.', 'e', 'p', '8', '9']);
            if value.is_empty() || float {
                return None;
            }
            i128::from_str_radix(value, *radix).ok()
        })
        .collect()
}

fn float(text: &str) -> Option<String> {
    let digits = |text: &str| {
        text.find(|c: char| !c.is_ascii_digit())
            .unwrap_or(text.len())
    };
    let whole = digits(text);
    let mut end = whole;
    if text[end..].starts_with('.') {
        end += 1 + digits(&text[end + 1..]);
    }
    let mut decimal = text[..end].to_string();
    if let Some(rest) = text[end..].strip_prefix(['e', 'd']) {
        let sign = usize::from(rest.starts_with(['+', '-']));
        let exponent = sign + digits(&rest[sign..]);
        if exponent > sign {
            decimal.push('e');
            decimal.push_str(&rest[..exponent]);
        }
    }
    let value: f64 = decimal.parse().ok()?;
    (decimal.len() > whole && value.is_finite()).then_some(decimal)
}

fn unquoted(text: &str) -> &str {
    let body = text.trim_start_matches(|c: char| c.is_ascii_alphabetic() || c == '@');
    for quote in ["\"\"\"", "'''", "\"", "'", "`"] {
        if let Some(inner) = body
            .strip_prefix(quote)
            .and_then(|rest| rest.strip_suffix(quote))
        {
            return inner;
        }
    }
    text
}

fn plain(text: &str) -> Option<String> {
    let kept = !text.contains('\\')
        && !text.chars().any(char::is_control)
        && text.chars().count() <= LONGEST_STRING;
    kept.then(|| text.to_string())
}
