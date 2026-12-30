//! A call to a macro that the code writes, turned into the text that the macro stands for.

use std::{
    collections::{
        BTreeMap,
        HashMap,
        HashSet,
    },
    rc::Rc,
};

use tree_sitter::{
    Node,
    Tree,
};

use super::{
    language::Expands,
    named::Named,
};

const PUNCTUATION: [&str; 25] = [
    "<<=", ">>=", "...", "..=", "::", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "+=", "-=",
    "*=", "/=", "%=", "^=", "&=", "|=", "<<", ">>", "..", "$",
];

/// The words that a declaration can start with.
const DECLARES: [&str; 14] = [
    "async", "const", "enum", "extern", "fn", "impl", "mod", "static", "struct", "trait", "type",
    "union", "unsafe", "use",
];

const LARGEST: usize = 1 << 20;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Word,
    Literal,
    Lifetime,
    Mark,
    Group,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Token {
    kind: Kind,
    text: String,
    inner: Vec<Token>,
    apart: bool,
    /// How many lines the code that calls the macro begins before the token, and before the end of
    /// a group.
    lines: [usize; 2],
}

impl Token {
    fn is(&self, text: &str) -> bool {
        self.kind != Kind::Group && self.kind != Kind::Literal && self.text == text
    }

    fn opens(&self, text: &str) -> bool {
        self.kind == Kind::Group && self.text == text
    }
}

struct Lexer<'s> {
    rest: &'s str,
}

impl<'s> Lexer<'s> {
    fn cut(&mut self, length: usize) -> &'s str {
        let (cut, rest) = self.rest.split_at(length);
        self.rest = rest;
        cut
    }

    /// Whether blanks or comments come next, and how many lines they begin.
    fn blanks(&mut self) -> Option<(bool, usize)> {
        let start = self.rest;
        loop {
            self.rest = self.rest.trim_start();
            if self.rest.starts_with("//") {
                let end = self.rest.find('\n').unwrap_or(self.rest.len());
                self.cut(end);
            } else if self.rest.starts_with("/*") {
                let (mut depth, mut at) = (0, 0);
                loop {
                    let rest = self.rest.get(at..)?;
                    if rest.starts_with("/*") {
                        depth += 1;
                        at += 2;
                    } else if rest.starts_with("*/") {
                        depth -= 1;
                        at += 2;
                    } else {
                        at += rest.chars().next()?.len_utf8();
                    }
                    if depth == 0 {
                        break;
                    }
                }
                self.cut(at);
            } else {
                let skipped = &start[..start.len() - self.rest.len()];
                return Some((!skipped.is_empty(), newlines(skipped)));
            }
        }
    }

    fn quoted(&self, start: usize, mark: char) -> Option<usize> {
        let mut escaped = false;
        for (at, letter) in self.rest.get(start..)?.char_indices() {
            if escaped {
                escaped = false;
            } else if letter == '\\' {
                escaped = true;
            } else if letter == mark {
                return Some(start + at + 1);
            }
        }
        None
    }

    fn literal(&self) -> Option<usize> {
        let prefix = self
            .rest
            .find(|letter: char| !letter.is_ascii_lowercase())?;
        let after = &self.rest[prefix..];
        match &self.rest[..prefix] {
            "" | "b" | "c" if after.starts_with('"') => self.quoted(prefix + 1, '"'),
            "b" if after.starts_with('\'') => self.quoted(prefix + 1, '\''),
            "r" | "br" | "cr" => {
                let fence = after.find(|letter| letter != '#')?;
                let text = after[fence..].strip_prefix('"')?;
                let close = format!("\"{}", "#".repeat(fence));
                let end = text.find(&close)?;
                Some(prefix + fence + 1 + end + close.len())
            }
            _ => None,
        }
    }

    fn quote(&self) -> Option<(Kind, usize)> {
        let mut letters = self.rest.strip_prefix('\'')?.chars();
        let first = letters.next()?;
        let next = letters.next();
        if first == '\\' || next == Some('\'') {
            let end = if next == Some('\'') && first != '\\' {
                first.len_utf8() + 2
            } else {
                self.quoted(1, '\'')?
            };
            return Some((Kind::Literal, end));
        }
        Some((Kind::Lifetime, 1 + word(&self.rest[1..])))
    }

    fn number(&self) -> usize {
        let mut end = word(self.rest);
        let after = &self.rest[end..];
        let hex = self.rest.starts_with("0x");
        let digits = after.strip_prefix('.').map(word);
        if let Some(digits) = digits
            && !hex
            && after[1..].starts_with(|letter: char| letter.is_ascii_digit())
        {
            end += 1 + digits;
        } else if digits == Some(0) && !hex && !after.starts_with("..") {
            end += 1;
        }
        let exponent = !hex && self.rest[..end].ends_with(['e', 'E']);
        if exponent && self.rest[end..].starts_with(['+', '-']) {
            end += 1 + word(&self.rest[end + 1..]);
        }
        end
    }

    fn token(&mut self, (apart, lines): (bool, usize)) -> Option<Token> {
        let first = self.rest.chars().next()?;
        let (kind, length) = if let Some(length) = self.literal() {
            (Kind::Literal, length)
        } else if first == '\'' {
            self.quote()?
        } else if first.is_ascii_digit() {
            (Kind::Literal, self.number())
        } else if self.rest.starts_with("r#") {
            (Kind::Word, 2 + word(&self.rest[2..]))
        } else if first.is_alphabetic() || first == '_' {
            (Kind::Word, word(self.rest))
        } else {
            let known = PUNCTUATION.iter();
            let known = known.filter(|mark| self.rest.starts_with(**mark));
            let length = known.map(|mark| mark.len()).max();
            (Kind::Mark, length.unwrap_or(first.len_utf8()))
        };
        Some(Token {
            kind,
            text: self.cut(length).to_string(),
            inner: Vec::new(),
            apart,
            lines: [lines, 0],
        })
    }

    /// The tokens up to `close`, and how many lines begin before it.
    fn all(&mut self, close: Option<char>) -> Option<(Vec<Token>, usize)> {
        let mut found = Vec::new();
        loop {
            let (apart, lines) = self.blanks()?;
            let Some(first) = self.rest.chars().next() else {
                return close.is_none().then_some((found, lines));
            };
            if Some(first) == close {
                self.cut(1);
                return Some((found, lines));
            }
            let end = match first {
                '(' => ')',
                '[' => ']',
                '{' => '}',
                ')' | ']' | '}' => return None,
                _ => {
                    found.push(self.token((apart, lines))?);
                    continue;
                }
            };
            let text = self.cut(1).to_string();
            let (inner, last) = self.all(Some(end))?;
            found.push(Token {
                kind: Kind::Group,
                text,
                inner,
                apart,
                lines: [lines, last],
            });
        }
    }
}

fn word(text: &str) -> usize {
    text.find(|letter: char| !(letter.is_alphanumeric() || letter == '_'))
        .unwrap_or(text.len())
}

pub(super) fn newlines(text: &str) -> usize {
    text.bytes().filter(|byte| *byte == b'\n').count()
}

fn tokens(text: &str) -> Option<Vec<Token>> {
    Some(Lexer { rest: text }.all(None)?.0)
}

/// Each name that a template of `quote!` replaces by a value.
pub(super) fn interpolated(text: &str) -> Option<Vec<String>> {
    fn named(held: &[Token], found: &mut Vec<String>) {
        for (at, token) in held.iter().enumerate() {
            let marked = at > 0 && held[at - 1].is("#");
            if token.kind == Kind::Word && marked && !found.contains(&token.text) {
                found.push(token.text.clone());
            }
            named(&token.inner, found);
        }
    }
    let mut found = Vec::new();
    named(&tokens(text)?, &mut found);
    Some(found)
}

pub(super) fn separated(text: &str) -> Option<Vec<String>> {
    let held = tokens(text)?;
    let parts = held.split(|token| token.kind == Kind::Mark && token.text == ",");
    let parts = parts.filter(|part| !part.is_empty()).map(|part| {
        let mut text = String::new();
        write(part, false, &mut text);
        text
    });
    Some(parts.collect())
}

/// Writes the tokens after `text`, on the lines where the code has them when `placed` holds.
fn write(tokens: &[Token], placed: bool, text: &mut String) {
    for token in tokens {
        let joined = text.ends_with(|letter: char| letter.is_alphanumeric() || letter == '_')
            && token.text.starts_with(|letter: char| {
                letter.is_alphanumeric() || matches!(letter, '_' | '"' | '\'')
            });
        if placed && token.lines[0] > 0 {
            text.extend(std::iter::repeat_n('\n', token.lines[0]));
        } else if token.apart || joined {
            text.push(' ');
        }
        text.push_str(&token.text);
        if token.kind == Kind::Group {
            write(&token.inner, placed, text);
            text.extend(std::iter::repeat_n('\n', token.lines[1]).filter(|_| placed));
            text.push(match token.text.as_str() {
                "(" => ')',
                "[" => ']',
                _ => '}',
            });
        }
    }
}

#[derive(Clone, Debug)]
enum Held {
    Tokens(Rc<Vec<Token>>),
    Many(Rc<Vec<Bound>>),
}

type Bound = HashMap<String, Held>;

struct Repeat<'p> {
    inner: &'p [Token],
    mark: Option<&'p Token>,
    count: &'p str,
    length: usize,
}

fn repeat(pattern: &[Token]) -> Option<Repeat<'_>> {
    let [dollar, group, rest @ ..] = pattern else {
        return None;
    };
    if !dollar.is("$") || !group.opens("(") {
        return None;
    }
    let counts = |token: &Token| ["*", "+", "?"].iter().any(|count| token.is(count));
    let (mark, count, length) = match rest {
        [count, ..] if counts(count) => (None, count, 3),
        [mark, count, ..] if counts(count) => (Some(mark), count, 4),
        _ => return None,
    };
    Some(Repeat {
        inner: &group.inner,
        mark,
        count: &count.text,
        length,
    })
}

fn names(pattern: &[Token], found: &mut Vec<String>) {
    for (at, token) in pattern.iter().enumerate() {
        names(&token.inner, found);
        let named = at > 0 && pattern[at - 1].is("$") && token.kind == Kind::Word;
        if named && pattern.get(at + 1).is_some_and(|next| next.is(":")) {
            found.push(token.text.clone());
        }
    }
}

fn until(input: &[Token], ends: &[&str]) -> usize {
    let mut depth = 0;
    let mut closure = false;
    for (at, token) in input.iter().enumerate() {
        let generic = at > 0 && input[at - 1].is("::");
        let starts = at == 0 || input[at - 1].is("move") || input[at - 1].is("=");
        match token.text.as_str() {
            _ if token.kind != Kind::Mark && token.kind != Kind::Word => {}
            "<" if generic || depth > 0 => depth += 1,
            ">" if depth > 0 => depth -= 1,
            ">>" if depth > 0 => depth = i32::max(depth - 2, 0),
            "|" if closure || starts => closure = !closure,
            text if depth == 0 && !closure && ends.contains(&text) => return at,
            _ => {}
        }
    }
    input.len()
}

const OPENS_TYPE: [&str; 8] = [
    "const", "dyn", "extern", "fn", "for", "impl", "mut", "unsafe",
];

fn until_type(input: &[Token]) -> usize {
    let mut depth = 0;
    for (at, token) in input.iter().enumerate() {
        let before = at.checked_sub(1).map(|before| &input[before]);
        let ends = |held: &Token| match held.kind {
            Kind::Word => !OPENS_TYPE.contains(&held.text.as_str()),
            Kind::Group => true,
            _ => held.is(">"),
        };
        match token.text.as_str() {
            _ if depth == 0 && token.kind == Kind::Word && before.is_some_and(ends) => return at,
            _ if token.kind == Kind::Group && token.text == "{" => return at,
            _ if token.kind == Kind::Group || token.kind == Kind::Literal => {}
            "<" => depth += 1,
            ">" => depth -= 1,
            ">>" => depth -= 2,
            "," | ";" | "=>" | "=" | "|" | ":" | ">=" | "as" | "where" if depth == 0 => return at,
            _ => {}
        }
        if depth < 0 {
            return at;
        }
    }
    input.len()
}

/// How many tokens a declaration takes, with its attributes.
fn until_item(input: &[Token]) -> usize {
    let mut at = 0;
    while input.get(at).is_some_and(|token| token.is("#"))
        && input.get(at + 1).is_some_and(|token| token.opens("["))
    {
        at += 2;
    }
    if input.get(at).is_some_and(|token| token.is("pub")) {
        at += 1;
        at += usize::from(input.get(at).is_some_and(|token| token.opens("(")));
    }
    let Some(first) = input.get(at).filter(|token| token.kind == Kind::Word) else {
        return 0;
    };
    let calls = input[at + 1..].iter().find(|token| !token.is("::"));
    if !DECLARES.contains(&first.text.as_str()) && !calls.is_some_and(|token| token.is("!")) {
        return 0;
    }
    let constant = first.is("const")
        && !input.get(at + 1).is_some_and(|next| {
            ["fn", "unsafe", "extern", "async"]
                .iter()
                .any(|word| next.is(word))
        });
    let whole = constant || ["use", "static", "type"].iter().any(|word| first.is(word));
    let ends = |token: &Token| token.is(";") || token.opens("{") && !whole;
    let end = input[at..].iter().position(ends);
    end.map_or(0, |end| at + end + 1)
}

/// How many tokens the inside of an attribute takes.
fn until_meta(input: &[Token]) -> usize {
    let ends = |token: &Token| token.kind == Kind::Group || token.is("=") || token.is(",");
    match input.iter().position(ends) {
        Some(at) if input[at].kind == Kind::Group => at + 1,
        Some(at) if input[at].is("=") => at + 1 + until(&input[at + 1..], &[","]),
        Some(at) => at,
        None => input.len(),
    }
}

fn fragment(kind: &str, input: &[Token]) -> Option<usize> {
    let first = input.first();
    let is = |wanted: Kind| first.is_some_and(|token| token.kind == wanted);
    let length = match kind {
        "ident" => usize::from(is(Kind::Word) && !first?.is("_")),
        "lifetime" => usize::from(is(Kind::Lifetime)),
        "tt" => usize::from(first.is_some()),
        "block" => usize::from(first?.opens("{")),
        "literal" => {
            let signed = usize::from(first?.is("-"));
            let token = input.get(signed)?;
            let known = token.kind == Kind::Literal || token.is("true") || token.is("false");
            if known { signed + 1 } else { 0 }
        }
        "vis" => {
            let given = first.is_some_and(|token| token.is("pub"));
            let inner = given && input.get(1).is_some_and(|token| token.opens("("));
            return Some(usize::from(given) + usize::from(inner));
        }
        "expr" | "expr_2021" => until(input, &[",", ";", "=>"]),
        "ty" | "path" => until_type(input),
        "item" => until_item(input),
        "meta" => until_meta(input),
        "stmt" => until(input, &[";"]),
        "pat" => until(input, &["=>", ",", "=", "if", "in"]),
        "pat_param" => until(input, &["=>", ",", "=", "if", "in", "|"]),
        _ => 0,
    };
    (length > 0).then_some(length)
}

fn matched(pattern: &[Token], input: &[Token], bound: &mut Bound) -> Option<usize> {
    let (mut at, mut taken) = (0, 0);
    while at < pattern.len() {
        let rest = &pattern[at..];
        if let Some(repeat) = repeat(rest) {
            let mut rounds = Vec::new();
            loop {
                let mut from = taken;
                if let Some(mark) = repeat.mark.filter(|_| !rounds.is_empty()) {
                    if !input.get(from).is_some_and(|token| token.is(&mark.text)) {
                        break;
                    }
                    from += 1;
                }
                let mut round = Bound::new();
                let left = input.get(from..)?;
                let Some(length) = matched(repeat.inner, left, &mut round) else {
                    break;
                };
                if length == 0 || left.is_empty() {
                    break;
                }
                taken = from + length;
                rounds.push(round);
                if repeat.count == "?" {
                    break;
                }
            }
            if repeat.count == "+" && rounds.is_empty() {
                return None;
            }
            let mut held = Vec::new();
            names(repeat.inner, &mut held);
            let rounds = Rc::new(rounds);
            for name in held {
                bound.insert(name, Held::Many(Rc::clone(&rounds)));
            }
            at += repeat.length;
            continue;
        }
        if let [dollar, name, colon, kind, ..] = rest
            && dollar.is("$")
            && colon.is(":")
        {
            let ends = rest.get(4).is_some_and(|next| next.is("|"));
            let word = match kind.text.as_str() {
                "pat" if ends => "pat_param",
                word => word,
            };
            let length = fragment(word, &input[taken..])?;
            let mut held = input[taken..taken + length].to_vec();
            if matches!(kind.text.as_str(), "expr" | "expr_2021") && held.len() > 1 {
                held = vec![Token {
                    kind: Kind::Group,
                    text: "(".to_string(),
                    inner: held,
                    apart: true,
                    lines: [0, 0],
                }];
            }
            bound.insert(name.text.clone(), Held::Tokens(Rc::new(held)));
            taken += length;
            at += 4;
            continue;
        }
        let (wanted, given) = (&rest[0], input.get(taken)?);
        if wanted.kind != given.kind || wanted.text != given.text {
            return None;
        }
        if wanted.kind == Kind::Group {
            let length = matched(&wanted.inner, &given.inner, bound)?;
            if length != given.inner.len() {
                return None;
            }
        }
        taken += 1;
        at += 1;
    }
    Some(taken)
}

fn written(body: &[Token], bound: &Bound, renamed: &dyn Fn(&str) -> String) -> Option<Vec<Token>> {
    let mut found = Vec::new();
    let mut at = 0;
    while at < body.len() {
        let rest = &body[at..];
        if let Some(repeat) = repeat(rest) {
            let mut used = Vec::new();
            mentioned(repeat.inner, &mut used);
            let rounds = used.iter().filter_map(|name| match bound.get(name) {
                Some(Held::Many(rounds)) => Some(rounds),
                _ => None,
            });
            let rounds: Vec<&Rc<Vec<Bound>>> = rounds.collect();
            let count = rounds.first()?.len();
            if rounds.iter().any(|round| round.len() != count) {
                return None;
            }
            for turn in 0..count {
                let mut inner = bound.clone();
                for round in &rounds {
                    inner.extend(round[turn].clone());
                }
                if let Some(mark) = repeat.mark.filter(|_| turn > 0) {
                    found.push(mark.clone());
                }
                found.extend(written(repeat.inner, &inner, renamed)?);
            }
            at += repeat.length;
            continue;
        }
        if let [dollar, name, ..] = rest
            && dollar.is("$")
        {
            match bound.get(&name.text) {
                Some(Held::Tokens(held)) => {
                    let mut held = held.to_vec();
                    if let Some(first) = held.first_mut() {
                        first.apart |= dollar.apart;
                    }
                    found.extend(held);
                }
                None if name.is("crate") => {
                    let mut name = name.clone();
                    name.apart = true;
                    found.push(name);
                }
                _ => return None,
            }
            at += 2;
            continue;
        }
        let mut token = rest[0].clone();
        if token.kind == Kind::Group {
            token.inner = written(&token.inner, bound, renamed)?;
        } else if token.kind == Kind::Word {
            let after = at > 0 && (body[at - 1].is(".") || body[at - 1].is("::"));
            let before = rest.get(1).is_some_and(|next| next.is("::"));
            if !after && !before {
                token.text = renamed(&token.text);
            }
        }
        found.push(token);
        at += 1;
    }
    Some(found)
}

fn mentioned(body: &[Token], found: &mut Vec<String>) {
    for (at, token) in body.iter().enumerate() {
        mentioned(&token.inner, found);
        if at > 0 && body[at - 1].is("$") {
            found.push(token.text.clone());
        }
    }
}

/// The words of the language that name nothing.
const WORDS: [&str; 34] = [
    "_", "as", "async", "await", "box", "break", "const", "continue", "crate", "dyn", "else",
    "enum", "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut",
    "pub", "ref", "return", "self", "static", "super", "true", "unsafe", "where", "while",
];

fn words_of(tokens: &[Token], found: &mut HashSet<String>) {
    for (at, token) in tokens.iter().enumerate() {
        if token.opens("[") && at > 0 && tokens[at - 1].is("#") {
            continue;
        }
        words_of(&token.inner, found);
        let small = token
            .text
            .starts_with(|letter: char| letter.is_lowercase() || letter == '_');
        let next = tokens.get(at + 1);
        let used = next.is_some_and(|next| next.is("::") || next.is("!") || next.opens("("));
        let given = at > 0 && tokens[at - 1].is("$");
        let plain = !WORDS.contains(&token.text.as_str());
        if token.kind == Kind::Word && small && plain && !used && !given {
            found.insert(token.text.clone());
        }
    }
}

fn introduced(body: &[Token], found: &mut HashSet<String>) {
    let mut at = 0;
    while at < body.len() {
        let token = &body[at];
        let rest = &body[at + 1..];
        if token.is("let") {
            let ends = |token: &Token| token.is("=") || token.is(";") || token.is(":");
            words_of(
                &rest[..rest.iter().position(ends).unwrap_or(rest.len())],
                found,
            );
        } else if token.is("for") {
            let end = rest.iter().position(|token| token.is("in"));
            words_of(&rest[..end.unwrap_or(0)], found);
        } else if token.is("|") {
            if let Some(end) = rest.iter().position(|token| token.is("|")) {
                words_of(&rest[..end], found);
                at += end + 1;
            }
        } else if token.is("=>") {
            let before = &body[..at];
            let start = before
                .iter()
                .rposition(|token| token.is(",") || token.opens("{"));
            words_of(&before[start.map_or(0, |start| start + 1)..], found);
        }
        introduced(&token.inner, found);
        at += 1;
    }
}

#[derive(Eq, PartialEq)]
struct Rule {
    pattern: Vec<Token>,
    body: Vec<Token>,
}

pub(super) struct Macro {
    name: String,
    at: usize,
    rules: Vec<Rule>,
}

fn on_one_line(tokens: &mut [Token]) {
    for token in tokens {
        token.lines = [0, 0];
        on_one_line(&mut token.inner);
    }
}

fn rules(text: &str) -> Option<Vec<Rule>> {
    let mut held = tokens(text)?;
    on_one_line(&mut held);
    let group = held.last().filter(|token| token.kind == Kind::Group);
    let group = group.or_else(|| held.iter().rev().nth(1))?;
    let mut found = Vec::new();
    let mut rest = group.inner.as_slice();
    while let [pattern, arrow, body, after @ ..] = rest {
        if pattern.kind != Kind::Group || !arrow.is("=>") || body.kind != Kind::Group {
            return None;
        }
        found.push(Rule {
            pattern: pattern.inner.clone(),
            body: body.inner.clone(),
        });
        rest = match after {
            [mark, after @ ..] if mark.is(";") => after,
            after => after,
        };
    }
    rest.is_empty().then_some(found)
}

fn defined(node: Node<'_>, source: &str, found: &mut Vec<Macro>) {
    if node.kind() == "macro_definition" {
        let name = node.child_by_field_name("name");
        let name = name.map(|name| source[name.byte_range()].to_string());
        let rules = rules(&source[node.byte_range()]);
        if let (Some(name), Some(rules)) = (name, rules) {
            found.push(Macro {
                name,
                at: node.start_byte(),
                rules,
            });
        }
        return;
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        defined(child, source, found);
    }
}

pub(super) fn macros(tree: &Tree, source: &str) -> Vec<Macro> {
    let mut found = Vec::new();
    if source.contains("macro_rules!") {
        defined(tree.root_node(), source, &mut found);
    }
    found
}

fn ends_statement(node: Node<'_>) -> bool {
    let mut top = node;
    while let Some(parent) = top.parent() {
        if parent.start_byte() != node.start_byte() || parent.kind() == "expression_statement" {
            break;
        }
        if matches!(parent.kind(), "field_expression" | "try_expression") {
            return false;
        }
        top = parent;
    }
    let holder = top.parent().map_or("", |parent| parent.kind());
    top.kind() != node.kind() && matches!(holder, "block" | "expression_statement")
}

pub(super) struct Expander<'m> {
    pub(super) macros: &'m [Macro],
    pub(super) library: &'m BTreeMap<String, Expands>,
    pub(super) starts: &'m [usize],
    pub(super) round: usize,
    pub(super) named: Named<'m>,
}

impl Expander<'_> {
    fn chosen(&self, name: &str, at: usize) -> Option<&Macro> {
        let named: Vec<&Macro> = self
            .macros
            .iter()
            .filter(|held| held.name == name)
            .collect();
        let file = |at: usize| self.starts.partition_point(|start| *start <= at);
        let before = named.iter().rev();
        let mut before = before.filter(|held| held.at < at && file(held.at) == file(at));
        match (before.next(), named.as_slice()) {
            (Some(near), _) => Some(*near),
            (None, [first, rest @ ..]) => {
                let is_same = |held: &&Macro| held.rules == first.rules;
                rest.iter().all(is_same).then_some(*first)
            }
            _ => None,
        }
    }

    /// The rules of a macro of another crate, which the call or an import names.
    fn of_library(&self, path: &str, name: &str, source: &str) -> Option<Vec<Rule>> {
        let held = self.library.get(name)?;
        if self.macros.iter().any(|own| own.name == name) {
            return None;
        }
        let of_crate = |path: &str| {
            let first = path.trim_start_matches("::").split("::").next();
            held.crates
                .iter()
                .any(|known| first == Some(known.as_str()))
        };
        let split = |letter: char| !letter.is_alphanumeric() && letter != '_';
        let imported = || {
            source.match_indices("use ").any(|(at, word)| {
                let line = source[..at].rfind('\n').map_or(0, |end| end + 1);
                let rest = &source[at + word.len()..];
                let whole = rest.split(';').next().unwrap_or("");
                ["", "pub"].contains(&source[line..at].trim())
                    && of_crate(whole.trim())
                    && whole.split(split).any(|word| word == name)
            })
        };
        let known = if path.contains("::") {
            of_crate(path)
        } else {
            imported()
        };
        known.then(|| rules(&held.rules)).flatten()
    }

    pub(super) fn expanded(&self, node: Node<'_>, source: &str) -> Option<String> {
        let path = node.child_by_field_name("macro")?;
        let name = source[path.byte_range()].rsplit("::").next()?.trim();
        let library = self.of_library(&source[path.byte_range()], name, source);
        let own = self.chosen(name, node.start_byte()).map(|own| &own.rules);
        let found = own.or(library.as_ref())?;
        let input = tokens(&source[path.end_byte()..node.end_byte()])?;
        let input = &input.iter().find(|token| token.kind == Kind::Group)?.inner;
        let (rule, bound) = found.iter().find_map(|rule| {
            let mut bound = Bound::new();
            let length = matched(&rule.pattern, input, &mut bound)?;
            (length == input.len()).then_some((rule, bound))
        })?;
        let mut own = HashSet::new();
        introduced(&rule.body, &mut own);
        let mark = format!("_m{}_{}", self.round, node.start_byte());
        let renamed = |word: &str| {
            if own.contains(word) {
                format!("{word}{mark}")
            } else {
                word.to_string()
            }
        };
        let written = written(&rule.body, &bound, &renamed)?;
        let lines = newlines(&source[node.byte_range()]);
        let mut text = String::new();
        write(&written, true, &mut text);
        if newlines(&text) > lines {
            text.clear();
            write(&written, false, &mut text);
        }
        let kept = newlines(&text);
        if source.len() + text.len() > LARGEST.max(source.len() * 4) || kept > lines {
            return None;
        }
        let parent = node.parent().map_or("", |parent| parent.kind());
        let whole = matches!(
            parent,
            "source_file" | "declaration_list" | "block" | "expression_statement"
        ) || parent.contains("type")
            || parent.contains("pattern");
        let after = "\n".repeat(lines - kept);
        if source[..node.end_byte()].ends_with('}') && ends_statement(node) {
            return Some(format!("{text}{after};"));
        }
        Some(if whole {
            format!("{text}{after}")
        } else {
            format!("({text}{after})")
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{
        tokens,
        write,
    };

    #[test]
    fn the_tokens_of_a_text_give_the_text_back() {
        for text in [
            "a::<b>(c, 'd', \"e\\\"\", b'\\'', r#\"f\"g\"#, 'h, 1.5e-3, 0xff_u8, 1..2, x.0)",
            "let r#type = |a, b| { a <<= 1; [b; 3] };",
            "1.max(2) + 3. - x.0.1",
        ] {
            let mut written = String::new();
            write(&tokens(text).expect("tokens"), false, &mut written);
            assert_eq!(written.replace(' ', ""), text.replace(' ', ""));
        }
    }
}
