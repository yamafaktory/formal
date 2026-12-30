//! How formal reads a text in quotes, and how it writes it in Lean.

use std::fmt::Write;

use tree_sitter::Node;

use super::{
    closures::Taken,
    helpers::{
        compares,
        defined,
        key_of,
    },
    lean::holds_refused,
    order::ORDER,
    outside::WITH,
    syntax::Form,
    translate::{
        Outcome,
        Translator,
        Value,
        WRITTEN,
        refusal,
        wrote,
    },
    types::{
        Type,
        Units,
    },
};

#[derive(Clone, Copy)]
enum Unit {
    Char(char),
    Byte(u8),
}

pub(super) struct Written {
    units: Vec<Unit>,
    bytes: bool,
}

fn inner(source: &str) -> Option<(&str, bool, bool)> {
    let start = source.find(['"', '\'', '`'])?;
    let mark = source[start..].chars().next()?;
    let prefix = source[..start].to_ascii_lowercase();
    let fence = prefix.trim_start_matches(|letter: char| letter.is_alphabetic());
    let bytes = prefix.starts_with('b');
    let kind = prefix.trim_end_matches('#').trim_start_matches('b');
    if !matches!(kind, "" | "r" | "u") {
        return None;
    }
    let raw = kind == "r" || mark == '`';
    let rest = &source[start..];
    let triple = mark.to_string().repeat(3);
    let quote = if fence.is_empty() && rest.len() >= 6 && rest.starts_with(&triple) {
        3
    } else {
        1
    };
    let text = rest.get(quote..)?.strip_suffix(fence)?;
    let text = text.get(..text.len().checked_sub(quote)?)?;
    Some((text, raw, bytes))
}

fn digits(
    letters: &mut std::iter::Peekable<std::str::Chars<'_>>,
    radix: u32,
    most: usize,
) -> (u32, usize) {
    let (mut value, mut count) = (0, 0);
    while count < most
        && let Some(digit) = letters.peek().and_then(|letter| letter.to_digit(radix))
    {
        value = value * radix + digit;
        count += 1;
        letters.next();
    }
    (value, count)
}

impl Written {
    fn read(source: &str, octal: bool, units: Units) -> Option<Self> {
        let (text, raw, bytes) = inner(source)?;
        let text = text.replace("\r\n", "\n");
        if text.contains('\r') {
            return None;
        }
        let mut found = Vec::new();
        let mut letters = text.chars().peekable();
        while let Some(letter) = letters.next() {
            if letter != '\\' || raw {
                found.push(Unit::Char(letter));
                continue;
            }
            let next = letters.next()?;
            let numbered = |value: u32| match units {
                Units::Bytes => u8::try_from(value).ok().map(Unit::Byte),
                Units::Characters => char::from_u32(value).map(Unit::Char),
            };
            found.push(match next {
                'n' => Unit::Char('\n'),
                't' => Unit::Char('\t'),
                'r' => Unit::Char('\r'),
                '\\' | '\'' | '"' => Unit::Char(next),
                '0' if !octal => Unit::Char('\0'),
                'a' if octal => Unit::Char('\u{7}'),
                'b' if octal => Unit::Char('\u{8}'),
                'f' if octal => Unit::Char('\u{c}'),
                'v' if octal => Unit::Char('\u{b}'),
                '0'..='7' => {
                    let (rest, count) = digits(&mut letters, 8, 2);
                    numbered(next.to_digit(8)? * 8u32.pow(u32::try_from(count).ok()?) + rest)?
                }
                'x' => match digits(&mut letters, 16, 2) {
                    (value, 2) => numbered(value)?,
                    _ => return None,
                },
                'u' if letters.next_if_eq(&'{').is_some() => {
                    let (value, _) = digits(&mut letters, 16, 6);
                    letters.next_if_eq(&'}')?;
                    Unit::Char(char::from_u32(value)?)
                }
                'u' | 'U' => {
                    let length = if next == 'u' { 4 } else { 8 };
                    match digits(&mut letters, 16, length) {
                        (value, count) if count == length => Unit::Char(char::from_u32(value)?),
                        _ => return None,
                    }
                }
                '\n' => {
                    while !octal && letters.next_if(char::is_ascii_whitespace).is_some() {}
                    continue;
                }
                _ => return None,
            });
        }
        Some(Self {
            units: found,
            bytes,
        })
    }

    fn bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        for unit in &self.units {
            match unit {
                Unit::Byte(byte) => bytes.push(*byte),
                Unit::Char(letter) => {
                    bytes.extend_from_slice(letter.encode_utf8(&mut [0; 4]).as_bytes());
                }
            }
        }
        bytes
    }

    fn numbered(&self) -> Option<Value> {
        let units = self.units.iter().map(|unit| match unit {
            Unit::Char(letter) => u8::try_from(*letter).ok(),
            Unit::Byte(byte) => Some(*byte),
        });
        let numbers: Option<Vec<String>> = units.map(|unit| Some(unit?.to_string())).collect();
        Some(Value {
            text: format!("[{}]", numbers?.join(", ")),
            ty: Type::Array(Box::new(Type::Int("u8")), self.units.len()),
        })
    }

    fn letters(&self) -> String {
        self.units
            .iter()
            .map(|unit| match unit {
                Unit::Char(letter) => *letter,
                Unit::Byte(byte) => char::from(*byte),
            })
            .collect()
    }
}

fn quoted(text: &str) -> String {
    let mut quoted = String::from("\"");
    for letter in text.chars() {
        match letter {
            '"' | '\\' => quoted.extend(['\\', letter]),
            '\n' => quoted.push_str("\\n"),
            '\t' => quoted.push_str("\\t"),
            letter if letter.is_control() => {
                let _ = write!(quoted, "\\u{:04x}", u32::from(letter));
            }
            letter => quoted.push(letter),
        }
    }
    quoted.push('"');
    quoted
}

pub(super) fn of_bytes(bytes: &[u8]) -> String {
    match std::str::from_utf8(bytes) {
        Ok("") => "([] : List Int)".to_string(),
        Ok(text) if text.is_ascii() && !holds_refused(text) => {
            format!("(Lang.ascii {})", quoted(text))
        }
        _ => {
            let bytes: Vec<String> = bytes.iter().map(ToString::to_string).collect();
            format!("([{}] : List Int)", bytes.join(", "))
        }
    }
}

pub(super) fn of_letter(letter: char) -> String {
    match letter {
        '\'' => "'\\''".to_string(),
        '"' => "'\"'".to_string(),
        letter => quoted(&letter.to_string()).replace('"', "'"),
    }
}

pub(super) fn of_letters(text: &str) -> String {
    if text.is_empty() {
        "([] : List Char)".to_string()
    } else if text.len() > 200 && text.trim_end_matches('\n').contains('\n') && holds_refused(text)
    {
        let lines: Vec<String> = text.split_inclusive('\n').map(of_letters).collect();
        format!("({})", lines.join(" ++ "))
    } else if holds_refused(text) {
        let letters: Vec<String> = text.chars().map(of_letter).collect();
        format!("([{}] : List Char)", letters.join(", "))
    } else {
        format!("({}.toList)", quoted(text))
    }
}

const ROOMY: [&str; 8] = [
    "String::with_capacity",
    "Vec::with_capacity",
    "list.repeat",
    "list.reserve",
    "list.reserve_exact",
    "list.resize",
    "text.reserve",
    "text.reserve_exact",
];

impl<'t> Translator<'_, 't> {
    pub(super) fn units(&self) -> Units {
        if self.language.setting("text") == Some("bytes") {
            Units::Bytes
        } else {
            Units::Characters
        }
    }

    fn written_text(&self, node: Node<'t>) -> Outcome<Written> {
        let octal = self.language.setting("escapes") == Some("octal");
        Written::read(self.syntax.text(node), octal, self.units())
            .ok_or_else(|| refusal(node, "formal cannot read this text"))
    }

    pub(super) fn plain_letters(&self, node: Node<'t>) -> Outcome<Option<String>> {
        let written = self.written_text(node)?;
        Ok((!written.bytes).then(|| written.letters()))
    }

    pub(super) fn text(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let parts: Vec<Node<'t>> = form.all("item").collect();
        let parts = if parts.is_empty() { vec![node] } else { parts };
        let mut bytes = Vec::new();
        let mut letters = String::new();
        for part in parts {
            let written = self.written_text(part)?;
            if written.bytes {
                if self.checked() {
                    return written.numbered().ok_or_else(|| self.unknown(node));
                }
                return Err(refusal(
                    part,
                    "formal does not translate a text of bytes yet",
                ));
            }
            bytes.extend(written.bytes());
            letters += &written.letters();
        }
        let text = match self.units() {
            Units::Bytes => of_bytes(&bytes),
            Units::Characters => of_letters(&letters),
        };
        if !self.texts.contains(&text) {
            self.texts.push(text.clone());
        }
        Ok(Value {
            text,
            ty: Type::Text(self.units()),
        })
    }

    pub(super) fn character(&mut self, node: Node<'t>) -> Outcome<Value> {
        let written = self.written_text(node)?;
        let [unit] = written.units.as_slice() else {
            return Err(self.unknown(node));
        };
        let number = match unit {
            Unit::Char(letter) => u32::from(*letter),
            Unit::Byte(byte) => u32::from(*byte),
        };
        if self.units() == Units::Bytes || written.bytes {
            self.read.push(i128::from(number));
            let ty = if written.bytes {
                Type::Int("u8")
            } else {
                self.types.number()
            };
            return Ok(Value {
                text: number.to_string(),
                ty,
            });
        }
        let letter = char::from_u32(number).ok_or_else(|| self.unknown(node))?;
        Ok(Value {
            text: of_letter(letter),
            ty: Type::Char,
        })
    }

    pub(super) fn length(&mut self, node: Node<'t>, value: &Value) -> Outcome<Value> {
        if let Some(length) = self.of_range(node, value, "len", &[])? {
            return Ok(length);
        }
        if matches!(self.types.head(&value.ty), Type::Shape(_))
            && let Some(held) = self.dereferenced(node, value)?
        {
            return self.length(node, &held);
        }
        let text = match self.types.head(&value.ty) {
            Type::Text(Units::Characters) if self.language.setting("size") == Some("bytes") => {
                format!("(Int.ofNat (Lang.size {}))", value.text)
            }
            Type::Text(_) | Type::Set(..) | Type::Map(..) => {
                format!("(Int.ofNat (List.length {}))", value.text)
            }
            _ => {
                let item = self.types.open();
                self.same(node, &value.ty, &Type::List(Box::new(item)))?;
                format!("(Int.ofNat (List.length {}))", value.text)
            }
        };
        let ty = Type::Int(self.language.setting("length").unwrap_or(self.integer));
        Ok(Value { text, ty })
    }

    pub(super) fn part_of(&mut self, range: Node<'t>, whole: Value) -> Outcome<Value> {
        let form = self.syntax.form(range).ok_or_else(|| self.unknown(range))?;
        self.builtin(range, form)?;
        let whole = self.held(whole);
        let nodes: Vec<Node<'t>> = form.all("from").chain(form.all("to")).collect();
        let mut values = self.values(&nodes)?.into_iter();
        for value in values.as_slice() {
            self.same(range, &value.ty, &Type::Int("usize"))?;
        }
        let low = form.part("from").and_then(|_| values.next());
        let high = match values.next() {
            Some(high) => Self::ended(form, high.text),
            None => self.length(range, &whole)?.text,
        };
        let low = low.map_or_else(|| "0".to_string(), |low| low.text);
        let text = matches!(self.types.head(&whole.ty), Type::Text(_));
        let helper = if text { "cutText" } else { "cut" };
        Ok(Value {
            text: format!("(Lang.{helper} {} {low} {high})", whole.text),
            ty: Type::Option(Box::new(whole.ty)),
        })
    }

    /// The answer of a method that takes the range `range`.
    pub(super) fn in_range(
        &mut self,
        range: Node<'t>,
        method: (&str, &str),
        whole: &Value,
    ) -> Outcome<Option<Value>> {
        let form = self.syntax.form(range);
        let Some(form) = form.filter(|form| form.kind == "range") else {
            return Ok(None);
        };
        match method {
            ("list" | "text", "get") => self.part_of(range, whole.clone()).map(Some),
            ("map" | "set", "range") => self.entries_within(range, form, whole).map(Some),
            _ => Ok(None),
        }
    }

    /// The entries of the map or the set `whole` whose keys are in a range. It stops, as Rust does, when
    /// the range ends before it starts.
    pub(super) fn entries_within(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        whole: &Value,
    ) -> Outcome<Value> {
        let (key, item, of) = match self.types.head(&whole.ty) {
            Type::Map(key, held, true) => {
                let item = Type::Tuple(vec![(*key).clone(), *held]);
                (*key, item, "(·.1)")
            }
            Type::Set(item, true) => ((*item).clone(), *item, "id"),
            _ => return Err(self.unknown(node)),
        };
        let nodes: Vec<Node<'t>> = form.all("from").chain(form.all("to")).collect();
        let values = self.values(&nodes)?;
        for value in &values {
            self.same(node, &value.ty, &key)?;
        }
        let mut ends = values.iter().map(|value| format!("(some {})", value.text));
        let mut end = |part: &str| {
            let end = form.part(part).and_then(|_| ends.next());
            end.unwrap_or_else(|| "none".to_string())
        };
        let (low, high) = (end("from"), end("to"));
        let last = form.setting("last") == Some("in");
        let action = format!(
            "(Lang.entriesWithin {of} {} {low} {high} {last})",
            whole.text
        );
        Ok(self.bind(&action, Type::List(Box::new(item))))
    }

    /// The end of a slice, past its last item.
    pub(super) fn ended(form: &Form<'t>, high: String) -> String {
        if form.setting("last") == Some("in") {
            return format!("({high} + 1)");
        }
        high
    }

    pub(super) fn slice(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let from = form.part("value").ok_or_else(|| self.unknown(node))?;
        let ends: Vec<Node<'t>> = form.all("from").chain(form.all("to")).collect();
        let nodes: Vec<Node<'t>> = std::iter::once(from).chain(ends).collect();
        let mut values = self.values(&nodes)?.into_iter();
        let whole = values.next().ok_or_else(|| self.unknown(node))?;
        let whole = self.held(whole);
        let low = form.part("from").and_then(|_| values.next());
        let high = form.part("to").and_then(|_| values.next());
        for end in [&low, &high].into_iter().flatten() {
            self.indexes(node, end)?;
        }
        let ends = [low.as_ref(), high.as_ref()];
        if let Some(part) = self.outside_slice(node, form, &whole, ends)? {
            return Ok(part);
        }
        let head = self.types.head(&whole.ty);
        let list = matches!(head, Type::List(_));
        if !list && !matches!(head, Type::Text(_)) {
            return Err(self.unknown(node));
        }
        if list && high.is_some() && self.pointers() {
            return Err(refusal(
                node,
                "the end of this slice can reach items past its length, and formal does not model them",
            ));
        }
        let low = low.map_or_else(|| "0".to_string(), |low| low.text);
        let high = match high {
            Some(high) => Self::ended(form, high.text),
            None => self.length(node, &whole)?.text,
        };
        let text = &whole.text;
        if self.language.setting("index") == Some("end") {
            let text = format!("(Lang.between {text} {low} {high})");
            return Ok(Value { text, ty: whole.ty });
        }
        let bytes = self.language.setting("size") == Some("bytes");
        let helper = if bytes && !list { "cutText" } else { "cut" };
        Ok(self.bind(&format!("(Lang.{helper} {text} {low} {high})"), whole.ty))
    }

    pub(super) fn letters(&mut self, value: &Value) -> Option<Value> {
        let Type::Text(units) = self.types.head(&value.ty) else {
            return None;
        };
        Some(match units {
            Units::Bytes => Value {
                text: format!("((Lang.runes {}).map (·.2))", value.text),
                ty: Type::List(Box::new(Type::Int("i32"))),
            },
            Units::Characters => Value {
                text: format!("({}.map fun c => [c])", value.text),
                ty: Type::List(Box::new(Type::Text(units))),
            },
        })
    }

    pub(super) fn among(&mut self, node: Node<'t>, item: &Value, held: &Value) -> Outcome<Value> {
        let text = match self.types.head(&held.ty) {
            Type::Text(_) => {
                self.same(node, &item.ty, &held.ty)?;
                format!("(Lang.holds {} {})", held.text, item.text)
            }
            Type::List(inner) => {
                self.same(node, &item.ty, &inner)?;
                self.equal(node, &item.ty)?;
                format!("({}.contains {})", held.text, item.text)
            }
            Type::Tuple(parts) => {
                let mut tests = Vec::new();
                for (at, part) in parts.iter().enumerate() {
                    self.same(node, &item.ty, part)?;
                    let part = super::types::projection(&held.text, at, parts.len());
                    tests.push(format!("({} == {part})", item.text));
                }
                self.equal(node, &item.ty)?;
                format!("({})", tests.join(" || "))
            }
            _ => return Err(self.unknown(node)),
        };
        Ok(Value {
            text,
            ty: Type::Bool,
        })
    }

    pub(super) fn joined(
        &mut self,
        node: Node<'t>,
        operator: &str,
        left: &Value,
        right: &Value,
    ) -> Outcome<Option<Value>> {
        if matches!(operator, "in" | "outside") {
            let mut held = self.among(node, left, right)?;
            if operator == "outside" {
                held.text = format!("(!{})", held.text);
            }
            return Ok(Some(held));
        }
        if operator == "append" {
            let list = Type::List(Box::new(right.ty.clone()));
            let ty = match self.types.head(&left.ty) {
                Type::Text(Units::Characters) => {
                    self.same(node, &right.ty, &Type::Char)?;
                    left.ty.clone()
                }
                _ => list,
            };
            self.same(node, &left.ty, &ty)?;
            let text = format!("({} ++ [{}])", left.text, right.text);
            return Ok(Some(Value { text, ty }));
        }
        self.same(node, &left.ty, &right.ty)?;
        if matches!(operator, "is" | "isNot") {
            let (("none", tested) | (tested, "none")) = (left.text.as_str(), right.text.as_str())
            else {
                return Err(refusal(node, "formal compares with `is` only for None"));
            };
            let test = if operator == "is" { "isNone" } else { "isSome" };
            return Ok(Some(Value {
                text: format!("(Option.{test} {tested})"),
                ty: Type::Bool,
            }));
        }
        let head = self.types.head(&left.ty);
        if operator == "add" && matches!(head, Type::Text(_) | Type::List(_)) {
            return Ok(Some(Value {
                text: format!("({} ++ {})", left.text, right.text),
                ty: left.ty.clone(),
            }));
        }
        Ok(None)
    }

    pub(super) fn outer(&self, node: Node<'t>) -> Option<&'t str> {
        let form = self.syntax.form(node)?;
        let (from, name) = (form.part("value")?, form.part("name")?);
        let from = self.syntax.text(from);
        if form.kind != "get" || self.find(from).is_some() || self.frame.locals.contains(&from) {
            return None;
        }
        let key = format!("{}.{}", self.imported(node, from)?, self.syntax.text(name));
        self.syntax.language.constants.get(&key).map(String::as_str)
    }

    pub(super) fn list(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let items: Vec<Node<'t>> = form.all("item").collect();
        let values = self.values(&items)?;
        let item = self.types.open();
        for value in &values {
            self.same(node, &value.ty, &item)?;
        }
        let ty = Type::List(Box::new(item));
        if let Some(held) = form.part("type") {
            let held = self.ty(held)?;
            self.same(node, &ty, &held)?;
        }
        let settled = form
            .part("times")
            .is_none_or(|times| self.settled_size(times));
        if let Some(times) = form.part("times").filter(|_| !settled && !self.reach.open) {
            return Err(refusal(
                times,
                "formal needs a size here that is a number or comes from a length",
            ));
        }
        let text = if let Some(times) = form.part("times") {
            self.copied(node, &values[0].ty)?;
            let times = self.value(times)?;
            if self.checked() {
                self.same(node, &times.ty, &Type::Int("usize"))?;
            }
            self.integer(node, &times)?;
            if !settled {
                self.asks_room(node, &times)?;
            }
            format!(
                "(List.replicate (Int.toNat {}) {})",
                times.text, values[0].text
            )
        } else {
            let texts: Vec<&str> = values.iter().map(|value| value.text.as_str()).collect();
            format!("[{}]", texts.join(", "))
        };
        Ok(Value { text, ty })
    }

    /// Asks whether the memory has room for `size` items. The program stops when it has none, and
    /// nothing tells the size where that happens.
    fn asks_room(&mut self, node: Node<'t>, size: &Value) -> Outcome<()> {
        let whole = format!("memory{WITH}room for so many items");
        let size = std::slice::from_ref(size);
        self.asked(node, whole, size, Some(Type::Unit), true)?;
        Ok(())
    }

    pub(super) fn one_of(
        &mut self,
        node: Node<'t>,
        left: Node<'t>,
        right: Node<'t>,
    ) -> Outcome<Option<Value>> {
        let form = self.syntax.form(self.syntax.plain(right));
        let Some(form) = form.filter(|form| matches!(form.kind, "tuple" | "list")) else {
            return Ok(None);
        };
        let nodes: Vec<Node<'t>> = std::iter::once(left).chain(form.all("item")).collect();
        if nodes.len() == 1 || form.part("times").is_some() {
            return Ok(None);
        }
        let mut values = self.values(&nodes)?.into_iter();
        let item = values.next().ok_or_else(|| self.unknown(node))?;
        let item = self.held(item);
        let mut tests = Vec::new();
        for value in values {
            tests.push(self.operate(node, "equal", "none", &item, &value)?.text);
        }
        Ok(Some(Value {
            text: format!("({})", tests.join(" || ")),
            ty: Type::Bool,
        }))
    }

    pub(super) fn imported(&self, node: Node<'t>, name: &str) -> Option<&'t str> {
        let own = self.syntax.part(node);
        let mut found = self.syntax.named("imports", name).into_iter();
        let found = found.find(|held| self.syntax.part(*held) == own)?;
        let path = self.syntax.form(found)?.part("path")?;
        Some(self.syntax.text(path).trim_matches('"'))
    }

    pub(super) fn library(
        &mut self,
        node: Node<'t>,
        key: &str,
        values: &[Value],
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        let Some(entries) = self.syntax.language.library.get(key) else {
            return Ok(None);
        };
        self.has_room(node, key, values, arguments)?;
        self.applied(node, key, entries, values, arguments)
            .map(Some)
    }

    /// Asks whether the memory holds what the call `key` needs, unless its size is settled.
    pub(super) fn has_room(
        &mut self,
        node: Node<'t>,
        key: &str,
        values: &[Value],
        arguments: &[Node<'t>],
    ) -> Outcome<()> {
        let Some(size) = arguments.first() else {
            return Ok(());
        };
        if !ROOMY.contains(&key) || !self.checked() || self.settled_size(*size) {
            return Ok(());
        }
        let asked = values.get(values.len() - arguments.len());
        let asked = asked.filter(|_| self.reach.open).ok_or_else(|| {
            refusal(
                node,
                "formal needs a size here that is a number or comes from a length",
            )
        })?;
        self.asks_room(node, asked)
    }

    fn compared(&mut self, node: Node<'t>, helper: &str, item: &[Type]) -> Outcome<()> {
        let held = if compares(helper) { item } else { &[] };
        held.iter().try_for_each(|ty| self.equal(node, ty))?;
        match key_of(helper) {
            Some(at) => self.key(node, &item[at], true),
            None => Ok(()),
        }
    }

    fn copied_by(&self, node: Node<'t>, key: &str, values: &[Value]) -> Outcome<()> {
        if !key.rsplit('.').next().is_some_and(Self::is_cloning) {
            return Ok(());
        }
        values
            .iter()
            .try_for_each(|value| self.copied(node, &value.ty))
    }

    pub(super) fn applied(
        &mut self,
        node: Node<'t>,
        key: &str,
        entries: &[String],
        values: &[Value],
        arguments: &[Node<'t>],
    ) -> Outcome<Value> {
        self.copied_by(node, key, values)?;
        let skipped = values.len() - arguments.len();
        let closures: Vec<Option<Node<'t>>> = (0..values.len())
            .map(|at| Some(arguments[at.checked_sub(skipped)?]))
            .map(|node| node.filter(|node| self.is_closure(*node)))
            .collect();
        let mut first = None;
        for (at, entry) in entries.iter().enumerate() {
            let before = (at + 1 < entries.len()).then(|| self.clone());
            match (self.by_entry((node, key), entry, values, &closures), before) {
                (Ok(Some(value)), _) => return Ok(value),
                (Ok(None), _) => {}
                (Err(why), Some(before)) => {
                    self.back_to(before);
                    first.get_or_insert(why);
                }
                (Err(why), None) => return Err(first.unwrap_or(why)),
            }
        }
        Err(first.unwrap_or_else(|| {
            refusal(
                node,
                &format!("formal does not know `{key}` with these arguments"),
            )
        }))
    }

    /// What one entry of the table gives, or nothing when it takes other values.
    fn by_entry(
        &mut self,
        (node, key): (Node<'t>, &str),
        entry: &str,
        values: &[Value],
        closures: &[Option<Node<'t>>],
    ) -> Outcome<Option<Value>> {
        let (call, gives, stops) = match entry.split_once(" -> ") {
            Some((call, gives)) => (call, gives, false),
            None => match entry.split_once(" <- ") {
                Some((call, gives)) => (call, gives, true),
                None => return Err(self.unknown(node)),
            },
        };
        let open = call.ends_with(" ...");
        let mut words = call.trim_end_matches(" ...").split(' ');
        let helper = words.next().unwrap_or_default();
        let item = std::array::from_fn(|_| self.types.open());
        let words: Vec<&str> = words.collect();
        if entry.contains("signed")
            && let Some(own) = values.first()
        {
            self.same(node, &own.ty, &item[0])?;
        }
        let mut takes = Vec::new();
        for word in &words {
            takes.push(self.taken(word, &item).ok_or_else(|| self.unknown(node))?);
        }
        if takes.len() > values.len()
            || (takes.len() < values.len() && !open)
            || !takes
                .iter()
                .zip(values)
                .zip(closures)
                .all(|((ty, value), closure)| match ty {
                    Taken::Value(ty) => closure.is_none() && self.alike(ty, &value.ty),
                    Taken::Closure(..) => closure.is_some() || self.is_test(key, ty, value),
                })
        {
            return Ok(None);
        }
        for (ty, value) in takes.iter().zip(values) {
            if let Taken::Value(ty) = ty {
                self.same(node, &value.ty, ty)?;
            }
        }
        for value in values {
            if let Type::Set(key, order) | Type::Map(key, _, order) = self.types.head(&value.ty) {
                self.key(node, &key, order)?;
            }
        }
        let values = self.tests_in(values, &takes, closures);
        let (values, stopping) = self.filled_in(node, key, &values, &takes, closures)?;
        self.compared(node, helper, &item)?;
        let ty = self.word(gives, &item).ok_or_else(|| self.unknown(node))?;
        let texts: Vec<String> = call
            .split(' ')
            .skip(1)
            .zip(&values)
            .map(|(word, value)| match word {
                "code" => format!("(Lang.code {})", value.text),
                _ if word.ends_with(">order") => {
                    format!(
                        "(fun o => ({ORDER}.isLess o)) (fun o => ({ORDER}.isGreater o)) {}",
                        value.text
                    )
                }
                _ => value.text.clone(),
            })
            .collect();
        let limited = self.limited(node, helper, values.first())?;
        let helper = limited.as_str();
        let text = match helper {
            "raised" => {
                self.texts.retain(|text| !texts.contains(text));
                return Ok(Some(self.raised()));
            }
            "same" => texts.join(" "),
            "wrote" => WRITTEN.to_string(),
            "empty" => "[]".to_string(),
            _ if stopping && !defined(&format!("{helper}OrStop")) => {
                return Err(refusal(
                    node,
                    "formal cannot tell when this function in place would stop the program",
                ));
            }
            _ if stopping => format!("(Lang.{helper}OrStop {})", texts.join(" ")),
            _ if helper.contains('.') => format!("({helper} {})", texts.join(" ")),
            _ => format!("(Lang.{helper} {})", texts.join(" ")),
        };
        Ok(Some(if stops || stopping {
            self.bind(&text, ty)
        } else {
            Value { text, ty }
        }))
    }

    fn limited(&self, node: Node<'t>, helper: &str, own: Option<&Value>) -> Outcome<String> {
        let mut words = helper.split('@');
        let mut text = words.next().unwrap_or_default().to_string();
        for word in words {
            let width = match own.map(|own| self.types.head(&own.ty)) {
                Some(Type::Int(name)) => super::types::width_of(name),
                _ => None,
            };
            let width = width.ok_or_else(|| self.unknown(node))?;
            text = match word {
                "low" => format!("{text} {}", width.low()),
                "high" => format!("{text} {}", width.high()),
                _ => format!("{text} {}", width.bits),
            };
        }
        Ok(text)
    }

    fn is_test(&self, key: &str, wanted: &Taken, value: &Value) -> bool {
        let Taken::Closure(takes, Type::Bool) = wanted else {
            return false;
        };
        let letter = matches!(takes.as_slice(), [Type::Char]);
        letter && key.starts_with("text.") && self.letters_of(value).is_some()
    }

    fn tests_in(
        &mut self,
        values: &[Value],
        takes: &[Taken],
        closures: &[Option<Node<'t>>],
    ) -> Vec<Value> {
        let held = values.iter().zip(takes).zip(closures);
        held.map(|((value, ty), closure)| match ty {
            Taken::Closure(..) if closure.is_none() => self.test_of(value),
            _ => value.clone(),
        })
        .collect()
    }

    fn letters_of(&self, value: &Value) -> Option<bool> {
        match self.types.head(&value.ty) {
            Type::Char => Some(false),
            Type::List(item) => (self.types.head(&item) == Type::Char).then_some(true),
            _ => None,
        }
    }

    fn test_of(&mut self, value: &Value) -> Value {
        let name = self.fresh();
        let text = if self.letters_of(value) == Some(true) {
            format!(
                "(fun ({name} : Char) => (List.contains {} {name}))",
                value.text
            )
        } else {
            format!("(fun ({name} : Char) => ({} == {name}))", value.text)
        };
        Value {
            text,
            ty: value.ty.clone(),
        }
    }

    fn taken(&mut self, word: &str, item: &[Type; 3]) -> Option<Taken> {
        let Some((takes, gives)) = word.rsplit_once('>') else {
            return Some(Taken::Value(self.word(word, item)?));
        };
        let takes = takes.split(',').filter(|word| !word.is_empty());
        let takes: Option<Vec<Type>> = takes.map(|word| self.word(word, item)).collect();
        Some(Taken::Closure(takes?, self.word(gives, item)?))
    }

    fn word(&mut self, word: &str, item: &[Type; 3]) -> Option<Type> {
        if let Some((good, bad)) = word.split_once('~') {
            let (good, bad) = (self.word(good, item)?, self.word(bad, item)?);
            return Some(Type::Result(Box::new(good), Box::new(bad)));
        }
        if let Some(inner) = word.strip_suffix('?') {
            return Some(Type::Option(Box::new(self.word(inner, item)?)));
        }
        if let Some(inner) = word.strip_prefix('(') {
            let inner = inner.strip_suffix(')')?.split(',');
            let parts: Option<Vec<Type>> = inner.map(|word| self.word(word, item)).collect();
            return Some(Type::Tuple(parts?));
        }
        Some(match word {
            "text" => Type::Text(self.units()),
            "char" | "code" => Type::Char,
            "bool" => Type::Bool,
            "fault" => self.fault(),
            "wrote" => wrote(),
            "Utf8Error" => Type::Opaque("Utf8Error"),
            "FromUtf8Error" => Type::Opaque("FromUtf8Error"),
            "item" => item[0].clone(),
            "other" => item[1].clone(),
            "third" => item[2].clone(),
            "set" => Type::Set(Box::new(item[0].clone()), true),
            "hashset" => Type::Set(Box::new(item[0].clone()), false),
            "map" => Type::Map(Box::new(item[0].clone()), Box::new(item[1].clone()), true),
            "hashmap" => Type::Map(Box::new(item[0].clone()), Box::new(item[1].clone()), false),
            "result" => Type::Result(Box::new(item[0].clone()), Box::new(item[1].clone())),
            "number" => self.types.number(),
            "amount" => {
                let number = self.types.number();
                if !self.types.unify(&item[0], &number) {
                    return None;
                }
                item[0].clone()
            }
            "list" => Type::List(Box::new(item[0].clone())),
            "others" => Type::List(Box::new(item[1].clone())),
            "lists" => Type::List(Box::new(Type::List(Box::new(item[0].clone())))),
            "options" => Type::List(Box::new(Type::Option(Box::new(item[0].clone())))),
            "spots" => Type::List(Box::new(Type::Tuple(vec![
                Type::Int("usize"),
                Type::Text(self.units()),
            ]))),
            "texts" => Type::List(Box::new(Type::Text(self.units()))),
            "bad" => Type::Result(Box::new(item[1].clone()), Box::new(item[0].clone())),
            "numbered" => Type::List(Box::new(Type::Tuple(vec![
                Type::Int(self.language.setting("length").unwrap_or(self.integer)),
                item[0].clone(),
            ]))),
            "placed" => Type::List(Box::new(Type::Tuple(vec![Type::Int("usize"), Type::Char]))),
            "both" => Type::List(Box::new(Type::Tuple(item[..2].to_vec()))),
            "numbers" => Type::List(Box::new(self.types.number())),
            "chars" => Type::List(Box::new(Type::Char)),
            "bytes" => Type::List(Box::new(Type::Int("u8"))),
            "int" => Type::Int("int"),
            "signed" | "unsigned" => {
                let Type::Int(name) = self.types.head(&item[0]) else {
                    return None;
                };
                Type::Int(super::types::width_of(name)?.turned(word == "signed")?.name)
            }
            "order" => self.order(self.syntax.root).ok()?,
            "place" => Type::Result(Box::new(Type::Int("usize")), Box::new(Type::Int("usize"))),
            name => Type::Int(super::types::width_of(name)?.name),
        })
    }

    pub(super) fn alike(&self, wanted: &Type, held: &Type) -> bool {
        match (wanted, self.types.head(held)) {
            (Type::Open(_), _)
            | (_, Type::Open(_))
            | (Type::Result(..), Type::Result(..))
            | (Type::Set(..), Type::Set(..))
            | (Type::Map(..), Type::Map(..)) => true,
            (Type::Option(wanted), Type::Option(held)) | (Type::List(wanted), Type::List(held)) => {
                self.alike(wanted, &held)
            }
            (Type::Tuple(wanted), Type::Tuple(held)) => {
                let mut pairs = wanted.iter().zip(&held);
                wanted.len() == held.len() && pairs.all(|(wanted, held)| self.alike(wanted, held))
            }
            (wanted, held) => *wanted == held,
        }
    }

    pub(super) fn kind_of(&self, value: &Value) -> Option<&'static str> {
        Some(match self.types.head(&value.ty) {
            Type::Text(_) => "text",
            Type::Char => "char",
            Type::List(_) => "list",
            Type::Bool => "bool",
            Type::Set(..) => "set",
            Type::Map(..) => "map",
            Type::Option(_) if !self.pointers() => "option",
            Type::Result(..) => "result",
            Type::Int(name) => name,
            _ => return None,
        })
    }
}
