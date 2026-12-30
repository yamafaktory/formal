//! A text that the code writes from other values.

use tree_sitter::Node;

use super::{
    outside::WITH,
    shown::Part,
    syntax::Form,
    text::of_letters,
    translate::{
        Outcome,
        Translator,
        UNREAD,
        Value,
        WRITTEN,
        refusal,
        wrote,
    },
    types::{
        Type,
        Units,
        width_of,
    },
};

enum From {
    Next,
    At(usize),
    Named(String),
}

enum Piece {
    Plain(String),
    Held(From, Shown),
}

#[derive(Debug, Default, Eq, PartialEq)]
struct Shown {
    fill: Option<char>,
    side: Option<u8>,
    zeros: bool,
    width: usize,
    base: Option<char>,
    /// A way to write a value that formal does not know.
    other: Option<String>,
}

fn shown_as(text: &str) -> Option<Shown> {
    let side = |letter: char| "<>^".find(letter).and_then(|at| u8::try_from(at).ok());
    let mut shown = Shown::default();
    let mut letters: Vec<char> = text.chars().collect();
    if let [fill, mark, ..] = letters.as_slice()
        && let Some(held) = side(*mark)
    {
        (shown.fill, shown.side) = (Some(*fill), Some(held));
        letters.drain(..2);
    } else if let Some(held) = letters.first().copied().and_then(side) {
        shown.side = Some(held);
        letters.remove(0);
    }
    if letters.first() == Some(&'0') {
        shown.zeros = true;
        letters.remove(0);
    }
    if let Some(base) = letters.last().filter(|letter| "xXbo".contains(**letter)) {
        shown.base = Some(*base);
        letters.pop();
    }
    if !letters.is_empty() {
        let width: String = letters.into_iter().collect();
        shown.width = width.parse().ok().filter(|width| *width <= 1000)?;
    }
    Some(shown)
}

fn pieces(text: &str) -> Option<Vec<Piece>> {
    let mut found = Vec::new();
    let mut plain = String::new();
    let mut letters = text.chars().peekable();
    while let Some(letter) = letters.next() {
        match letter {
            '{' | '}' if letters.next_if_eq(&letter).is_some() => plain.push(letter),
            '{' => {
                let mut inner = String::new();
                loop {
                    match letters.next()? {
                        '}' => break,
                        letter => inner.push(letter),
                    }
                }
                found.push(Piece::Plain(std::mem::take(&mut plain)));
                let (from, shown) = inner.split_once(':').unwrap_or((&inner, ""));
                let from = if from.is_empty() {
                    From::Next
                } else if let Ok(at) = from.parse() {
                    From::At(at)
                } else {
                    let mut letters = from.chars();
                    let plain = letters.all(|letter| letter.is_alphanumeric() || letter == '_');
                    plain.then(|| From::Named(from.to_string()))?
                };
                let elsewhere = shown.contains(['$', '*']);
                let shown = match shown_as(shown) {
                    Some(shown) => shown,
                    None if elsewhere => return None,
                    None => Shown {
                        other: Some(shown.to_string()),
                        ..Shown::default()
                    },
                };
                found.push(Piece::Held(from, shown));
            }
            '}' => return None,
            letter => plain.push(letter),
        }
    }
    found.push(Piece::Plain(plain));
    Some(found)
}

/// The types whose `parse` answers with an error of `syn`.
const PARSERS: [&str; 2] = ["ParseStream", "ParseBuffer"];

const BUILDERS: [&str; 5] = [
    ".debug_struct(",
    ".debug_tuple(",
    ".debug_list(",
    ".debug_set(",
    ".debug_map(",
];

impl<'t> Translator<'_, 't> {
    pub(super) fn formatted(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let lazy = self.syntax.text(node).starts_with("format_args_");
        if lazy && !self.keeps_arguments(node) {
            return Err(self.unknown(node));
        }
        let start = self.frame.lines.len();
        let parts = self.parts_of(node, form)?;
        let stops = |(_, line): &(usize, String)| line.contains(" ← ");
        if lazy && !self.reach.open && self.frame.lines[start..].iter().any(stops) {
            return Err(self.unknown(node));
        }
        Ok(self.whole_text(&parts))
    }

    /// Whether the function around `node` never asks the arguments of a format for `as_str`, which
    /// tells whether they hold values. Then they are the text that they write.
    pub(super) fn keeps_arguments(&self, node: Node<'t>) -> bool {
        let mut around = std::iter::successors(Some(node), Node::parent);
        let function = around.find(|node| node.kind() == "function_item");
        function.is_some_and(|function| !self.syntax.text(function).contains("as_str"))
    }

    /// Whether the function around `node` uses no builder of a formatter, such as `debug_struct`,
    /// which keeps the formatter. Then the formatter is the text that the function writes.
    pub(super) fn only_writes(&self, node: Node<'t>) -> bool {
        let mut around = std::iter::successors(Some(node), Node::parent);
        let function = around.find(|node| node.kind() == "function_item");
        function.is_none_or(|function| {
            let text = self.syntax.text(function);
            BUILDERS.iter().all(|name| !text.contains(name))
        })
    }

    fn parts_of(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Vec<Part>> {
        let text = form.part("text").ok_or_else(|| self.unknown(node))?;
        let pieces = self
            .plain_letters(text)?
            .as_deref()
            .and_then(pieces)
            .ok_or_else(|| {
                refusal(
                    node,
                    "formal does not translate this way to write a value yet",
                )
            })?;
        let items: Vec<Node<'t>> = form.all("item").collect();
        let named = |item: &Node<'t>| (item.kind() == "assignment_expression").then_some(*item);
        let part = |item: Node<'t>, name| item.child_by_field_name(name);
        let labels: Vec<Option<&str>> = items
            .iter()
            .map(|item| Some(self.syntax.text(part(named(item)?, "left")?)))
            .collect();
        let items = items.iter().map(|item| {
            let value = named(item).and_then(|item| part(item, "right"));
            value.unwrap_or(*item)
        });
        let values = self.values(&items.collect::<Vec<_>>())?;
        let mut parts = Vec::new();
        let mut next = 0;
        for piece in pieces {
            let (from, shown) = match piece {
                Piece::Plain(text) if text.is_empty() => continue,
                Piece::Plain(text) => {
                    parts.push(Part::Text(of_letters(&text)));
                    continue;
                }
                Piece::Held(from, shown) => (from, shown),
            };
            let value = match from {
                From::Next => {
                    next += 1;
                    values.get(next - 1).cloned()
                }
                From::At(at) => values.get(at).cloned(),
                From::Named(name) => match labels.iter().position(|held| *held == Some(&*name)) {
                    Some(at) => values.get(at).cloned(),
                    None => Some(self.of_name(node, &name)?),
                },
            };
            let value = value.ok_or_else(|| self.unknown(node))?;
            let part = match self.display_of(&value.ty) {
                Some(function) if shown == Shown::default() => {
                    Part::Own(self.own_text(node, function, &value)?)
                }
                _ => Part::Text(self.laid_out(node, &value, &shown)?),
            };
            parts.push(part);
        }
        Ok(parts)
    }

    pub(super) fn writes(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let place = form.part("place").ok_or_else(|| self.unknown(node))?;
        if let Some(answer) = self.writes_outside(node, form, place)? {
            return Ok(answer);
        }
        let place = self.place(place)?;
        self.changeable(node, place.name)?;
        self.same(node, &place.value.ty, &Type::Text(Units::Characters))?;
        let mut parts = match form.part("text") {
            Some(_) => self.parts_of(node, form)?,
            None => Vec::new(),
        };
        let own = parts.iter().any(|part| matches!(part, Part::Own(_)));
        let end = form.setting("end");
        let end = end.map(|end| of_letters(if end == "line" { "\n" } else { end }));
        let (text, answer) = if own {
            parts.extend(end.map(Part::Text));
            let held = self.all_written(&parts);
            (format!("{held}.2"), format!("{held}.1"))
        } else {
            let text = self.whole_text(&parts).text;
            let end = end.map_or_else(String::new, |end| format!(" ++ {end}"));
            (text + &end, WRITTEN.to_string())
        };
        let root = self.variable(node, place.name)?.text;
        let whole = format!("({} ++ {text})", place.value.text);
        self.store_in(&place, &root, &whole);
        Ok(Value {
            text: answer,
            ty: wrote(),
        })
    }

    /// What `write!` answers when no file here holds the type of the value that gets the text.
    fn writes_outside(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        place: Node<'t>,
    ) -> Outcome<Option<Value>> {
        if !self.reach.open {
            return Ok(None);
        }
        let saved = self.clone();
        let held = self.value(place);
        let held = held.ok().filter(|held| {
            let ty = self.types.head(&held.ty);
            matches!(ty, Type::Outside(_))
                || matches!(ty, Type::Open(_)) && place.kind() == "call_expression"
        });
        let owner = match &held {
            Some(held) => self.outer_owner(node, held)?,
            None => None,
        };
        let (Some(held), Some(owner)) = (held, owner) else {
            self.back_to(saved);
            return Ok(None);
        };
        let mut parts = match form.part("text") {
            Some(_) => self.parts_of(node, form)?,
            None => Vec::new(),
        };
        if parts.iter().any(|part| matches!(part, Part::Own(_))) {
            return Err(self.unknown(node));
        }
        if form.setting("end") == Some("line") {
            parts.push(Part::Text(of_letters("\n")));
        }
        let text = self.whole_text(&parts);
        let gives = if owner.ends_with("fmt::Formatter") {
            Some(wrote())
        } else {
            self.standard_answer(&owner, "write_fmt")
        };
        let whole = format!("{owner}::write_fmt");
        self.asked(node, whole, &[held, text], gives, true)
            .map(Some)
    }

    pub(super) fn reads_numbers(&mut self) {
        for text in ["7", "+12", "-3", "300"] {
            let text = of_letters(text);
            if !self.texts.contains(&text) {
                self.texts.push(text);
            }
        }
    }

    pub(super) fn parsed(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let (Some(receiver), Some(ty)) = (form.part("receiver"), form.part("type")) else {
            return Err(self.unknown(node));
        };
        let value = self.value(receiver)?;
        let named = self.syntax.text(ty);
        if self.reach.open
            && !matches!(self.types.head(&value.ty), Type::Text(_))
            && let Some(owner) = self.outer_owner(node, &value)?
        {
            let bad = PARSERS.iter().any(|name| owner.ends_with(name));
            let gives = if bad {
                let bad = self.foreign_type("syn::Error");
                Some(Type::Result(Box::new(self.ty(ty)?), Box::new(bad)))
            } else {
                None
            };
            let whole = format!("{owner}::parse::<{named}>");
            return self.asked(node, whole, &[value], gives, true);
        }
        self.same(node, &value.ty, &Type::Text(Units::Characters))?;
        let ty = self.ty(ty)?;
        if self.reach.open && matches!(self.types.head(&ty), Type::Outside(_)) {
            let bad = self.foreign_type(&format!("<{named} as FromStr>::Err"));
            let gives = Type::Result(Box::new(ty), Box::new(bad));
            let whole = format!("str::parse::<{named}>");
            return self.asked(node, whole, &[value], Some(gives), true);
        }
        if let Some(function) = self.reads_text(&ty) {
            let done = self.translated(node, "from_str", function, None)?;
            return self.run(node, &done, &[], vec![value], &[], 0);
        }
        let Type::Int(name) = self.types.head(&ty) else {
            return Err(self.unknown(node));
        };
        let width = width_of(name).ok_or_else(|| self.unknown(node))?;
        self.reads_numbers();
        let helper = match form.part("base").map(|base| self.syntax.text(base)) {
            Some(base) if base.parse().is_ok_and(|base: u8| (2..=36).contains(&base)) => {
                format!("Lang.parsedIn {} {} {base}", width.low(), width.high())
            }
            Some(_) => return Err(self.unknown(node)),
            None => format!("Lang.parsed {} {}", width.low(), width.high()),
        };
        Ok(Value {
            text: format!("({helper} {})", value.text),
            ty: Type::Result(Box::new(ty), Box::new(Type::Opaque(UNREAD))),
        })
    }

    /// The text of a value that comes from code outside the file. How its type writes it is unknown,
    /// and its type can still turn out to be any.
    fn text_of_outside(&mut self, node: Node<'t>, value: &Value) -> Outcome<Option<String>> {
        let owner = match self.types.head(&value.ty) {
            Type::Outside(name) => name.to_string(),
            Type::Open(_) if !self.types.is_number(&value.ty) => match self.answered(&value.ty) {
                Some(whole) => whole,
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        if !self.reach.open {
            return Ok(None);
        }
        let whole = format!("{owner}{WITH}its value written as text");
        let text = Type::Text(Units::Characters);
        let values = std::slice::from_ref(value);
        Ok(Some(
            self.asked(node, whole, values, Some(text), true)?.text,
        ))
    }

    fn written_as(&mut self, node: Node<'t>, value: &Value, way: &str) -> Outcome<String> {
        if !self.reach.open {
            return Err(refusal(
                node,
                "formal does not translate this way to write a value yet",
            ));
        }
        let owner = match self.outer_owner(node, value)? {
            Some(owner) => owner,
            None => self.kind_of(value).unwrap_or("value").to_string(),
        };
        let whole = format!("{owner}{WITH}its value written as `{way}`");
        let text = Type::Text(Units::Characters);
        let values = std::slice::from_ref(value);
        Ok(self.asked(node, whole, values, Some(text), true)?.text)
    }

    fn laid_out(&mut self, node: Node<'t>, value: &Value, shown: &Shown) -> Outcome<String> {
        if *shown == Shown::default()
            && let Some(text) = self.text_of_outside(node, value)?
        {
            return Ok(text);
        }
        let number = self.types.number();
        let head = self.types.head(&value.ty);
        if let Some(way) = &shown.other {
            return match head {
                Type::Int(_) | Type::Bool if way == "?" => self.shown(node, value),
                _ => self.written_as(node, value, way),
            };
        }
        let number = matches!(head, Type::Int(_))
            || matches!(head, Type::Open(_)) && self.types.unify(&value.ty, &number);
        let text = match (shown.base, &head) {
            (None, Type::List(item))
                if shown.width == 0 && self.types.head(item) == Type::Char && self.checked() =>
            {
                value.text.clone()
            }
            (None, _) => self.shown(node, value)?,
            (Some(base), Type::Int(name)) if let Some(width) = width_of(name) => {
                let bits = if width.signed {
                    format!("({} % 2 ^ {})", value.text, width.bits)
                } else {
                    value.text.clone()
                };
                let (size, upper) = match base {
                    'b' => (2, false),
                    'o' => (8, false),
                    base => (16, base == 'X'),
                };
                format!("(Lang.inBase {size} {upper} {bits})")
            }
            _ => return Err(self.unknown(node)),
        };
        if shown.width == 0 {
            return Ok(text);
        }
        if shown.zeros {
            if !number {
                return Err(self.unknown(node));
            }
            return Ok(format!("(Lang.zeroPadded {} {text})", shown.width));
        }
        let fill = super::text::of_letter(shown.fill.unwrap_or(' '));
        let side = shown.side.unwrap_or(u8::from(number));
        Ok(format!(
            "(Lang.padded {fill} {side} {} {text})",
            shown.width
        ))
    }

    pub(super) fn shown(&mut self, node: Node<'t>, value: &Value) -> Outcome<String> {
        let number = self.types.number();
        Ok(match self.types.head(&value.ty) {
            Type::Text(Units::Characters) => value.text.clone(),
            Type::Char => format!("[{}]", value.text),
            Type::Bool => format!("(Lang.yesOrNo {})", value.text),
            Type::Int(_) => format!("(Lang.decimal {})", value.text),
            _ if self.types.unify(&value.ty, &number) => format!("(Lang.decimal {})", value.text),
            _ => {
                return Err(refusal(
                    node,
                    "formal does not know how the code writes a value of this type",
                ));
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Shown,
        shown_as,
    };

    #[test]
    fn a_way_to_write_a_value_is_read_or_refused() {
        let read = |fill, side, zeros, width, base| Shown {
            fill,
            side,
            zeros,
            width,
            base,
            other: None,
        };
        for (text, wanted) in [
            ("", Some(Shown::default())),
            (">5", Some(read(None, Some(1), false, 5, None))),
            ("->12", Some(read(Some('-'), Some(1), false, 12, None))),
            ("<<3", Some(read(Some('<'), Some(0), false, 3, None))),
            ("02", Some(read(None, None, true, 2, None))),
            ("08X", Some(read(None, None, true, 8, Some('X')))),
            ("?", None),
            ("#x", None),
            ("+", None),
            (".2", None),
            (">w$", None),
        ] {
            assert_eq!(shown_as(text), wanted, "{text}");
        }
    }
}
