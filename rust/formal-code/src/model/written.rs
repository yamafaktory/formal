//! A text that the code writes from other values.

use tree_sitter::Node;

use super::{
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

enum Piece {
    Plain(String),
    Next,
    At(usize),
    Named(String),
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
                found.push(if inner.is_empty() {
                    Piece::Next
                } else if let Ok(at) = inner.parse() {
                    Piece::At(at)
                } else if inner
                    .chars()
                    .all(|letter| letter.is_alphanumeric() || letter == '_')
                {
                    Piece::Named(inner)
                } else {
                    return None;
                });
            }
            '}' => return None,
            letter => plain.push(letter),
        }
    }
    found.push(Piece::Plain(plain));
    Some(found)
}

impl<'t> Translator<'_, 't> {
    pub(super) fn formatted(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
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
        let values = self.values(&items)?;
        let mut texts = Vec::new();
        let mut next = 0;
        for piece in pieces {
            let value = match piece {
                Piece::Plain(text) if text.is_empty() => continue,
                Piece::Plain(text) => {
                    texts.push(of_letters(&text));
                    continue;
                }
                Piece::Next => {
                    next += 1;
                    values.get(next - 1).cloned()
                }
                Piece::At(at) => values.get(at).cloned(),
                Piece::Named(name) => Some(self.of_name(node, &name)?),
            };
            let value = value.ok_or_else(|| self.unknown(node))?;
            texts.push(self.shown(node, &value)?);
        }
        let text = match texts.as_slice() {
            [] => of_letters(""),
            [only] => only.clone(),
            _ => format!("({})", texts.join(" ++ ")),
        };
        Ok(Value {
            text,
            ty: Type::Text(Units::Characters),
        })
    }

    pub(super) fn writes(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let place = form.part("place").ok_or_else(|| self.unknown(node))?;
        let place = self.place(place)?;
        self.changeable(node, place.name)?;
        self.same(node, &place.value.ty, &Type::Text(Units::Characters))?;
        let mut text = match form.part("text") {
            Some(_) => self.formatted(node, form)?.text,
            None => of_letters(""),
        };
        if let Some(end) = form.setting("end") {
            text = format!(
                "{text} ++ {}",
                of_letters(if end == "line" { "\n" } else { end })
            );
        }
        let root = self.variable(node, place.name)?.text;
        let whole = format!("({} ++ {text})", place.value.text);
        self.line(format!("{root} := {}", place.with(&root, &whole)));
        Ok(Value {
            text: WRITTEN.to_string(),
            ty: wrote(),
        })
    }

    pub(super) fn parsed(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let (Some(receiver), Some(ty)) = (form.part("receiver"), form.part("type")) else {
            return Err(self.unknown(node));
        };
        let value = self.value(receiver)?;
        self.same(node, &value.ty, &Type::Text(Units::Characters))?;
        let ty = self.ty(ty)?;
        let Type::Int(name) = self.types.head(&ty) else {
            return Err(self.unknown(node));
        };
        let width = width_of(name).ok_or_else(|| self.unknown(node))?;
        for text in ["7", "+12", "-3", "300"] {
            let text = of_letters(text);
            if !self.texts.contains(&text) {
                self.texts.push(text);
            }
        }
        Ok(Value {
            text: format!(
                "(Lang.parsed {} {} {})",
                width.low(),
                width.high(),
                value.text
            ),
            ty: Type::Result(Box::new(ty), Box::new(Type::Opaque(UNREAD))),
        })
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
