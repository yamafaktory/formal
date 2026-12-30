//! A number as its bytes, an operator written as a method, and a value turned into a type that
//! only a later line tells.

use tree_sitter::Node;

use super::{
    syntax::Form,
    translate::{
        Outcome,
        Translator,
        UNREAD,
        Value,
    },
    turned::UNFIT,
    types::{
        Type,
        Units,
        width_of,
    },
};

pub(super) const NO_TURN: &str = "formal cannot turn this value into the type that is wanted here";

const OPERATORS: [(&str, &str); 10] = [
    ("add", "+"),
    ("bitand", "&"),
    ("bitor", "|"),
    ("bitxor", "^"),
    ("div", "/"),
    ("mul", "*"),
    ("rem", "%"),
    ("shl", "<<"),
    ("shr", ">>"),
    ("sub", "-"),
];

fn is_little(name: &str) -> bool {
    name.contains("_le_") || name.contains("_ne_")
}

fn bytes(size: usize) -> Type {
    Type::Array(Box::new(Type::Int("u8")), size)
}

impl<'t> Translator<'_, 't> {
    pub(super) fn before_library(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        receiver: Node<'t>,
        name: &str,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        if let Some(value) = self.turned_to_aim(node, form, receiver, name)? {
            return Ok(Some(value));
        }
        if let Some(value) = self.known_late(node, receiver, name, arguments)? {
            return Ok(Some(value));
        }
        if let Some(value) = self.on_a_side(node, receiver, name, arguments)? {
            return Ok(Some(value));
        }
        self.looped(node, receiver, name, arguments)
    }

    pub(super) fn turner(both: &Type) -> Option<String> {
        let Type::Tuple(both) = both else {
            return None;
        };
        match both.as_slice() {
            [
                Type::Array(from, _) | Type::List(from),
                Type::Array(to, size),
            ] if from == to => Some(format!("Lang.sized {size}")),
            [Type::Int(_), Type::Int(to)] => {
                let width = width_of(to)?;
                Some(format!("Lang.fitting {} {}", width.low(), width.high()))
            }
            [Type::Text(_), Type::Int(to)] => {
                let width = width_of(to)?;
                Some(format!("Lang.parsed {} {}", width.low(), width.high()))
            }
            _ => None,
        }
    }

    fn known_late(
        &mut self,
        node: Node<'t>,
        receiver: Node<'t>,
        name: &str,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        let operator = OPERATORS.iter().find(|(held, _)| *held == name);
        let known = match arguments {
            [] => matches!(
                name,
                "parse" | "try_into" | "to_be_bytes" | "to_le_bytes" | "to_ne_bytes"
            ),
            [_] => operator.is_some(),
            _ => false,
        };
        let own = !self.syntax.named("function", name).is_empty();
        if !known || !self.checked() || own {
            return Ok(None);
        }
        let (lines, fresh) = (self.frame.lines.len(), self.fresh);
        let value = self.value(receiver)?;
        if self.reach.apart.borrow().contains(&node.id()) {
            return self.never_told(node, name, value).map(Some);
        }
        let head = self.types.head(&value.ty);
        let found = match (name, &head) {
            ("parse", Type::Text(Units::Characters)) => {
                self.reads_numbers();
                Some(self.turned_later(node, value, UNREAD))
            }
            ("try_into", Type::Int(_) | Type::List(_)) => {
                Some(self.turned_later(node, value, UNFIT))
            }
            (_, Type::Int(number)) if operator.is_none() && name != "parse" => {
                let width = width_of(number).ok_or_else(|| self.unknown(node))?;
                let size = width.bits as usize / 8;
                let text = format!("(Lang.bytesOf {size} {})", value.text);
                let turned = format!("(List.reverse {text})");
                Some(Value {
                    text: if is_little(name) { turned } else { text },
                    ty: bytes(size),
                })
            }
            (_, Type::Int(_)) if let (Some((_, operator)), [other]) = (operator, arguments) => {
                let at = self.frame.lines.len();
                let other = self.value(*other)?;
                let value = self.keep(value, at);
                let operator = self.meaning(node, operator)?;
                let overflow = self.language.setting("overflow").unwrap_or("stops");
                Some(self.operate(node, operator, overflow, &value, &other)?)
            }
            _ => None,
        };
        if found.is_none() {
            self.frame.lines.truncate(lines);
            self.fresh = fresh;
        }
        Ok(found)
    }

    /// What `name` gives for `value`, when no line tells a type that formal can turn it into.
    fn never_told(&mut self, node: Node<'t>, name: &str, value: Value) -> Outcome<Value> {
        let kind = self.kind_of(&value).unwrap_or("value");
        let whole = format!("{kind}::{name}");
        self.asked(node, whole, &[value], None, true)
    }

    fn turned_later(&mut self, node: Node<'t>, value: Value, error: &'static str) -> Value {
        let wanted = self.types.open();
        self.needing.insert(self.marked.len(), node.id());
        self.marked
            .push(Type::Tuple(vec![value.ty, wanted.clone()]));
        Value {
            text: format!("(⧚{}⧛ {})", self.marked.len() - 1, value.text),
            ty: Type::Result(Box::new(wanted), Box::new(Type::Opaque(error))),
        }
    }

    pub(super) fn of_bytes(
        &mut self,
        node: Node<'t>,
        ty: Node<'t>,
        name: &str,
        argument: Node<'t>,
    ) -> Outcome<Option<Value>> {
        let width = width_of(self.syntax.text(ty));
        let known = matches!(name, "from_be_bytes" | "from_le_bytes" | "from_ne_bytes");
        let Some(width) = width.filter(|_| known) else {
            return Ok(None);
        };
        let value = self.value(argument)?;
        self.same(node, &value.ty, &bytes(width.bits as usize / 8))?;
        let text = if is_little(name) {
            format!("(List.reverse {})", value.text)
        } else {
            value.text
        };
        Ok(Some(Value {
            text: format!("({}.wrap (Lang.ofBytes {text}))", width.name),
            ty: Type::Int(width.name),
        }))
    }
}
