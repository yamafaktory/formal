//! How formal translates shifts and the operators on bits, and which constants a language computes exactly.

use tree_sitter::Node;

use super::{
    syntax::Form,
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::Type,
};

const SAFE: u32 = 7;
const LONGEST: u32 = 1024;

#[derive(Clone, Copy, Eq, PartialEq)]
enum Constant {
    Typed,
    Untyped,
    Rune,
}

impl<'t> Translator<'_, 't> {
    fn constant(&self, node: Node<'t>) -> Option<Constant> {
        if self.language.setting("constants") != Some("exact") {
            return None;
        }
        let node = self.syntax.plain(node);
        let form = self.syntax.form(node)?;
        match form.kind {
            "number" | "position" => Some(Constant::Untyped),
            "character" => Some(Constant::Rune),
            "get" => self.outer(node).map(|_| Constant::Untyped),
            "negate" | "flip" => self.constant(form.part("value")?),
            "binary" if form.part("operator").is_some() => {
                let left = self.constant(form.part("left")?)?;
                let right = self.constant(form.part("right")?)?;
                Some(match (left, right) {
                    (Constant::Typed, _) | (_, Constant::Typed) => Constant::Typed,
                    (Constant::Rune, _) | (_, Constant::Rune) => Constant::Rune,
                    _ => Constant::Untyped,
                })
            }
            "name" => {
                let name = self.syntax.text(node);
                if self.find(name).is_some() || self.frame.locals.contains(&name) {
                    return None;
                }
                let found = self.look(&["constant"], name);
                let [constant] = found.as_slice() else {
                    return None;
                };
                let form = self.syntax.form(self.written(*constant)?)?;
                match form.part("type") {
                    Some(_) => Some(Constant::Typed),
                    None => self.constant(form.part("value")?),
                }
            }
            _ => None,
        }
    }

    pub(super) fn is_rune(&self, node: Node<'t>) -> bool {
        self.constant(node) == Some(Constant::Rune)
    }

    pub(super) fn overflows(&self, node: Node<'t>, form: &Form<'t>) -> &'static str {
        if self.constant(node).is_some() {
            "none"
        } else {
            self.overflow(form)
        }
    }

    pub(super) fn flip(&mut self, node: Node<'t>, value: &Value) -> Outcome<Value> {
        self.integer(node, value)?;
        let exact = matches!(
            self.constant(node),
            Some(Constant::Untyped | Constant::Rune)
        );
        let text = if exact || self.language.setting("overflow") == Some("none") {
            format!("(-{} - 1)", value.text)
        } else {
            format!("({}.flip {})", self.width(&value.ty), value.text)
        };
        Ok(Value {
            text,
            ty: value.ty.clone(),
        })
    }

    pub(super) fn shift(
        &mut self,
        node: Node<'t>,
        operator: &str,
        overflow: &str,
        left: &Value,
        right: &Value,
    ) -> Outcome<Value> {
        self.integer(node, left)?;
        self.integer(node, right)?;
        let (a, by) = (&left.text, &right.text);
        let known = by.parse::<u32>().ok();
        let to_left = operator == "shift.left";
        let by = match (known, overflow) {
            (Some(by), "none") if by <= LONGEST => by.to_string(),
            (Some(by), _) if by <= SAFE => by.to_string(),
            (_, "none") if to_left => {
                return Err(refusal(
                    node,
                    "formal translates a shift to the left only by a number it can read, because the result has no limit",
                ));
            }
            (_, "none") => {
                let by = self.bind(&format!("(Lang.amount {by})"), right.ty.clone());
                format!("(Int.toNat {})", by.text)
            }
            _ => {
                let helper = match self.language.setting("shift") {
                    Some("stop") => "within",
                    Some("fill") => "upTo",
                    _ => return Err(self.unknown(node)),
                };
                let action = format!("(Lang.{helper} {}.bits {by})", self.width(&left.ty));
                format!("(Int.toNat {})", self.bind(&action, right.ty.clone()).text)
            }
        };
        let ty = left.ty.clone();
        let text = match (to_left, overflow) {
            (false, _) if a.parse::<u128>().is_ok() => format!("(({a} : Int) >>> {by})"),
            (false, _) => format!("({a} >>> {by})"),
            (true, "none") => format!("({a} * 2 ^ {by})"),
            (true, _) => format!("({}.wrap ({a} * 2 ^ {by}))", self.width(&left.ty)),
        };
        Ok(Value { text, ty })
    }

    pub(super) fn bits(
        &mut self,
        node: Node<'t>,
        operator: &str,
        left: &Value,
        right: &Value,
    ) -> Outcome<Value> {
        let ty = left.ty.clone();
        let (a, b) = (&left.text, &right.text);
        if self.types.head(&ty) == Type::Bool {
            let sign = match operator {
                "bits.and" => "&&",
                "bits.or" => "||",
                "bits.xor" => "!=",
                _ => return Err(self.unknown(node)),
            };
            let text = format!("({a} {sign} {b})");
            return Ok(Value { text, ty });
        }
        self.integer(node, left)?;
        let text = match operator {
            "bits.and" => format!("(Lang.bothBits {a} {b})"),
            "bits.or" => format!("(Lang.eitherBits {a} {b})"),
            "bits.xor" => format!("(Lang.oneBits {a} {b})"),
            "bits.without" => format!("(Lang.bothBits {a} (-{b} - 1))"),
            _ => return Err(self.unknown(node)),
        };
        Ok(Value { text, ty })
    }

    pub(super) fn written(&self, constant: Node<'t>) -> Option<Node<'t>> {
        let mut held = constant;
        while self.syntax.form(held)?.setting("repeats").is_some() {
            held = std::iter::successors(held.prev_named_sibling(), Node::prev_named_sibling)
                .find(|above| !above.is_extra())?;
        }
        Some(held)
    }

    pub(super) fn place_of(constant: Node<'t>) -> i128 {
        let Some(above) = constant.parent() else {
            return 0;
        };
        let mut cursor = above.walk();
        let before = above.named_children(&mut cursor);
        before
            .take_while(|held| held.end_byte() <= constant.start_byte())
            .filter(|held| held.kind() == constant.kind())
            .map(|_| 1)
            .sum()
    }
}
