//! The types of a function that formal can model, and what it infers of them.

use std::fmt::Write;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Type {
    Int(&'static str),
    Bool,
    Unit,
    Never,
    Option(Box<Type>),
    List(Box<Type>),
    Tuple(Vec<Type>),
    Open(usize),
}

pub(super) struct Width {
    pub(super) name: &'static str,
    pub(super) bits: u32,
    pub(super) signed: bool,
}

const WIDTHS: [Width; 12] = [
    width("i8", 8, true),
    width("i16", 16, true),
    width("i32", 32, true),
    width("i64", 64, true),
    width("i128", 128, true),
    width("isize", 64, true),
    width("u8", 8, false),
    width("u16", 16, false),
    width("u32", 32, false),
    width("u64", 64, false),
    width("u128", 128, false),
    width("usize", 64, false),
];

const fn width(name: &'static str, bits: u32, signed: bool) -> Width {
    Width { name, bits, signed }
}

pub(super) fn width_of(name: &str) -> Option<&'static Width> {
    WIDTHS.iter().find(|width| width.name == name)
}

impl Width {
    pub(super) fn low(&self) -> String {
        if self.signed {
            format!("(-{})", 1u128 << (self.bits - 1))
        } else {
            "0".to_string()
        }
    }

    pub(super) fn high(&self) -> String {
        (u128::MAX >> (128 - self.bits + u32::from(self.signed))).to_string()
    }
}

#[derive(Default)]
pub(super) struct Types {
    known: Vec<Option<Type>>,
    numbers: Vec<bool>,
}

impl Types {
    pub(super) fn open(&mut self) -> Type {
        self.known.push(None);
        self.numbers.push(false);
        Type::Open(self.known.len() - 1)
    }

    pub(super) fn number(&mut self) -> Type {
        self.known.push(None);
        self.numbers.push(true);
        Type::Open(self.known.len() - 1)
    }

    pub(super) fn head(&self, ty: &Type) -> Type {
        match ty {
            Type::Open(at) => self.known[*at]
                .as_ref()
                .map_or_else(|| ty.clone(), |known| self.head(known)),
            _ => ty.clone(),
        }
    }

    pub(super) fn unify(&mut self, left: &Type, right: &Type) -> bool {
        match (self.head(left), self.head(right)) {
            (Type::Never, _) | (_, Type::Never) => true,
            (Type::Open(a), Type::Open(b)) => {
                if a != b {
                    self.numbers[b] |= self.numbers[a];
                    self.known[a] = Some(Type::Open(b));
                }
                true
            }
            (Type::Open(at), other) | (other, Type::Open(at)) => {
                if self.numbers[at] && !matches!(other, Type::Int(_)) {
                    return false;
                }
                self.known[at] = Some(other);
                true
            }
            (Type::Option(a), Type::Option(b)) | (Type::List(a), Type::List(b)) => {
                self.unify(&a, &b)
            }
            (Type::Tuple(a), Type::Tuple(b)) => {
                a.len() == b.len() && a.iter().zip(&b).all(|(a, b)| self.unify(a, b))
            }
            (a, b) => a == b,
        }
    }

    pub(super) fn settled(&self, ty: &Type, integer: &'static str) -> Option<Type> {
        Some(match self.head(ty) {
            Type::Open(at) if self.numbers[at] => Type::Int(integer),
            Type::Open(_) => return None,
            Type::Option(inner) => Type::Option(Box::new(self.settled(&inner, integer)?)),
            Type::List(inner) => Type::List(Box::new(self.settled(&inner, integer)?)),
            Type::Tuple(parts) => Type::Tuple(
                parts
                    .iter()
                    .map(|part| self.settled(part, integer))
                    .collect::<Option<_>>()?,
            ),
            known => known,
        })
    }
}

impl Type {
    pub(super) fn lean(&self) -> String {
        match self {
            Self::Int(_) => "Int".to_string(),
            Self::Bool => "Bool".to_string(),
            Self::Unit | Self::Never | Self::Open(_) => "Unit".to_string(),
            Self::Option(inner) => format!("(Option {})", inner.lean()),
            Self::List(inner) => format!("(List {})", inner.lean()),
            Self::Tuple(parts) => {
                let parts: Vec<String> = parts.iter().map(Self::lean).collect();
                format!("({})", parts.join(" × "))
            }
        }
    }

    pub(super) fn fits(&self, value: &str, depth: usize) -> Option<String> {
        match self {
            Self::Int(name) if width_of(name).is_some() => Some(format!("({name} {value}).isSome")),
            Self::Option(inner) | Self::List(inner) => {
                let item = format!("x{depth}");
                let inner = inner.fits(&item, depth + 1)?;
                Some(format!("{value}.all (fun {item} => {inner})"))
            }
            Self::Tuple(parts) => {
                let parts: Vec<String> = parts
                    .iter()
                    .enumerate()
                    .filter_map(|(at, part)| part.fits(&projection(value, at, parts.len()), depth))
                    .collect();
                (!parts.is_empty()).then(|| parts.join(" && "))
            }
            _ => None,
        }
    }

    pub(super) fn widths(&self, found: &mut Vec<&'static str>) {
        match self {
            Self::Int(name) if !found.contains(name) => found.push(name),
            Self::Option(inner) | Self::List(inner) => inner.widths(found),
            Self::Tuple(parts) => parts.iter().for_each(|part| part.widths(found)),
            _ => {}
        }
    }

    pub(super) fn sample(&self, number: u8) -> String {
        match self {
            Self::Int(_) => number.to_string(),
            Self::Bool => (number > 0).to_string(),
            Self::Option(inner) => format!("some {}", inner.sample(number)),
            Self::List(inner) => format!("[{}]", inner.sample(number)),
            Self::Tuple(parts) => {
                let mut text = String::from("(");
                for (at, part) in parts.iter().enumerate() {
                    let _ = write!(
                        text,
                        "{}{}",
                        if at > 0 { ", " } else { "" },
                        part.sample(number)
                    );
                }
                text + ")"
            }
            _ => "()".to_string(),
        }
    }
}

pub(super) fn projection(value: &str, at: usize, count: usize) -> String {
    let steps = ".2".repeat(at);
    if at + 1 == count {
        format!("{value}{steps}")
    } else {
        format!("{value}{steps}.1")
    }
}
