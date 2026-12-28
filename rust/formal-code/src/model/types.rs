//! The types of a function that formal can model, and what it infers of them.

use std::{
    fmt::Write,
    rc::Rc,
};

use super::{
    lean::{
        escaped,
        typed,
    },
    shapes::Shape,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Units {
    Bytes,
    Characters,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Type {
    Int(&'static str),
    Bool,
    Char,
    Text(Units),
    Unit,
    Never,
    Option(Box<Type>),
    List(Box<Type>),
    Tuple(Vec<Type>),
    Shape(Rc<Shape>),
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
            Self::Char => "Char".to_string(),
            Self::Text(Units::Bytes) => "(List Int)".to_string(),
            Self::Text(Units::Characters) => "(List Char)".to_string(),
            Self::Unit | Self::Never | Self::Open(_) => "Unit".to_string(),
            Self::Option(inner) => format!("(Option {})", inner.lean()),
            Self::List(inner) => format!("(List {})", inner.lean()),
            Self::Tuple(parts) => {
                let parts: Vec<String> = parts.iter().map(Self::lean).collect();
                format!("({})", parts.join(" × "))
            }
            Self::Shape(shape) => typed(&shape.name),
        }
    }

    pub(super) fn fits(&self, value: &str, depth: usize) -> Option<String> {
        match self {
            Self::Int(name) if width_of(name).is_some() => Some(format!("({name} {value}).isSome")),
            Self::Text(Units::Bytes) => Some(format!(
                "{value}.all (fun x{depth} => (u8 x{depth}).isSome)"
            )),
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
            Self::Shape(shape) => self
                .bounded()
                .then(|| format!("({}.fits {value})", typed(&shape.name))),
            _ => None,
        }
    }

    pub(super) fn bounded(&self) -> bool {
        let mut widths = Vec::new();
        self.widths(&mut widths);
        widths.into_iter().any(|name| width_of(name).is_some())
    }

    pub(super) fn equal(&self) -> bool {
        match self {
            Self::Option(inner) | Self::List(inner) => inner.equal(),
            Self::Tuple(parts) => parts.iter().all(Self::equal),
            Self::Shape(shape) => {
                shape.equal
                    && shape
                        .variants
                        .iter()
                        .flat_map(|variant| &variant.fields)
                        .all(|(_, ty)| ty.equal())
            }
            _ => true,
        }
    }

    pub(super) fn hidden(&self) -> Option<&str> {
        match self {
            Self::Option(inner) | Self::List(inner) => inner.hidden(),
            Self::Tuple(parts) => parts.iter().find_map(Self::hidden),
            Self::Shape(shape) => shape.hidden.first().map(String::as_str).or_else(|| {
                let mut fields = shape.variants.iter().flat_map(|variant| &variant.fields);
                fields.find_map(|(_, ty)| ty.hidden())
            }),
            _ => None,
        }
    }

    pub(super) fn zero(&self) -> Option<String> {
        Some(match self {
            Self::Int(_) => "0".to_string(),
            Self::Bool => "false".to_string(),
            Self::List(_) | Self::Text(_) => "[]".to_string(),
            Self::Option(_) => "none".to_string(),
            Self::Shape(shape) if shape.record => {
                let fields: Option<Vec<String>> =
                    shape.fields().iter().map(|(_, ty)| ty.zero()).collect();
                format!("({}.mk {})", typed(&shape.name), fields?.join(" "))
            }
            _ => return None,
        })
    }

    pub(super) fn widths(&self, found: &mut Vec<&'static str>) {
        match self {
            Self::Int(name) if !found.contains(name) => found.push(name),
            Self::Text(Units::Bytes) if !found.contains(&"u8") => found.push("u8"),
            Self::Option(inner) | Self::List(inner) => inner.widths(found),
            Self::Tuple(parts) => parts.iter().for_each(|part| part.widths(found)),
            Self::Shape(shape) => shape
                .variants
                .iter()
                .flat_map(|variant| &variant.fields)
                .for_each(|(_, ty)| ty.widths(found)),
            _ => {}
        }
    }

    pub(super) fn sample(&self, number: u8, text: &str) -> String {
        match self {
            Self::Int(_) => number.to_string(),
            Self::Text(_) if !text.is_empty() => text.to_string(),
            Self::Text(_) if number == 0 => "[]".to_string(),
            Self::Text(Units::Bytes) => "[97, 49]".to_string(),
            Self::Text(Units::Characters) => "['a', '1']".to_string(),
            Self::Char => format!("'{}'", if number == 0 { 'a' } else { '1' }),
            Self::Bool => (number > 0).to_string(),
            Self::Option(inner) => format!("some {}", inner.sample(number, text)),
            Self::List(inner) => format!("[{}]", inner.sample(number, text)),
            Self::Tuple(parts) => {
                let mut held = String::from("(");
                for (at, part) in parts.iter().enumerate() {
                    let _ = write!(
                        held,
                        "{}{}",
                        if at > 0 { ", " } else { "" },
                        part.sample(number, text)
                    );
                }
                held + ")"
            }
            Self::Shape(shape) => {
                let variant = &shape.variants[usize::from(number) % shape.variants.len()];
                let own = typed(&shape.name);
                let name = if shape.record {
                    "mk".to_string()
                } else {
                    escaped(&variant.name)
                };
                let mut held = format!("({own}.{name}");
                for (_, ty) in &variant.fields {
                    let _ = write!(held, " ({})", ty.sample(number, text));
                }
                held + ")"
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
