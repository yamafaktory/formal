//! The types of a function that formal can model, and what it infers of them.

use std::{
    collections::BTreeSet,
    fmt::Write,
    rc::Rc,
};

use super::{
    lean::{
        PAIR,
        escaped,
        typed,
    },
    outside::STATE,
    shapes::Shape,
    together::Together,
};

const ITSELF: &str = "⟪itself⟫";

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
    Result(Box<Type>, Box<Type>),
    List(Box<Type>),
    Array(Box<Type>, usize),
    Set(Box<Type>, bool),
    Map(Box<Type>, Box<Type>, bool),
    Tuple(Vec<Type>),
    Shape(Rc<Shape>),
    Itself(Rc<str>),
    Named(Rc<str>, Box<Type>),
    Opaque(&'static str),
    Outside(Rc<str>),
    Function(usize),
    Parameter(Rc<str>),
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
    pub(super) fn turned(&self, signed: bool) -> Option<&'static Self> {
        let name = self.name.trim_start_matches(['i', 'u']);
        width_of(&format!("{}{name}", if signed { 'i' } else { 'u' }))
    }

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

#[derive(Clone, Default)]
pub(super) struct Types {
    known: Together<Vec<Option<Type>>>,
    numbers: Together<Vec<bool>>,
    circles: Together<Vec<(Rc<str>, Type)>>,
}

impl Types {
    pub(super) fn unknowns(&self, ty: &Type, found: &mut Vec<Type>) {
        match self.reach(ty) {
            Type::Open(at) => found.push(Type::Open(*at)),
            known => {
                let _ = known.with_parts(&mut |part| {
                    self.unknowns(part, found);
                    Some(part.clone())
                });
            }
        }
    }

    pub(super) fn has_outside(&self, ty: &Type) -> bool {
        let known = self.reach(ty);
        let mut found = matches!(known, Type::Outside(_));
        if !matches!(known, Type::Open(_)) {
            let _ = known.with_parts(&mut |part| {
                found |= self.has_outside(part);
                Some(part.clone())
            });
        }
        found
    }

    pub(super) fn count(&self) -> usize {
        self.known.len()
    }

    /// Whether `ty` is an unknown type that came after the first `count` ones.
    pub(super) fn is_since(ty: &Type, count: usize) -> bool {
        matches!(ty, Type::Open(at) if *at >= count)
    }

    pub(super) fn is_number(&self, ty: &Type) -> bool {
        matches!(self.reach(ty), Type::Open(at) if self.numbers[*at])
    }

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

    fn reach<'s>(&'s self, ty: &'s Type) -> &'s Type {
        match ty {
            Type::Open(at) => self.known[*at]
                .as_ref()
                .map_or(ty, |known| self.reach(known)),
            Type::Itself(name) => {
                let mut circles = self.circles.iter();
                let found = circles.find(|(held, _)| held == name);
                found.map_or(ty, |(_, shape)| shape)
            }
            _ => ty,
        }
    }

    pub(super) fn close_circle(&mut self, name: &str, shape: &Type) {
        self.circles.push((name.into(), shape.clone()));
    }

    pub(super) fn head(&self, ty: &Type) -> Type {
        match self.reach(ty) {
            Type::Named(_, inner) => self.head(inner),
            Type::Array(inner, _) => Type::List(inner.clone()),
            held => held.clone(),
        }
    }

    pub(super) fn size(&self, ty: &Type) -> Option<usize> {
        match self.reach(ty) {
            Type::Array(_, size) => Some(*size),
            _ => None,
        }
    }

    pub(super) fn name(&self, ty: &Type) -> Option<String> {
        match self.reach(ty) {
            Type::Named(name, _) => Some(name.to_string()),
            Type::Shape(shape) => Some(shape.name.clone()),
            _ => None,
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
                let first = matches!(self.reach(left), Type::Open(_));
                let held = self.reach(if first { right } else { left }).clone();
                self.known[at] = Some(held);
                true
            }
            (Type::Option(a), Type::Option(b)) | (Type::List(a), Type::List(b)) => {
                self.unify(&a, &b)
            }
            (Type::Result(a, c), Type::Result(b, d)) | (Type::Map(a, c, _), Type::Map(b, d, _)) => {
                self.unify(&a, &b) && self.unify(&c, &d)
            }
            (Type::Set(a, _), Type::Set(b, _)) => self.unify(&a, &b),
            (Type::Tuple(a), Type::Tuple(b)) => {
                a.len() == b.len() && a.iter().zip(&b).all(|(a, b)| self.unify(a, b))
            }
            (Type::Shape(a), Type::Shape(b)) if a.name == b.name && !a.arguments.is_empty() => {
                let pairs = a.arguments.iter().zip(&b.arguments);
                a.arguments.len() == b.arguments.len()
                    && pairs.clone().all(|(a, b)| self.unify(a, b))
            }
            (a, b) => a == b,
        }
    }

    /// The first parts of two types that differ.
    pub(super) fn apart(&self, left: &Type, right: &Type) -> Option<(Type, Type)> {
        let all = |a: &[Type], b: &[Type]| {
            let mut pairs = a.iter().zip(b);
            pairs.find_map(|(a, b)| self.apart(a, b))
        };
        match (self.head(left), self.head(right)) {
            (Type::Option(a), Type::Option(b))
            | (Type::List(a), Type::List(b))
            | (Type::Set(a, _), Type::Set(b, _)) => self.apart(&a, &b),
            (Type::Result(a, c), Type::Result(b, d)) | (Type::Map(a, c, _), Type::Map(b, d, _)) => {
                self.apart(&a, &b).or_else(|| self.apart(&c, &d))
            }
            (Type::Tuple(a), Type::Tuple(b)) => all(&a, &b),
            (Type::Shape(a), Type::Shape(b)) if a.name == b.name && !a.arguments.is_empty() => {
                all(&a.arguments, &b.arguments)
            }
            (a, b) => (a != b).then_some((a, b)),
        }
    }

    pub(super) fn settled(&self, ty: &Type, integer: &'static str) -> Option<Type> {
        Some(match self.kept(ty, integer)? {
            Type::Named(_, inner) => *inner,
            known => known,
        })
    }

    pub(super) fn resolved(&self, ty: &Type) -> Type {
        if matches!(ty, Type::Itself(_)) {
            return ty.clone();
        }
        let known = self.reach(ty);
        known
            .with_parts(&mut |part| Some(self.resolved(part)))
            .unwrap_or_else(|| known.clone())
    }

    pub(super) fn kept(&self, ty: &Type, integer: &'static str) -> Option<Type> {
        match self.reach(ty) {
            Type::Open(at) if self.numbers[*at] => Some(Type::Int(integer)),
            Type::Open(_) => None,
            known => known.with_parts(&mut |part| self.kept(part, integer)),
        }
    }
}

/// The errors of the library that hold nothing, so two of them are always equal.
const ONE_VALUE: [&str; 2] = ["TryFromIntError", "fmt::Error"];

impl Type {
    pub(super) fn with_parts(&self, change: &mut dyn FnMut(&Type) -> Option<Type>) -> Option<Type> {
        let mut inside = |ty: &Type| Some(Box::new(change(ty)?));
        Some(match self {
            Type::Option(inner) => Type::Option(inside(inner)?),
            Type::Result(good, bad) => Type::Result(inside(good)?, inside(bad)?),
            Type::List(inner) => Type::List(inside(inner)?),
            Type::Array(inner, size) => Type::Array(inside(inner)?, *size),
            Type::Set(inner, order) => Type::Set(inside(inner)?, *order),
            Type::Map(key, held, order) => Type::Map(inside(key)?, inside(held)?, *order),
            Type::Named(name, inner) => Type::Named(Rc::clone(name), inside(inner)?),
            Type::Tuple(parts) => Type::Tuple(parts.iter().map(change).collect::<Option<_>>()?),
            Type::Shape(shape) if !shape.arguments.is_empty() => {
                Type::Shape(Rc::new(shape.with_types(change)?))
            }
            known => known.clone(),
        })
    }

    pub(super) fn filled(&self, names: &[String], types: &[Type]) -> Type {
        if let Type::Parameter(own) = self {
            let at = names.iter().position(|name| **name == **own);
            return at.map_or_else(|| self.clone(), |at| types[at].clone());
        }
        let filled = self.with_parts(&mut |part| Some(part.filled(names, types)));
        filled.unwrap_or_else(|| self.clone())
    }

    pub(super) fn shape_names(&self, names: &mut Vec<String>) {
        match self {
            Type::Shape(shape) => {
                names.push(shape.name.clone());
                shape.arguments.iter().for_each(|ty| ty.shape_names(names));
            }
            Type::Option(inner)
            | Type::List(inner)
            | Type::Array(inner, _)
            | Type::Set(inner, _)
            | Type::Named(_, inner) => inner.shape_names(names),
            Type::Result(a, b) | Type::Map(a, b, _) => {
                a.shape_names(names);
                b.shape_names(names);
            }
            Type::Tuple(parts) => parts.iter().for_each(|part| part.shape_names(names)),
            _ => {}
        }
    }

    pub(super) fn outside(&self, names: &mut Vec<String>) {
        match self {
            Type::Outside(name) => names.push(name.to_string()),
            Type::Shape(shape) => {
                let fields = shape.variants.iter().flat_map(|variant| &variant.fields);
                fields.for_each(|(_, ty)| ty.outside(names));
                shape.arguments.iter().for_each(|ty| ty.outside(names));
            }
            Type::Option(inner)
            | Type::List(inner)
            | Type::Array(inner, _)
            | Type::Set(inner, _)
            | Type::Named(_, inner) => inner.outside(names),
            Type::Result(a, b) | Type::Map(a, b, _) => {
                a.outside(names);
                b.outside(names);
            }
            Type::Tuple(parts) => parts.iter().for_each(|part| part.outside(names)),
            _ => {}
        }
    }

    /// The answer of a macro without its last part, which the function returns at once.
    pub(super) fn without_early(&self, leaves: bool) -> (Self, Option<&Self>) {
        match self {
            Self::Tuple(parts) if leaves => {
                let (early, goes_on) = parts.split_last().unzip();
                (Self::Tuple(goes_on.unwrap_or_default().to_vec()), early)
            }
            whole => (whole.clone(), None),
        }
    }

    /// Whether an unknown answer that comes with `changes` changed values is more than `()`.
    /// This type of an answer and of the values it changes, with nothing to tell for the answer.
    pub(super) fn without_answers(&self, changes: usize) -> Self {
        let Self::Tuple(parts) = self else {
            return if changes == 0 {
                Self::Unit
            } else {
                self.clone()
            };
        };
        let answers = parts.len() - changes.min(parts.len());
        let mut parts = parts.clone();
        parts[..answers].fill(Self::Unit);
        Self::Tuple(parts)
    }

    pub(super) fn can_hold(&self, changes: usize) -> bool {
        let parts = match self {
            Self::Tuple(parts) => parts.as_slice(),
            only => std::slice::from_ref(only),
        };
        let answers = &parts[..parts.len() - changes.min(parts.len())];
        let way = Self::Option(Box::new(Self::Bool));
        changes > 0 && answers.iter().any(|ty| ![&Self::Unit, &way].contains(&ty))
    }

    pub(super) fn can_link(&self, changes: usize, fixed: &[usize]) -> bool {
        if changes == 0 {
            return false;
        }
        let parts = match self {
            Self::Tuple(parts) => parts.as_slice(),
            only => std::slice::from_ref(only),
        };
        let (answers, own) = parts.split_at(parts.len() - changes);
        let mut free = own.iter().enumerate().filter(|(at, _)| !fixed.contains(at));
        let among = own.len() > 1 && free.any(|(_, ty)| ty.is_linked());
        among || answers.iter().any(Self::is_linked)
    }

    /// Whether a value of this type holds a reference to a value that the code can change.
    pub(super) fn refers(&self) -> bool {
        match self {
            Self::Option(inner)
            | Self::List(inner)
            | Self::Array(inner, _)
            | Self::Set(inner, _)
            | Self::Named(_, inner) => inner.refers(),
            Self::Result(a, b) | Self::Map(a, b, _) => a.refers() || b.refers(),
            Self::Tuple(parts) => parts.iter().any(Self::refers),
            Self::Shape(shape) => {
                let mut fields = shape.variants.iter().flat_map(|variant| &variant.fields);
                !shape.lends.is_empty()
                    || shape.arguments.iter().any(Self::refers)
                    || fields.any(|(_, ty)| ty.refers())
            }
            _ => false,
        }
    }

    pub(super) fn is_linked(&self) -> bool {
        match self {
            Self::Int(_)
            | Self::Bool
            | Self::Char
            | Self::Text(_)
            | Self::Unit
            | Self::Opaque(_)
            | Self::Itself(_) => false,
            Self::Option(inner)
            | Self::List(inner)
            | Self::Array(inner, _)
            | Self::Set(inner, _)
            | Self::Named(_, inner) => inner.is_linked(),
            Self::Result(a, b) | Self::Map(a, b, _) => a.is_linked() || b.is_linked(),
            Self::Tuple(parts) => parts.iter().any(Self::is_linked),
            Self::Outside(name) => !name.ends_with("Error"),
            Self::Shape(shape) => {
                let mut fields = shape.variants.iter().flat_map(|variant| &variant.fields);
                !shape.hidden.is_empty()
                    || !shape.lends.is_empty()
                    || shape.arguments.iter().any(Self::is_linked)
                    || fields.any(|(_, ty)| ty.is_linked())
            }
            _ => true,
        }
    }

    pub(super) fn lean(&self) -> String {
        match self {
            Self::Itself(name) => typed(name),
            Self::Int(STATE) => STATE.to_string(),
            Self::Int(_) => "Int".to_string(),
            Self::Bool => "Bool".to_string(),
            Self::Char => "Char".to_string(),
            Self::Text(Units::Bytes) => "(List Int)".to_string(),
            Self::Text(Units::Characters) => "(List Char)".to_string(),
            Self::Unit | Self::Never | Self::Opaque(_) | Self::Function(_) | Self::Open(_) => {
                "Unit".to_string()
            }
            Self::Option(inner) => format!("(Option {})", inner.lean()),
            Self::Result(good, bad) => format!("(Lang.Result {} {})", good.lean(), bad.lean()),
            Self::List(inner) | Self::Array(inner, _) | Self::Set(inner, _) => {
                format!("(List {})", inner.lean())
            }
            Self::Map(key, held, _) => format!("(List ({} × {}))", key.lean(), held.lean()),
            Self::Tuple(parts) => {
                let parts: Vec<String> = parts.iter().map(Self::lean).collect();
                format!("({})", parts.join(" × "))
            }
            Self::Shape(shape) if shape.arguments.is_empty() => typed(&shape.name),
            Self::Shape(shape) => {
                let types: Vec<String> = shape.arguments.iter().map(Self::lean).collect();
                format!("({} {})", typed(&shape.name), types.join(" "))
            }
            Self::Outside(name) | Self::Parameter(name) => name.to_string(),
            Self::Named(_, inner) => inner.lean(),
        }
    }

    pub(super) fn fits(&self, value: &str, depth: usize) -> Option<String> {
        match self {
            Self::Int(name) if width_of(name).is_some() => Some(format!("({name} {value}).isSome")),
            Self::Named(_, inner) => inner.fits(value, depth),
            Self::Text(Units::Bytes) => Some(format!(
                "{value}.all (fun x{depth} => (u8 x{depth}).isSome)"
            )),
            Self::Option(inner) | Self::List(inner) => {
                let item = format!("x{depth}");
                let inner = inner.fits(&item, depth + 1)?;
                Some(format!("{value}.all (fun {item} => {inner})"))
            }
            Self::Array(inner, size) => {
                let length = format!("{value}.length == {size}");
                let item = format!("x{depth}");
                Some(match inner.fits(&item, depth + 1) {
                    Some(inner) => format!("{length} && {value}.all (fun {item} => {inner})"),
                    None => length,
                })
            }
            Self::Set(inner, _) => {
                let order = format!("(Lang.inOrder {value})");
                Some(match Self::List(inner.clone()).fits(value, depth) {
                    Some(inner) => format!("{order} && {inner}"),
                    None => order,
                })
            }
            Self::Map(key, held, _) => {
                let order = format!("(Lang.inOrder ({value}.map (·.1)))");
                let pair = Self::Tuple(vec![(**key).clone(), (**held).clone()]);
                Some(match Self::List(Box::new(pair)).fits(value, depth) {
                    Some(inner) => format!("{order} && {inner}"),
                    None => order,
                })
            }
            Self::Result(good, bad) => {
                let item = format!("x{depth}");
                let parts: Vec<String> = [("good", good), ("bad", bad)]
                    .into_iter()
                    .filter_map(|(side, ty)| {
                        let inner = ty.fits(&item, depth + 1)?;
                        Some(format!("(Lang.{side} {value}).all (fun {item} => {inner})"))
                    })
                    .collect();
                (!parts.is_empty()).then(|| parts.join(" && "))
            }
            Self::Tuple(parts) => {
                let parts: Vec<String> = parts
                    .iter()
                    .enumerate()
                    .filter_map(|(at, part)| part.fits(&projection(value, at, parts.len()), depth))
                    .collect();
                (!parts.is_empty()).then(|| parts.join(" && "))
            }
            Self::Parameter(name) => Some(format!("(fits{name} {value})")),
            Self::Itself(name) => Some(format!("({}.fits {value})", typed(name))),
            Self::Shape(shape) if !shape.arguments.is_empty() => {
                let item = format!("x{depth}");
                let types = shape.arguments.iter();
                let tests: Vec<String> = types
                    .map(|ty| match ty.fits(&item, depth + 1) {
                        Some(test) => format!("(fun {item} => {test})"),
                        None => "(fun _ => true)".to_string(),
                    })
                    .collect();
                Some(format!(
                    "({}fits {} {value})",
                    shape.prefix(),
                    tests.join(" ")
                ))
            }
            Self::Shape(shape) => self
                .bounded()
                .then(|| format!("({}fits {value})", shape.prefix())),
            _ => None,
        }
    }

    pub(super) fn is_circular(&self) -> bool {
        match self {
            Self::Shape(shape) => shape.is_circular(),
            Self::Option(inner)
            | Self::List(inner)
            | Self::Array(inner, _)
            | Self::Named(_, inner) => inner.is_circular(),
            Self::Tuple(parts) => parts.iter().any(Self::is_circular),
            _ => false,
        }
    }

    pub(super) fn holds_outside(&self) -> bool {
        match self {
            Self::Outside(_) => true,
            Self::Option(inner)
            | Self::List(inner)
            | Self::Array(inner, _)
            | Self::Set(inner, _)
            | Self::Named(_, inner) => inner.holds_outside(),
            Self::Result(a, b) | Self::Map(a, b, _) => a.holds_outside() || b.holds_outside(),
            Self::Tuple(parts) => parts.iter().any(Self::holds_outside),
            Self::Shape(shape) => {
                let mut fields = shape.variants.iter().flat_map(|variant| &variant.fields);
                fields.any(|(_, ty)| ty.holds_outside())
            }
            _ => false,
        }
    }

    pub(super) fn holds_itself(&self) -> bool {
        match self {
            Self::Itself(_) => true,
            Self::Option(inner)
            | Self::List(inner)
            | Self::Array(inner, _)
            | Self::Set(inner, _)
            | Self::Named(_, inner) => inner.holds_itself(),
            Self::Result(a, b) | Self::Map(a, b, _) => a.holds_itself() || b.holds_itself(),
            Self::Tuple(parts) => parts.iter().any(Self::holds_itself),
            Self::Shape(shape) => shape.arguments.iter().any(Self::holds_itself),
            _ => false,
        }
    }

    pub(super) fn ordered(&self) -> bool {
        match self {
            Self::Int(_) | Self::Bool | Self::Char | Self::Text(Units::Characters) => true,
            Self::List(inner) => inner.ordered(),
            _ => false,
        }
    }

    /// Whether Lean can derive an order of the values, with the types that need one in `found`. It is
    /// the order of the language when `same` holds. Otherwise it only tells two values apart.
    pub(super) fn derives_order(&self, same: bool, found: &mut BTreeSet<String>) -> bool {
        match self {
            Self::Option(inner) | Self::List(inner) | Self::Array(inner, _) => {
                inner.derives_order(same, found)
            }
            Self::Tuple(parts) => {
                found.insert(PAIR.to_string());
                parts.len() > 1 && parts.iter().all(|part| part.derives_order(same, found))
            }
            Self::Shape(shape) => {
                found.insert(shape.name.clone());
                let derived = if same { shape.ordered } else { shape.equal };
                let mut fields = shape.variants.iter().flat_map(|variant| &variant.fields);
                derived
                    && shape.hidden.is_empty()
                    && shape.lends.is_empty()
                    && !shape.is_circular()
                    && shape.parameters.is_empty()
                    && fields.all(|(_, ty)| ty.derives_order(same, found))
            }
            _ => self.ordered(),
        }
    }

    pub(super) fn sized(&self) -> bool {
        match self {
            Self::Array(..) | Self::Set(..) | Self::Map(..) | Self::Parameter(_) => true,
            Self::Shape(shape) if !shape.arguments.is_empty() => true,
            Self::Option(inner) | Self::List(inner) | Self::Named(_, inner) => inner.sized(),
            Self::Result(good, bad) => good.sized() || bad.sized(),
            Self::Tuple(parts) => parts.iter().any(Self::sized),
            Self::Shape(shape) => {
                let mut fields = shape.variants.iter().flat_map(|variant| &variant.fields);
                fields.any(|(_, ty)| ty.sized())
            }
            _ => false,
        }
    }

    pub(super) fn bounded(&self) -> bool {
        if self.sized() {
            return true;
        }
        let mut widths = Vec::new();
        self.widths(&mut widths);
        widths.into_iter().any(|name| width_of(name).is_some())
    }

    pub(super) fn equal(&self) -> bool {
        match self {
            Self::Option(inner)
            | Self::List(inner)
            | Self::Array(inner, _)
            | Self::Set(inner, _)
            | Self::Named(_, inner) => inner.equal(),
            Self::Result(good, bad) | Self::Map(good, bad, _) => good.equal() && bad.equal(),
            Self::Tuple(parts) => parts.iter().all(Self::equal),
            Self::Shape(shape) => {
                shape.equal
                    && shape
                        .variants
                        .iter()
                        .flat_map(|variant| &variant.fields)
                        .all(|(_, ty)| ty.equal())
            }
            Self::Opaque(name) => ONE_VALUE.contains(name),
            Self::Outside(_) | Self::Function(_) => false,
            _ => true,
        }
    }

    pub(super) fn hidden(&self) -> Option<&str> {
        match self {
            Self::Option(inner)
            | Self::List(inner)
            | Self::Array(inner, _)
            | Self::Set(inner, _)
            | Self::Named(_, inner) => inner.hidden(),
            Self::Result(good, bad) | Self::Map(good, bad, _) => {
                good.hidden().or_else(|| bad.hidden())
            }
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
            Self::Named(_, inner) => return inner.zero(),
            Self::List(_) | Self::Text(_) | Self::Set(..) | Self::Map(..) => "[]".to_string(),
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
            Self::Option(inner)
            | Self::List(inner)
            | Self::Array(inner, _)
            | Self::Set(inner, _)
            | Self::Named(_, inner) => {
                inner.widths(found);
            }
            Self::Result(good, bad) | Self::Map(good, bad, _) => {
                good.widths(found);
                bad.widths(found);
            }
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
            Self::List(inner) if number == 0 && inner.holds_itself() => "[]".to_string(),
            Self::Option(inner) if number == 0 && inner.holds_itself() => "none".to_string(),
            Self::Itself(_) => ITSELF.to_string(),
            Self::Outside(name) => format!("({name}.mk {number})"),
            Self::Int(_) => number.to_string(),
            Self::Text(_) if !text.is_empty() => text.to_string(),
            Self::Text(_) if number == 0 => "[]".to_string(),
            Self::Text(Units::Bytes) => "[97, 49]".to_string(),
            Self::Text(Units::Characters) => "['a', '1']".to_string(),
            Self::Char => format!("'{}'", if number == 0 { 'a' } else { '1' }),
            Self::Bool => (number > 0).to_string(),
            Self::Named(_, inner) => inner.sample(number, text),
            Self::Option(inner) => match inner.as_ref() {
                Self::Option(_) => format!("some ({})", inner.sample(number, text)),
                _ => format!("some {}", inner.sample(number, text)),
            },
            Self::Result(_, bad) if number == 0 => {
                format!("(Lang.Result.error {})", bad.sample(number, text))
            }
            Self::Result(good, _) => format!("(Lang.Result.ok {})", good.sample(number, text)),
            Self::List(inner) => format!("[{}]", inner.sample(number, text)),
            Self::Set(inner, _) => {
                let parts = [0, number].map(|number| inner.sample(number, text));
                format!("(Lang.setOf [{}])", parts.join(", "))
            }
            Self::Map(key, held, _) => {
                let part =
                    |at| format!("({}, {})", key.sample(at, text), held.sample(number, text));
                format!("(Lang.mapOf [{}, {}])", part(0), part(number))
            }
            Self::Array(inner, size) if *size > 64 => {
                format!("(List.replicate {size} {})", inner.sample(number, text))
            }
            Self::Array(inner, size) => {
                let part = |at: usize| u8::try_from(at % 60).unwrap_or(0);
                let parts = (0..*size).map(|at| inner.sample(number * (1 + part(at)), text));
                format!("[{}]", parts.collect::<Vec<_>>().join(", "))
            }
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
                let variant = shape.drawn(usize::from(number));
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
                if held.contains(ITSELF) {
                    held =
                        held.replace(ITSELF, &self.sample(number.min(3).saturating_sub(1), text));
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
