//! The types of a large model that no code in it reads. A structure of a server can hold a hundred
//! others, and a function reads a few of them. The rest would fill the model and say nothing about
//! the function. Such a type becomes a number that stands for its content, so two values are still
//! equal when they hold the same content.

use std::{
    collections::{
        BTreeSet,
        HashMap,
        HashSet,
    },
    fmt::Write as _,
    rc::Rc,
};

use super::{
    foreign::Foreign,
    holes::Hole,
    lean::{
        Definition,
        Table,
        escaped,
        typed,
    },
    shapes::Shape,
    types::Type,
};

/// The number of types from which a model leaves out the content that nothing reads.
const MANY: usize = 40;

pub(super) struct Closed {
    names: HashSet<String>,
    kept: HashMap<String, Type>,
    named: HashSet<String>,
}

/// The words of `text`, each with the dot before it.
fn words_of(text: &str) -> HashSet<&str> {
    let mut found = HashSet::new();
    let part = |letter: char| letter.is_alphanumeric() || "_'«»".contains(letter);
    let mut start = None;
    for (at, letter) in text.char_indices().chain([(text.len(), ' ')]) {
        match (start, part(letter)) {
            (None, true) => start = Some(at),
            (Some(from), false) => {
                let from: usize = from;
                found.insert(&text[from..at]);
                if text[..from].ends_with('.') {
                    found.insert(&text[from - 1..at]);
                }
                start = None;
            }
            _ => {}
        }
    }
    found
}

/// The names of the types in `ty` and in their fields.
fn inside(ty: &Type, found: &mut Vec<String>) {
    if let Type::Shape(shape) = ty {
        if found.contains(&shape.name) {
            return;
        }
        found.push(shape.name.clone());
        let fields = shape.variants.iter().flat_map(|variant| &variant.fields);
        fields.for_each(|(_, ty)| inside(ty, found));
        shape.arguments.iter().for_each(|ty| inside(ty, found));
        return;
    }
    ty.with_parts(&mut |part| {
        inside(part, found);
        Some(part.clone())
    });
}

/// Whether `ty` has so few values that three of them always hold two equal ones. An `id` would tell
/// them all apart.
fn is_few(ty: &Type, known: &mut HashMap<String, bool>) -> bool {
    match ty {
        Type::Unit | Type::Bool => true,
        Type::Option(inner) => is_few(inner, known),
        Type::Tuple(parts) => parts.iter().all(|ty| is_few(ty, known)),
        Type::Shape(shape) => {
            if let Some(few) = known.get(&shape.name) {
                return *few;
            }
            known.insert(shape.name.clone(), false);
            let mut fields = shape.variants.iter().flat_map(|variant| &variant.fields);
            let few = fields.all(|(_, ty)| is_few(ty, known));
            known.insert(shape.name.clone(), few);
            few
        }
        _ => false,
    }
}

impl Closed {
    /// The types in `types` whose content no line of `definitions` reads or makes.
    pub(super) fn new(
        (tables, definitions): (&[Table], &[Definition]),
        types: &[(String, Type)],
        keyed: &BTreeSet<String>,
    ) -> Option<Closed> {
        if types.len() < MANY {
            return None;
        }
        let mut text = String::new();
        for table in tables {
            let _ = writeln!(text, "{} {}", table.ty, table.text);
        }
        for (_, line) in definitions.iter().flat_map(|held| &held.lines) {
            let _ = writeln!(text, "{line}");
        }
        let words = words_of(&text);
        let entry = definitions.last()?;
        let mut shown = Vec::new();
        entry.result.shape_names(&mut shown);
        for (_, ty) in &entry.parameters {
            ty.shape_names(&mut shown);
        }
        let mut made = Vec::new();
        for line in text.lines().filter(|line| line.contains('⟨')) {
            let named = words_of(line);
            for (_, ty) in types {
                if let Type::Shape(shape) = ty
                    && named.contains(typed(&shape.name).as_str())
                {
                    inside(ty, &mut made);
                }
            }
        }
        let mut few = HashMap::new();
        let mut has_few = |ty: &Type| is_few(ty, &mut few);
        let reads = |shape: &Shape| {
            let own = typed(&shape.name);
            let mut variants = shape.variants.iter();
            let read = |name: &str| words.contains(format!(".{}", escaped(name)).as_str());
            text.contains(&shape.prefix())
                || text.contains(&format!("}} : {own})"))
                || variants.any(|variant| {
                    !shape.record && read(&variant.name)
                        || variant.fields.iter().any(|(name, _)| {
                            read(name) || shape.record && words.contains(escaped(name).as_str())
                        })
                })
        };
        let closed = types.iter().filter_map(|(_, ty)| match ty {
            Type::Shape(shape)
                if shape.parameters.is_empty()
                    && shape.arguments.is_empty()
                    && !shown.contains(&shape.name)
                    && !made.contains(&shape.name)
                    && !keyed.contains(&shape.name)
                    && !reads(shape)
                    && !has_few(ty) =>
            {
                Some(shape.name.clone())
            }
            _ => None,
        });
        Some(Closed {
            names: closed.collect(),
            kept: HashMap::new(),
            named: HashSet::new(),
        })
    }

    fn ty(&mut self, ty: &Type) -> Type {
        let Type::Shape(shape) = ty else {
            let inner = ty.with_parts(&mut |part| Some(self.ty(part)));
            return inner.unwrap_or_else(|| ty.clone());
        };
        if self.names.contains(&shape.name) {
            return Type::Outside(typed(&shape.name).into());
        }
        if shape.arguments.is_empty()
            && let Some(known) = self.kept.get(&shape.name)
        {
            return known.clone();
        }
        let inner = shape.with_types(&mut |part| Some(self.ty(part)));
        let inner = inner.map_or_else(|| ty.clone(), |shape| Type::Shape(Rc::new(shape)));
        if shape.arguments.is_empty() {
            self.kept.insert(shape.name.clone(), inner.clone());
        }
        inner
    }

    pub(super) fn definitions(&mut self, all: &[Definition]) -> Vec<Definition> {
        let mut all = all.to_vec();
        for held in &mut all {
            held.result = self.ty(&held.result);
            for (_, ty) in &mut held.parameters {
                *ty = self.ty(ty);
            }
        }
        all
    }

    pub(super) fn calls(&mut self, all: &[Foreign]) -> Vec<Foreign> {
        let each = |held: &Foreign| held.with_types(&mut |ty| self.ty(ty));
        all.iter().map(each).collect()
    }

    pub(super) fn holes(&mut self, all: &[Hole]) -> Vec<Hole> {
        let each = |held: &Hole| held.with_types(&mut |ty| self.ty(ty));
        all.iter().map(each).collect()
    }

    /// The types that `text` and the types after them still name.
    pub(super) fn types(&mut self, all: &[(String, Type)], text: &str) -> Vec<(String, Type)> {
        let mut named: HashSet<String> = words_of(text).iter().map(ToString::to_string).collect();
        let mut kept = Vec::new();
        for (key, ty) in all.iter().rev() {
            let ty = self.ty(ty);
            if let Type::Shape(shape) = &ty {
                let own = typed(&shape.name);
                if !own.contains('.') && !named.contains(&own) {
                    continue;
                }
                let fields = shape.variants.iter().flat_map(|variant| &variant.fields);
                for (_, ty) in fields {
                    named.extend(words_of(&ty.lean()).iter().map(ToString::to_string));
                }
            }
            kept.push((key.clone(), ty));
        }
        kept.reverse();
        self.names.retain(|name| named.contains(&typed(name)));
        self.kept.clear();
        self.named = named;
        kept
    }

    pub(super) fn outside(&self, all: &[(String, String)]) -> Vec<(String, String)> {
        let named = |(name, _): &&(String, String)| self.named.contains(name);
        all.iter().filter(named).cloned().collect()
    }

    pub(super) fn declarations(&self) -> String {
        let mut names: Vec<String> = self.names.iter().map(|name| typed(name)).collect();
        names.sort();
        let mut text = String::new();
        for name in names {
            let _ = write!(
                text,
                "/-- Nothing here reads what a value of this type holds, so `id` stands for it. \
                 -/\nstructure {name} where\n  id : Nat\n  deriving DecidableEq, Repr, \
                 Inhabited\n\n"
            );
        }
        text
    }
}
