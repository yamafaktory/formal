//! The names and types that no file here holds.

use tree_sitter::Node;

use super::{
    asked::FLOATS,
    foreign::plain,
    lean::{
        escaped,
        marked_apart,
        typed,
    },
    locks::guarded,
    modules::ORDERS,
    outside::WITH,
    shared::is_plain_type,
    translate::Translator,
    types::{
        Type,
        width_of,
    },
};

const PRELUDE: [&str; 6] = ["Box", "Option", "Result", "String", "Vec", "str"];

pub(super) const UNSIZED: &str = "dyn ";

const UNKNOWN_TYPE: &str = "the unknown type";

impl<'t> Translator<'_, 't> {
    /// Whether the code names something of its own that formal cannot reach, such as a type that a
    /// macro makes, or a module that only another build has.
    pub(super) fn is_missing(&self, path: &str) -> bool {
        let base = path.split('<').next().unwrap_or(path).trim();
        let mut words = base.trim_end_matches("::").split("::");
        let letters = |word: &str| {
            word.chars()
                .all(|held| held.is_alphanumeric() || held == '_')
        };
        let first = base.split("::").next().unwrap_or(base);
        let given = |word: &str| self.generics.iter().any(|(held, _)| *held == word);
        let known = PRELUDE.contains(&first) || width_of(first).is_some() || self.knows(base);
        let kinds = [
            "record",
            "choice",
            "alias",
            "shortened",
            "unlike",
            "function",
            "constant",
            "global",
        ];
        !known
            && !matches!(first, "Self" | "")
            && words.all(|word| letters(word) && !word.is_empty() && !given(word))
            && self.look(&kinds, base).is_empty()
    }

    pub(super) fn is_outside(&self, path: &str) -> bool {
        let path = path.trim_start_matches("::");
        let base = path.split('<').next().unwrap_or(path).trim();
        let first = base.split("::").next().unwrap_or(base);
        let word = |word: &str| {
            !word.is_empty()
                && word
                    .chars()
                    .all(|letter| letter.is_alphanumeric() || letter == '_')
        };
        let given = |name: &str| self.generics.iter().any(|(held, _)| *held == name);
        if !base.trim_end_matches("::").split("::").all(word)
            || matches!(first, "crate" | "self" | "super" | "Self")
            || width_of(first).is_some()
            || ORDERS.contains(&base)
            || path
                .split(|letter: char| !(letter.is_alphanumeric() || letter == '_'))
                .any(|word| given(word) || word == "Self" || word == "impl" || word == "fn")
        {
            return false;
        }
        let kinds = [
            "record",
            "choice",
            "alias",
            "shortened",
            "unlike",
            "function",
            "constant",
            "global",
        ];
        let own = !self.look(&kinds, base).is_empty() || !self.look(&kinds, first).is_empty();
        if own || self.syntax.is_own_module(&self.from, first) {
            return false;
        }
        match self.syntax.imported(&self.from, first) {
            Some(whole) => {
                let root = whole.split("::").next().unwrap_or_default().to_string();
                !matches!(root.as_str(), "crate" | "self" | "super")
                    && !self.syntax.is_own_module(&self.from, &root)
            }
            None => {
                base.contains("::")
                    && (PRELUDE.contains(&first)
                        || first.starts_with(|letter: char| letter.is_lowercase()))
            }
        }
    }

    pub(super) fn whole_path(&self, path: &str) -> String {
        let path = path.trim_start_matches("::");
        let (first, rest) = match path.find("::") {
            Some(at) => path.split_at(at),
            None => path.split_at(path.find('<').unwrap_or(path.len())),
        };
        match self.syntax.imported(&self.from, first) {
            Some(found) => format!("{found}{rest}"),
            None => path.to_string(),
        }
    }

    pub(super) fn outside_type(&mut self, node: Node<'t>) -> Option<Type> {
        let text = self.syntax.text(node).trim_start_matches('&').trim();
        let known = matches!(
            node.kind(),
            "type_identifier" | "scoped_type_identifier" | "generic_type"
        );
        let kinds = ["pointer_type", "macro_invocation"];
        let plain = kinds.contains(&node.kind()) || FLOATS.contains(&text);
        if self.reach.open && plain {
            return Some(self.foreign_type(text));
        }
        if self.reach.open
            && node.kind() == "array_type"
            && let Some(item) = node.child_by_field_name("element")
        {
            return self.ty(item).ok().map(|ty| Type::List(Box::new(ty)));
        }
        if self.reach.open && node.kind() == "dynamic_type" {
            return Some(self.foreign_type(text));
        }
        if !self.reach.open || !known || !self.is_outside(text) {
            return None;
        }
        let whole = self.whole_path(text);
        let head = whole.split('<').next().unwrap_or_default().trim_end();
        if head.rsplit("::").next() == Some("Result") {
            let arguments = node.child_by_field_name("type_arguments");
            let mut cursor = node.walk();
            let arguments: Vec<Node<'t>> =
                arguments.map_or_else(Vec::new, |held| held.named_children(&mut cursor).collect());
            let good = match arguments.as_slice() {
                [] => Type::Unit,
                [good, ..] => self.ty(*good).ok()?,
            };
            let bad = match arguments.as_slice() {
                [_, bad] => self.ty(*bad).ok()?,
                _ => self.foreign_type(&format!("{}Error", head.strip_suffix("Result")?)),
            };
            return Some(Type::Result(Box::new(good), Box::new(bad)));
        }
        self.note_lock(&whole, node);
        if let Some(inner) = guarded(&whole, node) {
            return self.ty(inner).ok();
        }
        Some(self.foreign_type(&whole))
    }

    pub(super) fn fault_of(&mut self, name: &str) -> Type {
        self.foreign_type(&format!("the fault of {name}"))
    }

    pub(super) fn foreign_type(&mut self, whole: &str) -> Type {
        let whole: String = whole.split_whitespace().collect::<Vec<_>>().join(" ");
        let found = self.outer_types.iter().find(|(_, held)| *held == whole);
        let name = found.map(|(name, _)| name.clone());
        let name = name.unwrap_or_else(|| {
            let mut name = typed(&plain(&whole));
            if whole.contains(UNKNOWN_TYPE) {
                name.push_str("_part");
            }
            let kinds = ["record", "choice", "alias"].iter();
            let own = kinds
                .flat_map(|kind| self.syntax.named(kind, &name))
                .count()
                > 0;
            if own {
                let written = escaped(&name);
                marked_apart(&mut name);
                if escaped(&name) == written {
                    marked_apart(&mut name);
                }
            }
            while self.outer_types.iter().any(|(held, _)| *held == name)
                || self.foreigners.iter().any(|held| held.name == name)
            {
                marked_apart(&mut name);
            }
            self.outer_types.push((name.clone(), whole));
            name
        });
        Type::Outside(name.into())
    }

    /// The unknown type that `name` stands for: a parameter of the code, or `Self`.
    pub(super) fn unknown_owner(&self, name: &str) -> Option<String> {
        let held = self.generics.iter().find(|(held, _)| *held == name);
        let own = self.frame.owner.as_ref().filter(|_| name == "Self");
        let Type::Outside(owner) = self.types.head(held.map(|(_, ty)| ty).or(own)?) else {
            return None;
        };
        let whole = self.outer_types.iter().find(|(held, _)| **held == *owner);
        whole.map(|(_, whole)| whole.clone())
    }

    pub(super) fn type_named(&self, text: &str) -> Option<Type> {
        let word = text
            .trim()
            .trim_start_matches('&')
            .trim_end_matches(';')
            .trim();
        Some(match word {
            "str" | "String" => Type::Text(self.units()),
            "char" => Type::Char,
            "bool" => Type::Bool,
            "()" => Type::Unit,
            _ => Type::Int(width_of(word)?.name),
        })
    }

    /// The signature of `name` in the trait of the code that `owner` stands for.
    fn signature_in(&self, owner: &str, name: &str) -> Option<&'t str> {
        let held = owner.strip_prefix("dyn ").unwrap_or(owner);
        let held = held.split('+').next()?.trim();
        let [own] = self.look(&["unlike"], held)[..] else {
            return None;
        };
        let text = self.syntax.text(own);
        let at = text.find(&format!("fn {name}("))?;
        let signature = &text[at..];
        Some(&signature[..signature.find([';', '{'])?])
    }

    /// The types that the trait of `owner` writes for the parameters of `name`, after the receiver.
    pub(super) fn wanted_by(&self, owner: &str, name: &str) -> Vec<&'t str> {
        let Some(signature) = self.signature_in(owner, name) else {
            return Vec::new();
        };
        let whole = signature.split("->").next().unwrap_or(signature);
        let inner = whole.split_once('(').map_or("", |(_, inner)| inner);
        let inner = inner.trim_end().strip_suffix(')').unwrap_or_default();
        let mut depth = 0;
        let parts = inner.split(|letter| {
            depth += i32::from("(<[".contains(letter)) - i32::from(")>]".contains(letter));
            letter == ',' && depth == 0
        });
        let parts = parts.skip(1).filter(|part| !part.trim().is_empty());
        parts
            .map(|part| part.split_once(':').map_or("", |(_, ty)| ty.trim()))
            .collect()
    }

    /// Whether the trait of `owner` writes an answer for `name` that cannot change another value.
    pub(super) fn answers_plainly(&self, owner: &str, name: &str) -> bool {
        let signature = self.signature_in(owner, name);
        signature.is_some_and(|signature| {
            let (_, gives) = signature.split_once("->").unwrap_or_default();
            is_plain_type(gives.split("where").next().unwrap_or(gives))
        })
    }

    pub(super) fn promised_by(&self, owner: &str, name: &str) -> Option<Type> {
        let signature = self.signature_in(owner, name)?;
        match signature.split_once("->") {
            Some((_, gives)) => self.type_named(gives),
            None => Some(Type::Unit),
        }
    }

    pub(super) fn stands_outside(&mut self, whole: &str) -> Option<Type> {
        if !self.reach.open {
            return None;
        }
        let ty = self.foreign_type(whole);
        if let Type::Outside(name) = &ty {
            self.unsized_ones.push(name.to_string());
        }
        Some(ty)
    }

    pub(super) fn fill_type(&mut self, ty: &Type, name: &str) {
        if !self.reach.open {
            return;
        }
        let mut left = Vec::new();
        self.types.unknowns(ty, &mut left);
        left.retain(|ty| !self.types.is_number(ty));
        for (at, part) in left.iter().enumerate() {
            let held = self.foreign_type(&format!("{name}{WITH}{UNKNOWN_TYPE} {at}"));
            self.types.unify(part, &held);
        }
    }
}
