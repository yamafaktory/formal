//! Which places hold an iterator. A model holds an iterator as the list of what is left of it, so a
//! loop over a lent one has to take each item out of it.

use tree_sitter::Node;

use super::translate::{
    Outcome,
    Translator,
    refusal,
};

const LISTS: [&str; 14] = [
    "BTreeMap",
    "BTreeSet",
    "BinaryHeap",
    "Box<[",
    "HashMap",
    "HashSet",
    "IndexMap",
    "IndexSet",
    "Option",
    "SmallVec",
    "String",
    "Vec",
    "VecDeque",
    "[",
];

const MAKES_LIST: [&str; 5] = ["collect", "into_bytes", "to_owned", "to_string", "to_vec"];

const MAKES_ITERATOR: [&str; 32] = [
    "bytes",
    "chain",
    "char_indices",
    "chars",
    "chunks",
    "chunks_exact",
    "cloned",
    "copied",
    "drain",
    "enumerate",
    "filter",
    "filter_map",
    "flat_map",
    "flatten",
    "into_iter",
    "iter",
    "keys",
    "lines",
    "map",
    "peekable",
    "rev",
    "rsplit",
    "skip",
    "skip_while",
    "split",
    "split_ascii_whitespace",
    "split_whitespace",
    "splitn",
    "take",
    "take_while",
    "values",
    "windows",
];

const ITERATORS: [&str; 17] = [
    "Bytes",
    "CharIndices",
    "Chars",
    "Chunks",
    "DoubleEndedIterator",
    "Drain",
    "Enumerate",
    "ExactSizeIterator",
    "IntoIter",
    "Iter",
    "Iterator",
    "Lines",
    "Peekable",
    "Rev",
    "Split",
    "SplitWhitespace",
    "Windows",
];

/// What a place holds, as far as the code around it tells.
pub(super) struct Held {
    pub(super) turns: Option<bool>,
    pub(super) lent: bool,
}

fn unlent(text: &str) -> (&str, bool) {
    let Some(rest) = text.trim().strip_prefix('&') else {
        return (text.trim(), false);
    };
    let mut rest = rest.trim_start();
    if rest.starts_with('\'') {
        rest = rest
            .split_once(' ')
            .map_or("", |(_, rest)| rest.trim_start());
    }
    match rest.strip_prefix("mut ") {
        Some(rest) => (rest.trim(), true),
        None => (rest, false),
    }
}

fn head(text: &str) -> &str {
    let end = text.find('<').unwrap_or(text.len());
    text[..end].rsplit("::").next().unwrap_or(text).trim()
}

impl<'t> Translator<'_, 't> {
    pub(super) fn held_by(&self, node: Node<'t>) -> Held {
        let node = self.syntax.plain(node);
        let unknown = Held {
            turns: None,
            lent: false,
        };
        let Some(form) = self.syntax.form(node) else {
            return unknown;
        };
        match form.kind {
            "name" => self.declared_by(node),
            "get" => {
                let name = form.part("name").map_or("", |name| self.syntax.text(name));
                self.field_by(name).unwrap_or(unknown)
            }
            "part" | "item" | "slice" => Held {
                turns: (form.kind != "part").then_some(false),
                lent: false,
            },
            _ => unknown,
        }
    }

    fn field_by(&self, name: &str) -> Option<Held> {
        let mut found = Vec::new();
        self.fields_named(self.syntax.root, name, &mut found);
        let mut held = found.iter().map(|ty| self.typed_by(*ty));
        let first = held.next()?;
        held.all(|other| other.turns == first.turns && other.lent == first.lent)
            .then_some(first)
    }

    fn fields_named(&self, node: Node<'t>, name: &str, found: &mut Vec<Node<'t>>) {
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if child.kind() == "field_declaration"
                && let (Some(held), Some(ty)) = (
                    child.child_by_field_name("name"),
                    child.child_by_field_name("type"),
                )
                && self.syntax.text(held) == name
            {
                found.push(ty);
            }
            self.fields_named(child, name, found);
        }
    }

    fn typed_by(&self, ty: Node<'t>) -> Held {
        let (text, lent) = unlent(self.syntax.text(ty));
        let own = LISTS
            .iter()
            .any(|list| head(text) == *list || list.ends_with('[') && text.starts_with(list));
        let bounded = text.strip_prefix("impl ").or(text.strip_prefix("dyn "));
        let bound = match bounded {
            Some(bound) => Some(bound.to_string()),
            None => self.bound_of(ty, text),
        };
        let turns = bound.map_or(ITERATORS.contains(&head(text)), |bound| {
            bound
                .split('+')
                .any(|bound| ITERATORS.contains(&head(bound.trim())))
        });
        Held {
            turns: (own || turns).then_some(turns),
            lent,
        }
    }

    /// The bounds that the function or the type around `node` gives the parameter `name`.
    fn bound_of(&self, node: Node<'t>, name: &str) -> Option<String> {
        let mut around = std::iter::successors(node.parent(), Node::parent);
        around.find_map(|held| {
            let list = held.child_by_field_name("type_parameters")?;
            let mut cursor = held.walk();
            let clause = held
                .named_children(&mut cursor)
                .find(|child| child.kind() == "where_clause");
            let mut bounds = Vec::new();
            for list in [Some(list), clause].into_iter().flatten() {
                let mut cursor = list.walk();
                for child in list.named_children(&mut cursor) {
                    let part = |field| child.child_by_field_name(field);
                    let is = part("name").or(part("left"));
                    if is.is_some_and(|is| self.syntax.text(is) == name) {
                        bounds.extend(part("bounds").map(|held| self.syntax.text(held)));
                    }
                }
            }
            let joined = bounds
                .iter()
                .map(|bound| bound.trim_start_matches(':'))
                .collect::<Vec<_>>()
                .join("+");
            (!joined.is_empty()).then_some(joined)
        })
    }

    fn declared_by(&self, node: Node<'t>) -> Held {
        let name = self.syntax.text(node);
        let mut unknown = Held {
            turns: None,
            lent: false,
        };
        let mut below = node;
        while let Some(above) = below.parent() {
            let mut cursor = above.walk();
            let before: Vec<Node<'t>> = above
                .named_children(&mut cursor)
                .take_while(|child| child.start_byte() < below.start_byte())
                .collect();
            for held in before.into_iter().rev() {
                if held.kind() != "let_declaration" {
                    continue;
                }
                let Some(pattern) = held.child_by_field_name("pattern") else {
                    continue;
                };
                let mut names = Vec::new();
                self.leaves(pattern, &mut names);
                if self.syntax.text(pattern) != name && !names.contains(&name) {
                    continue;
                }
                if self.syntax.text(pattern) != name {
                    return unknown;
                }
                if let Some(ty) = held.child_by_field_name("type") {
                    return self.typed_by(ty);
                }
                let value = held.child_by_field_name("value");
                return value.map_or(unknown, |value| self.value_made_by(value));
            }
            if matches!(above.kind(), "function_item" | "closure_expression")
                && let Some(list) = above.child_by_field_name("parameters")
            {
                let mut cursor = list.walk();
                for held in list.named_children(&mut cursor) {
                    let pattern = held.child_by_field_name("pattern");
                    if pattern.is_some_and(|held| self.syntax.text(held) == name)
                        && let Some(ty) = held.child_by_field_name("type")
                    {
                        return self.typed_by(ty);
                    }
                }
                if above.kind() == "function_item" {
                    break;
                }
            }
            below = above;
        }
        unknown.lent = self.frame.lent.contains(&name);
        unknown
    }

    fn value_made_by(&self, value: Node<'t>) -> Held {
        let known = |turns| Held {
            turns: Some(turns),
            lent: false,
        };
        let unknown = Held {
            turns: None,
            lent: false,
        };
        let part = |name: &str| value.child_by_field_name(name);
        match value.kind() {
            "array_expression" | "string_literal" => known(false),
            "identifier" | "field_expression" => self.held_by(value),
            "macro_invocation" => {
                let name = part("macro").map_or("", |name| self.syntax.text(name));
                if matches!(name, "vec" | "format") {
                    known(false)
                } else {
                    unknown
                }
            }
            "reference_expression" => {
                let lent = unlent(self.syntax.text(value)).1;
                let inner = part("value").map(|inner| self.held_by(inner));
                inner.map_or(unknown, |inner| Held {
                    lent: lent || inner.lent,
                    ..inner
                })
            }
            "call_expression" => {
                let Some(function) = part("function") else {
                    return unknown;
                };
                if let Some(name) = function.child_by_field_name("field") {
                    let name = self.syntax.text(name);
                    if let [own, others @ ..] = self.syntax.named("function", name).as_slice() {
                        let ty = own.child_by_field_name("return_type");
                        return ty
                            .filter(|_| others.is_empty())
                            .map_or(unknown, |ty| self.typed_by(ty));
                    }
                    if MAKES_LIST.contains(&name) {
                        return known(false);
                    }
                    if MAKES_ITERATOR.contains(&name) {
                        return known(true);
                    }
                    return unknown;
                }
                let path = self.syntax.text(function);
                let last = path.rsplit("::").next().unwrap_or(path);
                if let [own] = self.syntax.named("function", last).as_slice() {
                    let ty = own.child_by_field_name("return_type");
                    return ty.map_or(unknown, |ty| self.typed_by(ty));
                }
                let owner = path.rsplit_once("::").map_or("", |(owner, _)| owner);
                if LISTS.contains(&head(owner)) {
                    known(false)
                } else {
                    unknown
                }
            }
            _ => unknown,
        }
    }

    /// Refuses a call that uses up a lent iterator, because the place that it comes from moves too.
    pub(super) fn uses_up(&self, node: Node<'t>, receiver: Node<'t>) -> Outcome<()> {
        if !self.checked() {
            return Ok(());
        }
        let plain = self.syntax.plain(receiver);
        let lent = self
            .syntax
            .form(plain)
            .filter(|form| form.kind == "lent")
            .and_then(|form| form.part("value"));
        let held = self.held_by(lent.unwrap_or(plain));
        let is_lent = held.lent || lent.is_some_and(|_| self.can_write(plain));
        if is_lent && held.turns != Some(false) {
            return Err(refusal(
                node,
                "formal does not follow an iterator that a call moves forward",
            ));
        }
        Ok(())
    }
}
