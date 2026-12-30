//! The names that a text declares and imports. A pass over the whole project asks for them at each
//! call, so formal reads the text for them once.

use std::{
    collections::HashSet,
    sync::OnceLock,
};

const KINDS: [&str; 7] = ["fn", "struct", "enum", "union", "trait", "mod", "type"];

pub(super) struct Named<'s> {
    source: &'s str,
    declared: OnceLock<HashSet<(&'static str, &'s str)>>,
    imported: OnceLock<HashSet<&'s str>>,
}

fn is_word(letter: char) -> bool {
    letter.is_alphanumeric() || letter == '_'
}

impl<'s> Named<'s> {
    pub(super) fn of(source: &'s str) -> Self {
        Self {
            source,
            declared: OnceLock::new(),
            imported: OnceLock::new(),
        }
    }

    /// Whether the text declares `name` with one of the words `kinds`.
    pub(super) fn declares(&self, kinds: &[&'static str], name: &str) -> bool {
        let declared = self.declared.get_or_init(|| {
            let of = |kind: &'static str| {
                let word = format!("{kind} ");
                let ends = self.source.match_indices(&word);
                let ends: Vec<usize> = ends.map(|(at, word)| at + word.len()).collect();
                ends.into_iter().map(move |at| {
                    let rest = &self.source[at..];
                    let name = rest.split(|letter| !is_word(letter)).next();
                    (kind, name.unwrap_or_default())
                })
            };
            KINDS.into_iter().flat_map(of).collect()
        });
        kinds.iter().any(|kind| declared.contains(&(*kind, name)))
    }

    /// Whether a `use` of the text brings `name` in.
    pub(super) fn imports(&self, name: &str) -> bool {
        let imported = self.imported.get_or_init(|| {
            let uses = self.source.split("use ").skip(1);
            uses.filter_map(|rest| rest.split(';').next())
                .flat_map(|path| path.split(|letter| !is_word(letter)))
                .collect()
        });
        imported.contains(name)
    }
}

#[cfg(test)]
mod tests {
    use super::Named;

    #[test]
    fn a_name_counts_only_as_a_whole_word_after_its_kind() {
        let named = Named::of("struct Point;\nfn point_at() {}\nmod a { type Id = u8; }");
        assert!(named.declares(&["struct", "enum"], "Point"));
        assert!(named.declares(&["type"], "Id"));
        assert!(!named.declares(&["fn"], "point"));
        assert!(!named.declares(&["fn"], "Point"));
    }

    #[test]
    fn an_import_ends_at_its_semicolon() {
        let named = Named::of("use std::{mem::take, fmt};\nlet other = 1;");
        assert!(named.imports("take") && named.imports("fmt"));
        assert!(!named.imports("other"));
    }
}
