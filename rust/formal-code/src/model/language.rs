//! What each language file says: the versions, the words formal knows and what it refuses.

use std::{
    collections::BTreeMap,
    sync::OnceLock,
};

use serde::Deserialize;
use tree_sitter::Query;

use crate::GRAMMARS;

pub(super) struct Files {
    pub(super) name: &'static str,
    syntax: &'static str,
    language: &'static str,
}

macro_rules! files {
    ($name:literal) => {
        Files {
            name: $name,
            syntax: include_str!(concat!("../../languages/", $name, "/syntax.scm")),
            language: include_str!(concat!("../../languages/", $name, "/language.toml")),
        }
    };
}

pub(super) const FILES: [Files; 3] = [files!("go"), files!("python"), files!("rust")];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Language {
    releases: Option<String>,
    checked: String,
    pub(super) versions: Vec<String>,
    pub(super) words: Vec<String>,
    outside: Vec<String>,
    later: Vec<String>,
    pub(super) refused: BTreeMap<String, Vec<String>>,
}

pub(super) struct Loaded {
    pub(super) query: Query,
    pub(super) language: Language,
}

impl Language {
    pub(super) fn reason(&self, kind: &str) -> Option<&str> {
        if self.later.iter().any(|held| held == kind) {
            return Some("formal does not translate this part of the language yet");
        }
        self.refused
            .iter()
            .find(|(_, kinds)| kinds.iter().any(|held| held == kind))
            .map(|(why, _)| why.as_str())
    }

    pub(super) fn age(&self, version: &str) -> Option<usize> {
        self.versions.iter().position(|held| held == version)
    }
}

pub(super) fn load(grammar: usize) -> Option<&'static Loaded> {
    static LOADED: [OnceLock<Loaded>; FILES.len()] = [const { OnceLock::new() }; FILES.len()];
    let at = FILES
        .iter()
        .position(|files| files.name == GRAMMARS[grammar].name)?;
    let files = &FILES[at];
    Some(LOADED[at].get_or_init(|| {
        Loaded {
            query: Query::new(&(GRAMMARS[grammar].language)(), files.syntax)
                .unwrap_or_else(|error| panic!("languages/{}/syntax.scm: {error}", files.name)),
            language: toml::from_str(files.language)
                .unwrap_or_else(|error| panic!("languages/{}/language.toml: {error}", files.name)),
        }
    }))
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    fn kinds(grammar: usize) -> (BTreeSet<&'static str>, BTreeSet<&'static str>) {
        let language = (GRAMMARS[grammar].language)();
        let mut named = BTreeSet::new();
        let mut words = BTreeSet::new();
        for id in 0..u16::try_from(language.node_kind_count()).expect("a small grammar") {
            let Some(kind) = language.node_kind_for_id(id) else {
                continue;
            };
            if !language.node_kind_is_visible(id) || matches!(kind, "end" | "ERROR") {
                continue;
            }
            if language.node_kind_is_named(id) {
                named.insert(kind);
            } else if kind.starts_with(|letter: char| letter.is_alphabetic() || letter == '_') {
                words.insert(kind);
            }
        }
        (named, words)
    }

    #[test]
    fn each_word_and_each_construct_is_translated_or_refused_with_a_reason() {
        let unsorted: Vec<String> = FILES.iter().filter_map(unsorted).collect();
        assert!(unsorted.is_empty(), "{}", unsorted.join("\n"));
    }

    #[test]
    fn each_language_names_the_newest_release_that_someone_checked() {
        for files in &FILES {
            let language: Language = toml::from_str(files.language).expect("a language file");
            let source = language.releases.as_deref().unwrap_or("endoflife.date/");
            assert!(
                source.starts_with("endoflife.date/") || source.starts_with("github.com/"),
                "{}: {source}",
                files.name
            );
            assert!(!language.checked.is_empty() && !language.versions.is_empty());
        }
    }

    fn unsorted(files: &Files) -> Option<String> {
        let grammar = GRAMMARS
            .iter()
            .position(|grammar| grammar.name == files.name)
            .expect("a grammar for each folder");
        let language = &load(grammar).expect("the files of the folder").language;
        let mut sorted: BTreeSet<&str> = files
            .syntax
            .split(|letter: char| !(letter.is_alphanumeric() || letter == '_'))
            .collect();
        let listed = || {
            language
                .refused
                .values()
                .flatten()
                .chain(&language.outside)
                .chain(&language.later)
                .map(String::as_str)
        };
        sorted.extend(language.words.iter().map(String::as_str).chain(listed()));
        let (named, words) = kinds(grammar);
        let every: BTreeSet<&str> = named.union(&words).copied().collect();
        println!(
            "{}: {} of {} kinds and words left for later",
            files.name,
            language.later.len(),
            every.len()
        );
        let missing: Vec<&str> = every.difference(&sorted).copied().collect();
        let unknown: Vec<&str> = listed().filter(|kind| !every.contains(kind)).collect();
        (!missing.is_empty() || !unknown.is_empty()).then(|| {
            format!(
                "{}: sort {missing:?} in syntax.scm or language.toml, and drop {unknown:?}",
                files.name
            )
        })
    }
}
