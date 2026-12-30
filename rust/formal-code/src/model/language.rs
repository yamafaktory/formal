//! What each language file says: the versions, the words formal knows and what it refuses.

use std::{
    collections::BTreeMap,
    path::{
        Path,
        PathBuf,
    },
    sync::OnceLock,
};

use regex::Regex;
use serde::Deserialize;
use tree_sitter::Query;

use super::{
    package::Package,
    project::Layout,
};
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

/// The calls on a list whose items are made only when something asks for them.
#[derive(Debug, Default, Deserialize)]
#[cfg_attr(test, serde(deny_unknown_fields))]
pub(super) struct Lazy {
    pub(super) later: Vec<String>,
    pub(super) whole: Vec<String>,
    #[serde(default)]
    pub(super) drains: Vec<String>,
    pub(super) moving: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[cfg_attr(test, serde(deny_unknown_fields))]
pub(super) struct Expands {
    pub(super) crates: Vec<String>,
    pub(super) rules: String,
}

#[derive(Debug, Deserialize)]
#[cfg_attr(test, serde(deny_unknown_fields))]
pub(super) struct Language {
    #[cfg(test)]
    releases: Option<String>,
    #[cfg(test)]
    checked: String,
    pub(super) versions: Vec<String>,
    pub(super) words: Vec<String>,
    #[cfg(test)]
    outside: Vec<String>,
    later: Vec<String>,
    declared: BTreeMap<String, String>,
    package: Option<Package>,
    pub(super) modules: Option<Layout>,
    #[serde(default)]
    pub(super) standard: Vec<String>,
    #[serde(default)]
    pub(super) quiet: Vec<String>,
    #[serde(default)]
    pub(super) erased: Vec<String>,
    #[serde(default)]
    pub(super) hollow: Vec<String>,
    #[serde(default)]
    pub(super) macros: BTreeMap<String, String>,
    /// The macros of other crates that formal expands, with their own rules.
    #[serde(default)]
    pub(super) expands: BTreeMap<String, Expands>,
    #[serde(default)]
    pub(super) functions: Vec<String>,
    #[serde(default)]
    pub(super) reads: Vec<String>,
    #[serde(default)]
    pub(super) around: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub(super) binders: BTreeMap<String, String>,
    #[serde(default)]
    pub(super) constants: BTreeMap<String, String>,
    #[serde(default)]
    pub(super) library: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub(super) stands: BTreeMap<String, String>,
    #[serde(default)]
    pub(super) plain_bounds: Vec<String>,
    #[serde(default)]
    pub(super) free_bounds: Vec<String>,
    #[serde(default)]
    pub(super) view_bounds: Vec<String>,
    #[serde(default)]
    pub(super) skipped: Vec<String>,
    #[serde(default)]
    library_names: String,
    #[serde(default)]
    pub(super) changing: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub(super) lazy: Lazy,
    pub(super) refused: BTreeMap<String, Vec<String>>,
}

pub(super) struct Loaded {
    pub(super) query: Query,
    pub(super) language: Language,
}

impl Language {
    pub(super) fn has_in_library(&self, name: &str) -> bool {
        self.library_names
            .split_whitespace()
            .any(|held| held == name)
    }

    pub(super) fn reason(&self, kind: &str) -> Option<&str> {
        if self.later.iter().any(|held| held == kind) {
            return Some("formal does not translate this part of the language yet");
        }
        self.refused
            .iter()
            .find(|(_, kinds)| kinds.iter().any(|held| held == kind))
            .map(|(why, _)| why.as_str())
    }

    pub(super) fn harmless(&self, kind: &str, text: &str) -> bool {
        let text = text.trim_start_matches(|letter: char| !letter.is_alphanumeric());
        let word = text.strip_suffix(']').unwrap_or(text).trim_end();
        let Some(held) = self.around.get(kind) else {
            return false;
        };
        if let Some(inner) = word.strip_prefix("cfg_attr(") {
            let inner = inner.strip_suffix(')').unwrap_or(inner);
            let mut depth = 0;
            let parts = inner.split(|letter| {
                depth += i32::from(letter == '(') - i32::from(letter == ')');
                letter == ',' && depth == 0
            });
            let mut parts = parts.map(str::trim).filter(|part| !part.is_empty()).skip(1);
            return parts.all(|part| self.harmless(kind, part));
        }
        held.iter().any(|held| {
            *held == word || held.ends_with(['(', '=']) && word.starts_with(held.as_str())
        })
    }

    pub(super) fn declared(
        &self,
        file: &Path,
        read: impl Fn(&Path) -> Option<String>,
    ) -> Option<(PathBuf, String)> {
        file.ancestors().skip(1).find_map(|folder| {
            self.declared.iter().find_map(|(name, pattern)| {
                let manifest = folder.join(name);
                let version = Regex::new(pattern)
                    .expect("a pattern that the tests compile")
                    .captures(&read(&manifest)?)?
                    .get(1)?
                    .as_str()
                    .to_string();
                Some((manifest, version))
            })
        })
    }

    pub(super) fn package<'s>(&self, file: &str, text: &'s str) -> Option<&'s str> {
        self.package.as_ref()?.name_in(file, text)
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
            for pattern in language.declared.values() {
                Regex::new(pattern).expect("a pattern");
            }
            let (named, _) = kinds(grammar_of(files));
            for kind in language
                .around
                .keys()
                .chain(language.binders.keys())
                .chain(&language.functions)
            {
                assert!(
                    named.contains(kind.as_str()),
                    "{}: no kind {kind}",
                    files.name
                );
            }
            for scope in language.binders.values() {
                assert!(
                    matches!(scope.as_str(), "file" | "module" | "all"),
                    "{scope}"
                );
            }
            let query = &load(grammar_of(files))
                .expect("the files of the folder")
                .query;
            for pattern in 0..query.pattern_count() {
                for setting in query.property_settings(pattern) {
                    let bound = matches!(&*setting.key, "since" | "until");
                    let version = setting.value.as_deref().unwrap_or_default();
                    assert!(
                        !bound || language.age(version).is_some(),
                        "{}: {version}",
                        files.name
                    );
                }
            }
        }
    }

    fn grammar_of(files: &Files) -> usize {
        GRAMMARS
            .iter()
            .position(|grammar| grammar.name == files.name)
            .expect("a grammar for each folder")
    }

    fn unsorted(files: &Files) -> Option<String> {
        let grammar = grammar_of(files);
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
        let mapped: BTreeSet<&str> = files
            .syntax
            .split(|letter: char| !(letter.is_alphanumeric() || letter == '_'))
            .chain(language.words.iter().map(String::as_str))
            .collect();
        let stale = language.later.iter().map(String::as_str);
        let stale: Vec<&str> = stale.filter(|kind| mapped.contains(kind)).collect();
        let missing: Vec<&str> = every.difference(&sorted).copied().collect();
        let unknown = listed().filter(|kind| !every.contains(kind));
        let unknown: Vec<&str> = unknown.chain(stale).collect();
        (!missing.is_empty() || !unknown.is_empty()).then(|| {
            format!(
                "{}: sort {missing:?} in syntax.scm or language.toml, and drop {unknown:?}",
                files.name
            )
        })
    }
}
