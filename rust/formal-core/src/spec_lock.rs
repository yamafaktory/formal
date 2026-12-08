//! The record of a spec a person approved, and how a spec differs from it.

use std::{
    collections::BTreeMap,
    sync::OnceLock,
};

use regex::Regex;

use crate::{
    lean_spec::declaration,
    proof_cache::sha256_hex,
};

/// What `formal approve` records: the digest of the spec as Lean reads it, and of each
/// named declaration in it.
#[derive(Clone, Debug, Default, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Lock {
    /// The digest of [`crate::lean_spec::LeanSpec::source`].
    pub spec: String,
    /// The digest of each named declaration, under its name with its namespace.
    pub declarations: BTreeMap<String, String>,
}

/// How a spec differs from the one its lock records.
#[derive(Debug, Default, Eq, PartialEq)]
pub struct Drift {
    /// The declarations whose text changed.
    pub changed: Vec<String>,
    /// The declarations the lock does not hold.
    pub added: Vec<String>,
    /// The declarations the lock holds and the spec no longer does.
    pub removed: Vec<String>,
}

impl Lock {
    /// The lock of a spec, from the text Lean reads.
    #[must_use]
    pub fn of(source: &str) -> Self {
        Self {
            spec: sha256_hex(source),
            declarations: declarations(source)
                .into_iter()
                .map(|(name, text)| (name, sha256_hex(&text)))
                .collect(),
        }
    }

    /// How `now` differs from this lock, or nothing when Lean reads the same text.
    #[must_use]
    pub fn drift(&self, now: &Self) -> Option<Drift> {
        if self.spec == now.spec {
            return None;
        }
        let named = |from: &Self, to: &Self, kept: bool| -> Vec<String> {
            from.declarations
                .iter()
                .filter(|(name, digest)| {
                    to.declarations
                        .get(*name)
                        .map_or(!kept, |other| kept && other != *digest)
                })
                .map(|(name, _)| name.clone())
                .collect()
        };
        Some(Drift {
            changed: named(self, now, true),
            added: named(now, self, false),
            removed: named(self, now, false),
        })
    }

    /// The lock as its file holds it.
    ///
    /// # Panics
    ///
    /// Never: a lock holds only strings, which TOML always writes.
    #[must_use]
    pub fn written(&self) -> String {
        toml::to_string(self).expect("a lock is plain strings")
    }

    /// The lock a file holds.
    ///
    /// # Errors
    ///
    /// What the TOML parser objected to.
    pub fn read(text: &str) -> Result<Self, String> {
        toml::from_str(text).map_err(|e| e.to_string())
    }
}

fn declaration_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| {
        Regex::new(
            r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(?:def|abbrev|theorem|lemma|structure|inductive|class|instance|axiom|opaque)\s+([^\s:({\[⟨]+)",
        )
        .expect("the pattern is a literal")
    })
}

fn declarations(source: &str) -> BTreeMap<String, String> {
    let mut found: BTreeMap<String, String> = BTreeMap::new();
    let mut namespaces: Vec<&str> = Vec::new();
    let mut at = 0;
    for line in source.split_inclusive('\n') {
        let words: Vec<&str> = line.split_whitespace().collect();
        match words.as_slice() {
            ["namespace", name] => namespaces.push(name),
            ["end", name] if namespaces.last() == Some(name) => {
                namespaces.pop();
            }
            _ => {
                if let Some(name) = declaration_pattern().captures(line) {
                    let qualified = namespaces
                        .iter()
                        .copied()
                        .chain(std::iter::once(&name[1]))
                        .collect::<Vec<_>>()
                        .join(".");
                    found
                        .entry(qualified)
                        .or_default()
                        .push_str(declaration(source, at).trim_end());
                }
            }
        }
        at += line.len();
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    const SPEC: &str = "namespace Ring\n\ndef wrap (input : Int × Int) : Int := Int.fmod input.1 input.2\n\ndef wrap.inputs : List (Int × Int) :=\n  [(7, 3), (-7, 3)]\n\ndef in_range : Prop :=\n  ∀ index size : Int, 0 < size → 0 ≤ wrap (index, size)\n\nend Ring\n";

    fn drift(before: &str, after: &str) -> Option<Drift> {
        Lock::of(before).drift(&Lock::of(after))
    }

    #[test]
    fn the_same_text_does_not_drift() {
        assert_eq!(drift(SPEC, SPEC), None);
    }

    #[test]
    fn each_named_declaration_is_recorded_under_its_namespace() {
        let names: Vec<String> = Lock::of(SPEC).declarations.into_keys().collect();
        assert_eq!(names, ["Ring.in_range", "Ring.wrap", "Ring.wrap.inputs"]);
    }

    #[test]
    fn a_changed_helper_is_named() {
        let weaker = SPEC.replace("Int.fmod input.1 input.2", "0");
        assert_eq!(
            drift(SPEC, &weaker),
            Some(Drift {
                changed: vec!["Ring.wrap".to_string()],
                ..Drift::default()
            })
        );
    }

    #[test]
    fn a_body_on_the_next_line_belongs_to_its_declaration() {
        let weaker = SPEC.replace("0 ≤ wrap (index, size)", "True");
        assert_eq!(
            drift(SPEC, &weaker).map(|drift| drift.changed),
            Some(vec!["Ring.in_range".to_string()])
        );
    }

    #[test]
    fn added_and_removed_declarations_are_named() {
        let after = SPEC
            .replace("def in_range", "def within")
            .replace("end Ring", "def extra : Prop := True\n\nend Ring");
        assert_eq!(
            drift(SPEC, &after),
            Some(Drift {
                changed: Vec::new(),
                added: vec!["Ring.extra".to_string(), "Ring.within".to_string()],
                removed: vec!["Ring.in_range".to_string()],
            })
        );
    }

    #[test]
    fn a_change_outside_any_declaration_drifts_and_names_nothing() {
        let after = format!("import Std\n\n{SPEC}");
        assert_eq!(drift(SPEC, &after), Some(Drift::default()));
    }

    #[test]
    fn the_same_name_in_two_namespaces_is_two_declarations() {
        let two = format!("{SPEC}\nnamespace Other\n\ndef wrap : Nat := 1\n\nend Other\n");
        let names: Vec<String> = Lock::of(&two).declarations.into_keys().collect();
        assert!(names.contains(&"Other.wrap".to_string()), "{names:?}");
        assert!(names.contains(&"Ring.wrap".to_string()), "{names:?}");
    }

    #[test]
    fn a_lock_reads_back_what_it_wrote() {
        let lock = Lock::of(SPEC);
        assert_eq!(Lock::read(&lock.written()), Ok(lock));
    }
}
