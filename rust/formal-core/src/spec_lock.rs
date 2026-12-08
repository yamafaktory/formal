//! The record of a spec a person approved, and how a spec differs from it.

use std::collections::BTreeMap;

use crate::{
    lean_spec::named_declarations,
    proof_cache::sha256_hex,
};

/// What `formal approve` records: the digest of the spec as Lean reads it, and of each
/// named declaration in it.
#[derive(Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Lock {
    /// The digest of the spec's file and of each spec file it imports, as
    /// [`crate::lean_spec::LeanSpec::files`] lists them.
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
    /// The lock of a spec, from the text of its file and of each spec file it imports.
    #[must_use]
    pub fn of(texts: &[&str]) -> Self {
        let digests: Vec<String> = texts.iter().map(|text| sha256_hex(text)).collect();
        let mut spans: BTreeMap<String, String> = BTreeMap::new();
        for text in texts {
            for (name, span) in named_declarations(text) {
                spans.entry(name).or_default().push_str(span);
            }
        }
        Self {
            spec: sha256_hex(&digests.join("\n")),
            declarations: spans
                .into_iter()
                .map(|(name, span)| (name, sha256_hex(&span)))
                .collect(),
        }
    }

    /// How `now` differs from this lock, or nothing when Lean reads the same text.
    #[must_use]
    pub fn drift(&self, now: &Self) -> Option<Drift> {
        if self.spec == now.spec {
            return None;
        }
        let names = |kept: &Self, gone: &Self| -> Vec<String> {
            kept.declarations
                .keys()
                .filter(|name| !gone.declarations.contains_key(*name))
                .cloned()
                .collect()
        };
        Some(Drift {
            changed: self
                .declarations
                .iter()
                .filter(|(name, digest)| {
                    now.declarations
                        .get(*name)
                        .is_some_and(|other| other != *digest)
                })
                .map(|(name, _)| name.clone())
                .collect(),
            added: names(now, self),
            removed: names(self, now),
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

#[cfg(test)]
mod tests {
    use super::*;

    const SPEC: &str = "namespace Ring\n\n/-- code: ring.py wrap -/\ndef wrap (input : Int × Int) : Int := Int.fmod input.1 input.2\n\ndef wrap.inputs : List (Int × Int) :=\n  [(7, 3), (-7, 3)]\n\ndef in_range : Prop :=\n  ∀ index size : Int, 0 < size → 0 ≤ wrap (index, size)\n\nend Ring\n";

    fn drift(before: &str, after: &str) -> Option<Drift> {
        Lock::of(&[before]).drift(&Lock::of(&[after]))
    }

    fn names(lock: Lock) -> Vec<String> {
        lock.declarations.into_keys().collect()
    }

    #[test]
    fn the_same_text_does_not_drift() {
        assert_eq!(drift(SPEC, SPEC), None);
    }

    #[test]
    fn each_named_declaration_is_recorded_under_its_namespace() {
        assert_eq!(
            names(Lock::of(&[SPEC])),
            ["Ring.in_range", "Ring.wrap", "Ring.wrap.inputs"]
        );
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
    fn a_comment_of_the_same_length_that_names_other_code_drifts() {
        let after = SPEC.replace("code: ring.py wrap", "code: ring.py Xrap");
        assert!(drift(SPEC, &after).is_some());
    }

    #[test]
    fn the_same_name_in_two_namespaces_is_two_declarations() {
        let two = format!("{SPEC}\nnamespace Other\n\ndef wrap : Nat := 1\n\nend Other\n");
        let names = names(Lock::of(&[&two]));
        assert!(names.contains(&"Other.wrap".to_string()), "{names:?}");
        assert!(names.contains(&"Ring.wrap".to_string()), "{names:?}");
    }

    #[test]
    fn a_root_declaration_is_named_as_lean_names_it() {
        let rooted = SPEC.replace("end Ring", "def _root_.top : Nat := 1\n\nend Ring");
        assert!(names(Lock::of(&[&rooted])).contains(&"top".to_string()));
    }

    #[test]
    fn an_imported_spec_is_part_of_the_lock() {
        let imported = "namespace Base\n\ndef limit : Nat := 3\n\nend Base\n";
        let before = Lock::of(&[SPEC, imported]);
        let after = Lock::of(&[SPEC, &imported.replace('3', "0")]);
        assert_eq!(
            before.drift(&after).map(|drift| drift.changed),
            Some(vec!["Base.limit".to_string()])
        );
    }

    #[test]
    fn a_lock_reads_back_what_it_wrote() {
        let lock = Lock::of(&[SPEC]);
        assert_eq!(Lock::read(&lock.written()), Ok(lock));
    }
}
