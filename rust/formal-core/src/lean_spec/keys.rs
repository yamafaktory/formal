//! The text that the cache digests for each property of a spec.

use super::{
    LeanSpec,
    blanked,
    imports::{
        import_lines,
        resolved_by_formal,
    },
    search::{
        AID_SOURCE,
        BOUNDS,
        SEARCH_HELPERS,
        SEARCHABLE,
    },
    trace::TRACE_SOURCE,
};
use crate::{
    lean_text::{
        imports,
        key_text,
    },
    proof_cache::{
        lean_spec_attempt_key,
        lean_spec_key,
        lean_spec_search_key,
        sha256_hex,
    },
};

const RANGE_MARK: &str = "formal-range";

const RANGES_COMMAND: &str = "open Lean Elab Command in
#eval show CommandElabM Unit from do
  let map ← getFileMap
  let declared := (← getEnv).constants.map₂.toList
  for (name, info) in declared do
    let used := declared.any fun (other, info) => other != name &&
      (name.isPrefixOf other || info.type.getUsedConstants.contains name ||
        (info.value?.map (·.getUsedConstants.contains name)).getD false)
    if info.type.isProp && !used then
      if let some ranges ← findDeclarationRanges? name then
        let text := String.Pos.Raw.extract map.source (map.ofPosition ranges.range.pos)
          (map.ofPosition ranges.range.endPos)
        let json := Json.mkObj [(\"name\", toJson name.toString), (\"text\", toJson text)]
        IO.println s!\"formal-range {json.compress}\"";

#[derive(serde::Deserialize)]
struct Range {
    name: String,
    text: String,
}

/// A declaration the key of another property can leave out: where it starts and ends in the
/// source, and what stays in its place.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Cut {
    pub(super) id: String,
    pub(super) word: String,
    pub(super) start: usize,
    pub(super) end: usize,
    head: String,
}

impl LeanSpec {
    /// What a cache key digests of the spec: its source without plain comments, trailing
    /// spaces or blank lines, so that an edit Lean cannot see moves no key.
    #[must_use]
    pub fn key_source(&self) -> String {
        key_text(&self.source)
    }

    /// The cache key of `text`, something formal learned about `what` from the whole spec.
    #[must_use]
    pub fn whole_key(&self, what: &str, text: &str) -> String {
        lean_spec_attempt_key(&self.key_source(), what, &key_text(text))
    }

    /// The cache key of `attempt`, a proof formal's own tactics wrote for a property.
    #[must_use]
    pub fn attempt_key(&self, id: &str, attempt: &str) -> String {
        lean_spec_attempt_key(&self.key_source_of(id, attempt), id, &key_text(attempt))
    }

    /// The key under which the cache keeps that the proof files `texts` gave a proof of `id`.
    #[must_use]
    pub fn files_key(&self, id: &str, texts: &[&str]) -> String {
        let keys: Vec<String> = texts
            .iter()
            .map(|text| self.attempt_key(id, text))
            .collect();
        sha256_hex(&format!("proof-files\n{}", keys.join("\n")))
    }

    /// What the key of `id` digests when `proof` proves it: [`LeanSpec::key_source`] without
    /// the declaration of each other property that neither the spec nor `proof` names. Lean
    /// says where each declaration ends under the imports of the spec and of `proof`
    /// ([`LeanSpec::add_ranges`]), and without that answer the key covers the whole spec. A name
    /// reaches a declaration only through its text, because the screen refuses a macro or an
    /// elaborator in a spec and a proof.
    fn key_source_of(&self, id: &str, proof: &str) -> String {
        let widening = self.widening(proof);
        let Some(ranges) = self.ranges.get(&widening) else {
            return self.key_source();
        };
        let mut source = String::with_capacity(self.source.len());
        let mut from = 0;
        for cut in ranges
            .iter()
            .filter(|cut| cut.id != id && !proof.contains(&cut.word))
        {
            source.push_str(&self.source[from..cut.start]);
            source.push_str(&cut.head);
            from = cut.end;
        }
        source.push_str(&self.source[from..]);
        key_text(&source)
    }

    /// The modules `proof` imports that the spec does not, in name order.
    fn widening(&self, proof: &str) -> Vec<String> {
        let spec_imports = imports(&self.source);
        let mut modules: Vec<String> = imports(proof)
            .into_iter()
            .map(|import| import.module)
            .filter(|module| !resolved_by_formal(module))
            .filter(|module| spec_imports.iter().all(|known| known.module != *module))
            .collect();
        modules.sort();
        modules.dedup();
        modules
    }

    /// The file that prints, for each declaration of the spec whose type is `Prop`, its text
    /// as Lean read it, under the imports of the spec and of `proof`.
    #[must_use]
    pub fn ranges(&self, proof: &str) -> String {
        let spec = self.source.trim_start_matches('\u{feff}');
        let spec_imports = imports(spec);
        let widening = self.widening(proof);
        let mut lines = import_lines(
            spec_imports
                .iter()
                .map(|import| import.module.as_str())
                .filter(|module| !resolved_by_formal(module))
                .chain(widening.iter().map(String::as_str)),
        );
        lines.extend(blanked(spec, &spec_imports).split('\n').map(str::to_string));
        lines.extend(self.closing.iter().cloned());
        lines.push(RANGES_COMMAND.to_string());
        format!("{}\n", lines.join("\n"))
    }

    /// The cache key of what [`LeanSpec::ranges`] prints, which covers the whole spec.
    #[must_use]
    pub fn ranges_key(&self, proof: &str) -> String {
        lean_spec_attempt_key(
            &self.key_source(),
            RANGE_MARK,
            &key_text(&self.ranges(proof)),
        )
    }

    /// Whether a key under the imports of `proof` needs the ranges Lean gives there: the spec
    /// holds none yet, and it has another property a key could leave out.
    #[must_use]
    pub fn needs_ranges(&self, proof: &str) -> bool {
        self.properties.len() > 1 && !self.ranges.contains_key(&self.widening(proof))
    }

    /// Keep what Lean printed for [`LeanSpec::ranges`] of `proof`, so that the key of each
    /// property under the imports of `proof` leaves out the others it does not name.
    pub fn add_ranges(&mut self, proof: &str, printed: &[&str]) {
        let prefix = format!("{}.", self.namespace);
        let mut cuts: Vec<Cut> = Vec::new();
        for range in printed
            .iter()
            .filter_map(|line| line.strip_prefix(RANGE_MARK)?.strip_prefix(' '))
            .filter_map(|json| serde_json::from_str::<Range>(json).ok())
        {
            let Some(name) = range.name.strip_prefix(&prefix) else {
                continue;
            };
            let word = name.rsplit('.').next().unwrap_or(name);
            let text = range.text.as_str();
            let runs = text
                .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                .any(|token| ["by", "do", "decreasing_by"].contains(&token));
            let head = format!("def {name}");
            let found: Vec<usize> = self.source.match_indices(text).map(|(at, _)| at).collect();
            let alone = self.properties.contains(&range.name)
                && text.starts_with(&head)
                && !runs
                && found.len() == 1
                && !self.source.replacen(text, "", 1).contains(word);
            if alone {
                cuts.push(Cut {
                    word: word.to_string(),
                    start: found[0],
                    end: found[0] + text.len(),
                    head,
                    id: range.name,
                });
            }
        }
        cuts.sort_by_key(|cut| cut.start);
        let mut end = 0;
        cuts.retain(|cut| {
            let apart = cut.start >= end;
            end = end.max(cut.end);
            apart
        });
        self.ranges.insert(self.widening(proof), cuts);
    }

    /// The cache key of a property. It covers the whole spec but the bodies of the other
    /// properties nothing in the spec names.
    #[must_use]
    pub fn key(&self, id: &str) -> String {
        self.proved_key(id, "")
    }

    /// The key under which `proof` holds `id`: [`LeanSpec::key`], with the body of each
    /// property `proof` names. It is the key when `proof` names none.
    #[must_use]
    pub fn proved_key(&self, id: &str, proof: &str) -> String {
        lean_spec_key(&self.key_source_of(id, proof), id)
    }

    pub(super) fn line_key(&self, line: &str) -> String {
        let helpers = [BOUNDS, SEARCH_HELPERS]
            .into_iter()
            .map(ToString::to_string)
            .chain(self.derived(""))
            .chain([AID_SOURCE.to_string(), SEARCHABLE.to_string()])
            .chain(self.folded().map(|fold| format!("{TRACE_SOURCE}\n{fold}")))
            .collect::<Vec<_>>()
            .join("\n");
        lean_spec_search_key(&self.key_source(), &helpers, line)
    }
}

#[cfg(test)]
mod tests {
    use tempfile::TempDir;

    use super::{
        super::testing::{
            DEMO,
            LIVE,
            TEXT,
            USES,
            demo,
            parse,
            ranged,
            write,
        },
        *,
    };
    use crate::property::PropertySpec;

    const DEMO_RANGES: [&str; 2] = [
        r#"formal-range {"name":"Demo.double_even","text":"def double_even : Prop :=\n  ∀ n, double n % 2 = 0"}"#,
        r#"formal-range {"name":"Demo.double_mono","text":"def double_mono : Prop := ∀ a b, a ≤ b → double a ≤ double b"}"#,
    ];

    const EDITED_RANGES: [&str; 2] = [
        r#"formal-range {"name":"Demo.double_even","text":"def double_even : Prop :=\n  ∀ n, double n % 2 = 0 ∧ True"}"#,
        r#"formal-range {"name":"Demo.double_mono","text":"def double_mono : Prop := ∀ a b, a ≤ b → double a ≤ double b"}"#,
    ];

    #[test]
    fn any_edit_lean_can_see_moves_every_key() {
        let original = demo();
        let tagged = |tag: &str| {
            DEMO.replace(
                "namespace Demo\n",
                &format!("namespace Demo\n\ndef tag : String := \"{tag}\"\n"),
            )
        };
        for (before, after) in [
            (DEMO.to_string(), DEMO.replace("n + n", "2 * n")),
            (tagged("a b"), tagged("a  b")),
            (tagged("a\n\nb"), tagged("a\nb")),
        ] {
            let before = parse(&before).expect("it parses");
            let after = parse(&after).expect("it parses");
            for id in &original.properties {
                assert_ne!(before.key(id), after.key(id));
            }
        }
        let indented = parse(&DEMO.replace("  ∀ n, double n % 2 = 0", "    ∀ n, double n % 2 = 0"))
            .expect("it parses");
        assert_ne!(
            original.key("Demo.double_even"),
            indented.key("Demo.double_even")
        );
        assert_ne!(
            original.key("Demo.double_even"),
            original.key("Demo.double_mono")
        );
    }

    #[test]
    fn an_edit_to_a_property_moves_the_key_of_each_property_that_names_it() {
        let edit = |demo: &str| demo.replace("double n % 2 = 0", "double n % 2 = 0 ∧ True");
        let (before, after) = (
            ranged(DEMO, &DEMO_RANGES),
            ranged(&edit(DEMO), &EDITED_RANGES),
        );
        assert_ne!(
            before.key("Demo.double_even"),
            after.key("Demo.double_even")
        );
        assert_eq!(
            before.key("Demo.double_mono"),
            after.key("Demo.double_mono")
        );
        let naming = DEMO.replace(
            "def double_mono : Prop := ∀ a b,",
            "def double_mono : Prop := double_even → ∀ a b,",
        );
        let tagged = DEMO.replace("end Demo", "def tag : Prop := double_even\n\nend Demo");
        for text in [naming, tagged] {
            let before = ranged(&text, &DEMO_RANGES[..1]);
            let after = ranged(&edit(&text), &EDITED_RANGES[..1]);
            assert_ne!(
                before.key("Demo.double_mono"),
                after.key("Demo.double_mono")
            );
        }
        assert_ne!(
            demo().key("Demo.double_mono"),
            parse(&edit(DEMO))
                .expect("it parses")
                .key("Demo.double_mono")
        );
    }

    #[test]
    fn a_proof_that_names_another_property_is_keyed_on_its_body() {
        let edited = ranged(
            &DEMO.replace("double n % 2 = 0", "double n % 2 = 0 ∧ True"),
            &EDITED_RANGES,
        );
        let original = ranged(DEMO, &DEMO_RANGES);
        let id = "Demo.double_mono";
        let naming = "theorem Demo.double_mono.holds : Demo.double_mono := by\n  have := Demo.double_even\n  omega";
        let plain = "theorem Demo.double_mono.holds : Demo.double_mono := by\n  omega";
        assert_eq!(original.proved_key(id, plain), original.key(id));
        assert_eq!(original.proved_key(id, plain), edited.proved_key(id, plain));
        assert_ne!(original.proved_key(id, naming), original.key(id));
        assert_ne!(
            original.proved_key(id, naming),
            edited.proved_key(id, naming)
        );
        assert_eq!(
            original.attempt_key(id, plain),
            edited.attempt_key(id, plain)
        );
        assert_ne!(
            original.attempt_key(id, naming),
            edited.attempt_key(id, naming)
        );
    }

    #[test]
    fn no_inline_property_shares_the_key_of_a_spec_property() {
        let spec = demo();
        let inline = PropertySpec {
            function_code: spec.source.clone(),
            kind: "spec".to_string(),
            formal: "Demo.double_even".to_string(),
            ..PropertySpec::default()
        };
        assert_ne!(inline.cache_key(), spec.key("Demo.double_even"));
    }

    #[test]
    fn an_edit_lean_cannot_see_moves_no_key_and_any_other_does() {
        let keys = |text: &str| {
            let spec = parse(text).expect("it parses");
            let id = "Live.a_fair_reset_empties_it";
            (
                spec.key(id),
                spec.attempt_key(id, &format!("{}\nexact rfl", spec.source)),
                spec.exploration_key(id, true),
                spec.induction_key(&["Live.positive.always"]),
                spec.answers_key("Live.step"),
            )
        };
        let base = keys(LIVE);
        let imported = |text: &str| {
            let spec = parse(&format!("import Mathlib\n{text}")).expect("it parses");
            let id = "Live.a_fair_reset_empties_it";
            let file = spec.compose(id, "exact rfl").lean_code;
            (spec.key(id), spec.attempt_key(id, &file))
        };
        assert_eq!(
            imported(&LIVE.replace("def init", "-- where it starts\ndef init")),
            imported(LIVE)
        );
        let unseen = [
            LIVE.replace("def init", "/-- where it starts -/\ndef init"),
            LIVE.replace("def init : State := ⟨0⟩", "def init : State := ⟨0⟩   "),
            LIVE.replace("namespace Live", "-- the counter\nnamespace Live\n\n"),
            LIVE.replace("def init", "/- where it starts\n   -/\ndef init"),
            LIVE.replace("end Live", "end Live   \n\n-- done\n"),
        ];
        for text in &unseen {
            assert_eq!(keys(text), base, "{text}");
        }
        let seen = [
            LIVE.replace("namespace Live", "namespace Live\ndef extra : Nat := 1"),
            LIVE.replace("def init : State :=", "def init : State :=\n "),
        ];
        for text in &seen {
            let moved = keys(text);
            assert_ne!(moved.0, base.0, "{text}");
            assert_ne!(moved.1, base.1, "{text}");
            assert_ne!(moved.2, base.2, "{text}");
        }
    }

    #[test]
    fn the_search_key_is_its_own() {
        let spec = demo();
        assert_ne!(
            spec.search_key("Demo.double_even"),
            spec.key("Demo.double_even")
        );
        assert_ne!(
            spec.search_key("Demo.double_even"),
            spec.search_key("Demo.double_mono")
        );
    }

    #[test]
    fn the_answers_key_is_not_the_key_of_a_property_of_the_same_name() {
        let spec = demo();
        assert_ne!(
            spec.answers_key("Demo.double_even"),
            spec.key("Demo.double_even")
        );
        assert_ne!(
            spec.answers_key("Demo.double"),
            parse(&DEMO.replace("n + n", "2 * n"))
                .expect("it parses")
                .answers_key("Demo.double")
        );
    }

    #[test]
    fn an_edit_to_an_imported_spec_moves_the_keys_of_the_spec() {
        let dir = TempDir::new().expect("a temporary directory");
        write(&dir, "Text.lean", TEXT);
        let path = write(&dir, "Uses.lean", USES);
        let before = LeanSpec::load(&path)
            .expect("it loads")
            .key("Uses.blank_is_all_space");
        write(&dir, "Text.lean", &TEXT.replace("(· = ' ')", "(· == ' ')"));
        let after = LeanSpec::load(&path)
            .expect("it loads")
            .key("Uses.blank_is_all_space");
        assert_ne!(before, after);
    }
}
