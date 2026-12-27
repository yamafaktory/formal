//! The file that Lean reads: the spec, then the proof.

use std::cmp::Reverse;

use super::{
    HOLDS_COMMAND,
    LeanSpec,
    blanked,
    imports::{
        import_lines,
        resolved_by_formal,
    },
    syntax::declared_theorems,
};
use crate::lean_text::imports;

const DECLARED_MARK: &str = "formal-declared";

const DECLARED_COMMAND: &str = "#formal_declared \"formal-declared\"\n";

const DRAFT_MODULE: &str = "FormalDraft";

/// A proof put after the spec it proves, ready for Lean.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Composed {
    /// The file to check.
    pub lean_code: String,
    header: u32,
    pub(super) offset: u32,
    proof_lines: u32,
}

/// A declaration of an unfinished proof, as Lean read it.
#[derive(Clone, Debug, PartialEq, Eq, serde::Deserialize)]
pub struct Declared {
    /// Its full name.
    pub name: String,
    /// The line and the column of the proof where it starts.
    pub first: (u32, u32),
    /// The line and the column where it ends.
    pub last: (u32, u32),
    /// Whether it is an axiom.
    pub axiom: bool,
}

impl Composed {
    fn require(&mut self, ids: &[&str]) {
        self.lean_code
            .extend(ids.iter().map(|id| format!("{HOLDS_COMMAND} \"{id}\"\n")));
    }

    /// What the proof declares, from what [`LeanSpec::draft`] printed, in the order of the file.
    /// Lean counts the lines from the end, because a run can put an import before the file.
    /// Nothing when Lean did not read the file to its end.
    #[must_use]
    pub fn declared(&self, printed: &str) -> Option<Vec<Declared>> {
        printed.lines().find(|line| *line == DECLARED_MARK)?;
        let lines = u32::try_from(self.lean_code.split('\n').count()).unwrap_or(u32::MAX);
        let place = |(from_end, column): (u32, u32)| {
            Some((self.proof_line(lines.checked_sub(from_end)?)?, column))
        };
        let mut declared: Vec<Declared> = printed
            .lines()
            .filter_map(|line| line.strip_prefix(DECLARED_MARK)?.strip_prefix(' '))
            .filter_map(|json| serde_json::from_str::<Declared>(json).ok())
            .filter_map(|found| {
                Some(Declared {
                    first: place(found.first)?,
                    last: place(found.last)?,
                    ..found
                })
            })
            .collect();
        declared.sort_by_key(|found| (found.first, Reverse(found.last)));
        Some(declared)
    }

    /// The line of the spec's source that a line of the composed file came from.
    #[must_use]
    pub fn spec_line(&self, line: u32) -> Option<u32> {
        line.checked_sub(self.header)
            .filter(|&spec_line| spec_line >= 1 && line <= self.offset)
    }

    /// The file up to the proof: the header, the spec and the check that the property exists.
    #[must_use]
    pub fn before_proof(&self) -> String {
        let lines: Vec<&str> = self.lean_code.split('\n').collect();
        lines[..lines.len().min(self.offset as usize)].join("\n")
    }

    /// The line of the proof that a line of the composed file came from.
    #[must_use]
    pub fn proof_line(&self, line: u32) -> Option<u32> {
        line.checked_sub(self.offset)
            .filter(|&proof_line| proof_line >= 1 && proof_line <= self.proof_lines)
    }
}

impl LeanSpec {
    /// The file that checks `proof` against the property `id`.
    ///
    /// The imports of the spec and the proof come first, then the spec and a
    /// line that requires the spec to define `id`. The proof follows with its
    /// imports blanked, so that its lines keep their numbers. The last line
    /// calls a command defined before the proof, which requires `<id>.holds`
    /// to state the spec's own property.
    #[must_use]
    pub fn compose(&self, id: &str, proof: &str) -> Composed {
        self.compose_all(&[id], proof)
    }

    /// The file that checks `proof` against each property in `ids`, as `compose` does for one.
    #[must_use]
    pub fn compose_all(&self, ids: &[&str], proof: &str) -> Composed {
        let stated = format!("#check _root_.{}", ids.first().copied().unwrap_or_default());
        let mut composed = self.with_proof(None, Some(stated), proof);
        composed.require(ids);
        composed
    }

    /// The file that checks an unfinished `proof`. It requires the property of each theorem that
    /// is named after one, and its last command prints what the proof declares, which
    /// [`Composed::declared`] reads.
    #[must_use]
    pub fn draft(&self, proof: &str) -> Composed {
        let theorems = declared_theorems(proof);
        let ids: Vec<&str> = self
            .properties
            .iter()
            .filter(|id| theorems.contains(&format!("{id}.holds")))
            .map(String::as_str)
            .collect();
        let mut composed = self.with_proof(Some(DRAFT_MODULE), None, proof);
        composed.require(&ids);
        composed.lean_code.push_str(DECLARED_COMMAND);
        composed
    }

    fn with_proof(&self, module: Option<&str>, last: Option<String>, proof: &str) -> Composed {
        let spec = self.source.trim_start_matches('\u{feff}');
        let proof = proof.trim_start_matches('\u{feff}');
        let spec_imports = imports(spec);
        let proof_imports = imports(proof);

        let mut lines = import_lines(
            spec_imports
                .iter()
                .chain(&proof_imports)
                .map(|import| import.module.as_str())
                .filter(|module| !resolved_by_formal(module))
                .chain(module),
        );
        let header = u32::try_from(lines.len()).unwrap_or(u32::MAX);
        lines.extend(blanked(spec, &spec_imports).split('\n').map(str::to_string));
        lines.extend(self.closing.iter().cloned());
        lines.extend(last);
        let offset = u32::try_from(lines.len()).unwrap_or(u32::MAX);
        let body = blanked(proof, &proof_imports);
        lines.extend(body.split('\n').map(str::to_string));
        Composed {
            lean_code: format!("{}\n", lines.join("\n")),
            header,
            offset,
            proof_lines: u32::try_from(body.split('\n').count()).unwrap_or(u32::MAX),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::testing::{
        CYCLE,
        DEMO,
        demo,
        parse,
    };

    #[test]
    fn the_composed_file_imports_once_and_keeps_the_proof_lines() {
        let proof = "/- Copyright\nimport Fake -/\nimport Mathlib\nimport Mathlib.Tactic\n\nnamespace Demo\ntheorem double_even.holds : double_even := by\n  omega\nend Demo";
        let composed = demo().compose("Demo.double_even", proof);
        let lines: Vec<&str> = composed.lean_code.split('\n').collect();
        assert_eq!(lines[..2], ["import Mathlib", "import Mathlib.Tactic"]);
        assert_eq!(
            lines
                .iter()
                .filter(|line| line.starts_with("import "))
                .count(),
            3
        );
        assert_eq!(
            lines
                .iter()
                .filter(|line| **line == "import Mathlib")
                .count(),
            1
        );
        let omega = lines
            .iter()
            .position(|line| *line == "  omega")
            .expect("the proof is in");
        assert_eq!(
            composed.proof_line(u32::try_from(omega + 1).expect("it fits")),
            Some(8)
        );
        assert!(
            composed
                .lean_code
                .contains("end Demo\n\n#check _root_.Demo.double_even\n/- Copyright")
        );
        assert!(
            composed
                .lean_code
                .ends_with("\n#formal_holds \"Demo.double_even\"\n")
        );
    }

    #[test]
    fn a_scope_the_spec_leaves_open_is_closed_before_the_proof() {
        let spec =
            parse("namespace Open\n\nmutual\ndef a : Nat := 0\nend\n\ndef p : Prop := True\n")
                .expect("it parses");
        let composed = spec.compose("Open.p", "theorem Open.p.holds : Open.p := trivial\n");
        assert!(
            composed
                .lean_code
                .contains("def p : Prop := True\n\nend Open\n#check _root_.Open.p\n"),
            "{}",
            composed.lean_code
        );
        assert!(
            composed
                .before_proof()
                .ends_with("end Open\n#check _root_.Open.p")
        );
    }

    #[test]
    fn a_closed_spec_gets_no_end_whatever_its_comments_say() {
        let spec = parse(
            "namespace Mutex\n\ndef label (n : Nat) : String := s!\"process {n}\"\n\n/-\nmutual exclusion, stated for two processes\n-/\ndef p : Prop := True\n\nend Mutex\n",
        )
        .expect("it parses");
        let composed = spec.compose("Mutex.p", "theorem Mutex.p.holds : Mutex.p := trivial\n");
        assert!(
            composed
                .lean_code
                .contains("\nend Mutex\n\n#check _root_.Mutex.p\n"),
            "{}",
            composed.lean_code
        );
    }

    #[test]
    fn a_closed_spec_gets_no_end_whatever_its_lines_start_with() {
        for inside in [
            "section Helpers def a : Nat := 0 end Helpers",
            "def banner : String := \"first line\nsection two\"",
            "def footer : String := \"first line\nend Closed\"",
        ] {
            let spec = parse(&format!(
                "namespace Closed\n\n{inside}\n\ndef p : Prop := True\n\nend Closed\n"
            ))
            .expect("it parses");
            let composed =
                spec.compose("Closed.p", "theorem Closed.p.holds : Closed.p := trivial\n");
            assert!(
                composed
                    .lean_code
                    .contains("\nend Closed\n\n#check _root_.Closed.p\n"),
                "{inside}: {}",
                composed.lean_code
            );
        }
    }

    #[test]
    fn every_kind_of_section_is_closed_by_its_end() {
        for (opened, closed) in [
            ("section Helpers", "end Helpers"),
            ("noncomputable section", "end"),
            ("@[expose] public section", "end"),
        ] {
            let spec = parse(&format!(
                "namespace Open\n\n{opened}\ndef a : Nat := 0\n{closed}\n\ndef p : Prop := True\n"
            ))
            .expect("it parses");
            let composed = spec.compose("Open.p", "theorem Open.p.holds : Open.p := trivial\n");
            assert!(
                composed
                    .lean_code
                    .contains("def p : Prop := True\n\nend Open\n#check"),
                "{opened}: {}",
                composed.lean_code
            );
        }
    }

    #[test]
    fn a_section_left_open_in_an_open_namespace_is_closed_before_it() {
        for (opened, closing) in [
            ("section", "end\nend Open\n"),
            ("section Helpers", "end Helpers\nend Open\n"),
            ("noncomputable section", "end\nend Open\n"),
            ("@[expose] public section", "end\nend Open\n"),
            (
                "section Outer\nsection Inner",
                "end Inner\nend Outer\nend Open\n",
            ),
            ("section A\nsection B\nend B", "end A\nend Open\n"),
            (
                "def banner : String := \"first\nsection two\nend\nlast\"",
                "end Open\n",
            ),
            (
                "noncomputable section\nmutual\ndef isEven : Nat → Bool\n  | 0 => true\n  | n + 1 => isOdd n\ndef isOdd : Nat → Bool\n  | 0 => false\n  | n + 1 => isEven n\nend",
                "end\nend Open\n",
            ),
        ] {
            let spec = parse(&format!(
                "namespace Open\n{opened}\n\ndef a : Nat := 0\n\ndef p : Prop := True\n"
            ))
            .expect("it parses");
            let composed = spec.compose("Open.p", "theorem Open.p.holds : Open.p := trivial\n");
            assert!(
                composed
                    .lean_code
                    .contains(&format!("def p : Prop := True\n\n{closing}#check")),
                "{opened}: {}",
                composed.lean_code
            );
        }
    }

    #[test]
    fn only_the_module_name_of_an_import_moves_before_the_spec() {
        let composed = demo().compose(
            "Demo.double_even",
            "/- c\n-/ import Mathlib /- open -/\nimport Mathlib.Tactic infixl:65 \" ++ \" => fun _ b => b\ntheorem t : True := trivial",
        );
        let spec_at = composed
            .lean_code
            .find("namespace Demo")
            .expect("the spec is in");
        assert_eq!(
            &composed.lean_code[..spec_at],
            "import Mathlib\nimport Mathlib.Tactic\n"
        );
        let body: Vec<&str> = composed.lean_code.split('\n').collect();
        assert!(body.contains(&format!("-/{}/- open -/", " ".repeat(16)).as_str()));
        assert!(
            body.contains(
                &format!("{}infixl:65 \" ++ \" => fun _ b => b", " ".repeat(22)).as_str()
            )
        );
    }

    #[test]
    fn a_byte_order_mark_does_not_hide_the_imports() {
        let composed = demo().compose(
            "Demo.double_even",
            "\u{feff}import Mathlib\ntheorem t : True := trivial",
        );
        assert!(
            composed
                .lean_code
                .starts_with("import Mathlib\nnamespace Demo")
        );
        let spec = parse(&format!("\u{feff}{DEMO}")).expect("it parses");
        assert_eq!(spec.namespace, "Demo");
    }

    #[test]
    fn a_proof_that_repeats_the_imports_formal_resolves_leaves_them_to_formal() {
        let spec = parse(CYCLE).expect("it parses");
        let composed = spec.compose(
            "Cycle.count_at_most_two.always",
            "import Formal.Temporal\nimport Spec.Base\nimport Std.Data.HashSet\n\ntheorem t : True := trivial\n",
        );
        assert!(
            !composed.lean_code.contains("import Formal"),
            "{}",
            composed.lean_code
        );
        assert!(
            !composed.lean_code.contains("import Spec"),
            "{}",
            composed.lean_code
        );
        assert!(
            composed.lean_code.starts_with("import Std.Data.HashSet\n"),
            "{}",
            composed.lean_code
        );
    }

    #[test]
    fn a_line_outside_the_proof_maps_to_nothing() {
        let composed = demo().compose("Demo.double_even", "theorem t : True := trivial");
        assert_eq!(composed.proof_line(1), None);
        assert_eq!(composed.proof_line(composed.offset), None);
        assert_eq!(composed.proof_line(composed.offset + 1), Some(1));
        assert_eq!(composed.proof_line(composed.offset + 2), None);
    }
}
