//! A spec written in Lean, and the file formal checks a proof of it in.

mod broken;
mod compare;
mod compose;
mod draw;
mod explore;
mod helped;
mod imports;
mod induction;
mod keys;
mod learn;
mod liveness;
mod machine;
mod mutation;
mod ranking;
mod search;
mod second;
mod syntax;
#[cfg(test)]
mod testing;
mod trace;

use std::{
    collections::{
        BTreeMap,
        BTreeSet,
    },
    fs,
    path::{
        Path,
        PathBuf,
    },
};

pub use broken::{
    Breaking,
    Broken,
    BrokenStep,
    read_breaking,
    read_finite,
};
use compare::compared_functions;
pub use compare::{
    Advice,
    COMPARE_MARK,
    Code,
    Compared,
    Difference,
    Evaluated,
    Refused,
    read_evaluation,
    same_json,
};
pub use compose::{
    Composed,
    Declared,
};
pub use draw::SEEDS;
pub use explore::{
    Bound,
    Exploration,
    Explored,
    WALK_SOURCE,
    read_exploration,
};
pub use helped::{
    Breaks,
    Guess,
    Held,
    Helped,
    Part,
    Served,
    Stuck,
    THREADS,
    listed,
    read_helped,
};
use imports::{
    LIBRARY_PATH,
    import_lines,
    imported_specs,
    resolved_by_formal,
};
pub use induction::{
    Induction,
    Inductive,
    InductiveProof,
    read_induction,
    remembering,
};
use keys::Cut;
pub use learn::{
    Clauses,
    read_learned,
};
pub use liveness::{
    Liveness,
    Need,
};
pub use machine::{
    Actions,
    Machine,
    NATIVE_BUDGET,
    Predicate,
    STATE_BUDGET,
    Stable,
};
use machine::{
    declared_states,
    init_pattern,
    machine,
    sampled_types,
};
pub use mutation::{
    MUTATE_SOURCE,
    Mutant,
    Mutation,
    Separated,
    read_mutation,
    read_separation,
};
pub use ranking::{
    RANKED_STATES,
    Ranking,
    read_ranking,
};
pub use search::{
    AID_SOURCE,
    Answer,
    Refutation,
    Search,
    read_search,
};
pub use second::{
    Apart,
    Pair,
    Second,
    read_apart,
};
use syntax::{
    Scopes,
    command_prefix_pattern,
    definitions,
    deriving,
    gaps,
    identifier_pattern,
    only_namespace,
    prop_definition_pattern,
    qualified_definitions,
    scopes,
};
pub use syntax::{
    declared_theorems,
    named_declarations,
};
pub use trace::{
    Coverage,
    Recorded,
    TRACE_BUDGET,
    TRACE_MARK,
    TRACE_SOURCE,
    Traced,
    cover,
    read_traces,
    unmarked,
};

use crate::{
    lean_text::{
        Import,
        blank_comments,
        ends_open,
        imports,
        screened,
        without_comments,
        without_strings,
    },
    property::PropertySpec,
    specs::{
        SpecError,
        expanduser,
        require_absolute,
    },
};

/// The command, defined before every proof, that requires `<id>.holds` to state `<id>`.
pub const HOLDS_COMMAND: &str = "#formal_holds";

const ALWAYS: &str = "always";

/// A Lean file that defines the code's model and states its properties.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LeanSpec {
    /// The spec's file, then each spec file it imports, in the order formal reads them. formal's
    /// own library is not among them.
    pub files: Vec<PathBuf>,
    /// What Lean reads, which is also what the cache keys digest: the specs it
    /// imports, then the spec, under one header of their imports. The spec as it
    /// was read when it imports no spec.
    pub source: String,
    /// The namespace that holds the definitions and the properties.
    pub namespace: String,
    /// The id of each `def <name> : Prop`, as `<namespace>.<name>`, in the spec's order.
    pub properties: Vec<String>,
    /// The functions whose doc comment names the code they describe, in the spec's order.
    pub compared: Vec<Compared>,
    /// The functions whose `code:` line formal follows only when the spec has no gap left, and
    /// the gaps.
    pub incomplete: Option<(Vec<Compared>, Vec<String>)>,
    /// The types the spec lists samples of, as `def <Type>.samples`, in name order.
    pub sampled: Vec<String>,
    /// The state machine the spec describes with `init` and `step`, when it has one.
    pub machine: Option<Machine>,
    /// Each `def` and `abbrev` in the spec's namespace and in the specs it imports, with the ones
    /// formal adds to a machine, under the name Lean gives it, in name order.
    pub definitions: Vec<String>,
    closing: Vec<String>,
    parts: Vec<(PathBuf, String)>,
    tail: String,
    ranges: BTreeMap<Vec<String>, Vec<Cut>>,
    unbounded: BTreeSet<String>,
    bare: bool,
}

fn stated_properties<'a>(
    path: &Path,
    masked: &'a str,
    code: &str,
    blocks: &[(String, usize, usize)],
) -> Result<Vec<(&'a str, usize)>, SpecError> {
    let mut stated = Vec::new();
    for found in prop_definition_pattern().captures_iter(masked) {
        let whole = found.get(0).map_or(0..0, |whole| whole.range());
        let line_start = masked[..whole.start]
            .rfind('\n')
            .map_or(0, |index| index + 1);
        let block = blocks
            .iter()
            .find(|(_, start, end)| *start <= whole.start && whole.start < *end);
        let (_, [kind, name]) = found.extract();
        let registrable = kind == "def"
            && command_prefix_pattern().is_match(&masked[line_start..whole.start])
            && identifier_pattern().is_match(name);
        match block {
            Some(_) if registrable => stated.push((name, whole.end)),
            _ => {
                let line_end = code[whole.end..]
                    .find('\n')
                    .map_or(code.len(), |index| whole.end + index);
                return Err(SpecError::UnregisteredProperty {
                    path: path.to_path_buf(),
                    line: code[line_start..line_end]
                        .split_whitespace()
                        .collect::<Vec<_>>()
                        .join(" "),
                });
            }
        }
    }
    Ok(stated)
}

fn source(text: String, imported: &[(PathBuf, String)]) -> String {
    if imported.is_empty() {
        return text;
    }
    let files: Vec<&str> = imported
        .iter()
        .map(|(_, text)| text.as_str())
        .chain(std::iter::once(text.as_str()))
        .map(|file| file.trim_start_matches('\u{feff}'))
        .collect();
    let modules: Vec<String> = files
        .iter()
        .flat_map(|file| imports(file))
        .map(|import| import.module)
        .filter(|module| !resolved_by_formal(module))
        .collect();
    let mut lines = import_lines(modules.iter().map(String::as_str));
    lines.extend(files.iter().map(|file| blanked(file, &imports(file))));
    format!("{}\n", lines.join("\n"))
}

fn blanked(code: &str, imports: &[Import]) -> String {
    let mut kept = String::with_capacity(code.len());
    let mut from = 0;
    for import in imports {
        kept.push_str(&code[from..import.start]);
        kept.extend(
            code[import.start..import.end]
                .chars()
                .map(|c| if c == '\n' { '\n' } else { ' ' }),
        );
        from = import.end;
    }
    kept.push_str(&code[from..]);
    kept
}

impl LeanSpec {
    /// Read the spec at an absolute path.
    ///
    /// # Errors
    ///
    /// [`SpecError`] when the path is relative or names nothing, or when the
    /// spec can run code, opens no namespace or more than one, states no
    /// property, or states one that formal cannot register.
    pub fn load(path: &str) -> Result<Self, SpecError> {
        let path = expanduser(path);
        require_absolute(&path, "spec")?;
        let text = fs::read_to_string(&path).map_err(|_| SpecError::NoSuchFile(path.clone()))?;
        Self::parse(&path, &text)
    }

    fn parse(path: &Path, text: &str) -> Result<Self, SpecError> {
        if let Some(found) = screened(text) {
            return Err(SpecError::RunsCode {
                path: path.to_path_buf(),
                found,
            });
        }
        let blank = blank_comments(text);
        if ends_open(text) {
            return Err(SpecError::EndsOpen(path.to_path_buf()));
        }
        let code = without_comments(blank.trim_start_matches('\u{feff}'));
        let masked = without_strings(&code);
        let Scopes {
            namespaces,
            blocks,
            closing,
        } = scopes(&masked);

        let stated = stated_properties(path, &masked, &code, &blocks)?;
        let namespace = only_namespace(path, namespaces)?;
        let mut properties: Vec<String> = stated
            .iter()
            .map(|(name, _)| format!("{namespace}.{name}"))
            .collect();
        let defined = definitions(&masked, &blocks);
        let mut machine = machine(&masked, &code, &blocks, &defined, &namespace, &stated);
        if let Some(machine) = machine.as_mut() {
            machine.states = declared_states(path, &masked, &blocks)?;
        }
        let running = machine.as_ref().filter(|machine| machine.runs());
        let always: Vec<String> = running
            .iter()
            .flat_map(|machine| &machine.invariants)
            .map(|invariant| format!("{namespace}.{invariant}.{ALWAYS}"))
            .collect();
        if running.is_some() && defined.contains_key("run") {
            return Err(SpecError::MachineRun(path.to_path_buf()));
        }
        properties.extend(always.iter().cloned());
        if properties.is_empty() {
            return Err(SpecError::NoLeanProperties(path.to_path_buf()));
        }
        let compared = compared_functions(path, text, &namespace, &defined, running)?;
        let gaps = gaps(text);
        let (compared, incomplete) = if gaps.is_empty() {
            (compared, None)
        } else {
            (Vec::new(), Some((compared, gaps)))
        };
        let sampled = sampled_types(&defined);
        let imported = imported_specs(path, &blank)?;
        let parts: Vec<(PathBuf, String)> = imported
            .iter()
            .cloned()
            .chain(std::iter::once((path.to_path_buf(), blank.clone())))
            .collect();
        let tail =
            running.map_or_default(|machine| format!("\n{}\n", machine.definitions(&namespace)));
        let source = source(blank, &imported) + &tail;
        let mut definitions: Vec<String> = defined
            .iter()
            .filter(|(_, inside)| **inside)
            .map(|(name, _)| format!("{namespace}.{name}"))
            .collect();
        if running.is_some() {
            definitions.push(format!("{namespace}.run"));
        }
        definitions.extend(always);
        definitions.extend(
            imported
                .iter()
                .filter(|(imported, _)| !imported.starts_with(LIBRARY_PATH))
                .flat_map(|(_, text)| qualified_definitions(text)),
        );
        definitions.sort();
        let files = std::iter::once(path.to_path_buf())
            .chain(
                imported
                    .iter()
                    .map(|(imported, _)| imported.clone())
                    .filter(|imported| !imported.starts_with(LIBRARY_PATH)),
            )
            .collect();
        Ok(Self {
            files,
            source,
            namespace,
            properties,
            compared,
            incomplete,
            sampled,
            machine,
            definitions,
            closing,
            parts,
            tail,
            ranges: BTreeMap::new(),
            unbounded: BTreeSet::new(),
            bare: false,
        })
    }

    /// The properties as a session holds them.
    #[must_use]
    pub fn property_specs(&self) -> Vec<PropertySpec> {
        self.properties
            .iter()
            .map(|id| PropertySpec {
                id: id.clone(),
                kind: "spec".to_string(),
                ..PropertySpec::default()
            })
            .collect()
    }

    /// What a tactic chain runs first on a property: it unfolds the property and the
    /// spec's definitions, then introduces the variables.
    #[must_use]
    pub fn opening(&self) -> String {
        format!(
            "(try set_option linter.unusedSimpArgs false in simp only [{}]) <;> intros <;> ",
            self.definitions.join(", ")
        )
    }

    /// Where the proof of a property lives under `root`: `<root>/<Namespace>/<name>.lean`.
    #[must_use]
    pub fn proof_path(&self, root: &Path, id: &str) -> PathBuf {
        let name = id
            .strip_prefix(&format!("{}.", self.namespace))
            .unwrap_or(id);
        root.join(&self.namespace).join(format!("{name}.lean"))
    }

    fn deriving(&self, machine: Option<&Machine>, classes: &[&str], scope: &str) -> Vec<String> {
        machine.map_or_else(Vec::new, |machine| {
            deriving(
                &machine.types,
                &machine.derived,
                classes,
                scope,
                &self.namespace,
            )
        })
    }

    fn derived(&self, scope: &str) -> Vec<String> {
        self.deriving(
            self.machine.as_ref().filter(|machine| machine.runs()),
            &["Repr", "Plausible.Shrinkable", "Plausible.Arbitrary"],
            scope,
        )
    }

    fn named<'a>(&self, id: &'a str) -> Option<&'a str> {
        id.strip_prefix(&format!("{}.", self.namespace))
    }

    fn state(&self) -> Option<String> {
        init_pattern()
            .captures(&self.source)
            .map(|found| found[1].to_string())
    }

    fn action(&self) -> Option<String> {
        let machine = self.machine.as_ref()?;
        let declared = machine.action.as_ref()?;
        Some(if machine.types.contains(declared) {
            format!("{}.{declared}", self.namespace)
        } else {
            declared.clone()
        })
    }

    /// The invariants of the machine, in the spec's order.
    #[must_use]
    pub fn invariants(&self) -> Vec<&str> {
        self.machine
            .iter()
            .flat_map(|machine| &machine.invariants)
            .map(String::as_str)
            .collect()
    }

    /// The property formal states for an invariant, as `<namespace>.<name>.always`.
    #[must_use]
    pub fn always(&self, invariant: &str) -> String {
        format!("{}.{invariant}.{ALWAYS}", self.namespace)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        testing::{
            DEMO,
            demo,
            parse,
            with,
        },
        *,
    };

    #[test]
    fn the_opening_unfolds_every_definition_of_the_namespace() {
        let spec = parse(&format!("def outside : Nat := 1\n\n{DEMO}")).expect("it parses");
        assert_eq!(
            spec.opening(),
            "(try set_option linter.unusedSimpArgs false in \
             simp only [Demo.double, Demo.double_even, Demo.double_mono]) <;> intros <;> "
        );
    }

    #[test]
    fn a_proof_lives_under_its_namespace_by_the_name_after_it() {
        assert_eq!(
            demo().proof_path(Path::new("proofs"), "Demo.double_even"),
            PathBuf::from("proofs/Demo/double_even.lean")
        );
        assert_eq!(
            demo().proof_path(Path::new("proofs"), "Demo.inv.always"),
            PathBuf::from("proofs/Demo/inv.always.lean")
        );
    }

    #[test]
    fn only_the_props_are_properties_and_they_keep_their_order() {
        assert_eq!(demo().properties, ["Demo.double_even", "Demo.double_mono"]);
    }

    #[test]
    fn a_property_may_be_indented_or_follow_its_doc_on_the_line() {
        let spec = with("  def indented : Prop := True\n/-- why -/ def documented : Prop := True")
            .expect("it parses");
        assert_eq!(
            spec.properties,
            [
                "Demo.double_even",
                "Demo.double_mono",
                "Demo.indented",
                "Demo.documented"
            ]
        );
    }

    #[test]
    fn a_name_takes_the_identifier_characters_of_lean() {
        let spec = parse(&DEMO.replace("double_mono", "double_mono'")).expect("it parses");
        assert_eq!(spec.properties, ["Demo.double_even", "Demo.double_mono'"]);
    }

    #[test]
    fn a_definition_whose_type_only_starts_with_prop_is_not_a_property() {
        let spec = with("def lift : Prop → Prop := id\ndef pair : Prop × Prop := (True, True)")
            .expect("it parses");
        assert_eq!(spec.properties, ["Demo.double_even", "Demo.double_mono"]);
    }

    #[test]
    fn a_property_in_a_comment_is_not_one() {
        let spec = with(
            "/-\ndef gone : Prop := True\nnamespace Model, below.\n-/\n-- def also_gone : Prop := True",
        )
        .expect("it parses");
        assert_eq!(spec.namespace, "Demo");
        assert_eq!(spec.properties, ["Demo.double_even", "Demo.double_mono"]);
    }

    #[test]
    fn a_property_formal_cannot_register_is_refused() {
        for written in [
            "@[simp] def tagged : Prop := True",
            "protected def guarded : Prop := True",
        ] {
            let refused = with(written);
            assert!(
                matches!(refused, Err(SpecError::UnregisteredProperty { .. })),
                "{written}: {refused:?}"
            );
        }
    }

    #[test]
    fn a_property_outside_the_namespace_is_refused() {
        let refused = parse(&format!(
            "{DEMO}\ndef outside : Prop := False\n\nnamespace Demo\n\ndef inside : Prop := True\n\nend Demo\n"
        ));
        assert!(
            matches!(refused, Err(SpecError::UnregisteredProperty { ref line, .. }) if line.contains("outside")),
            "{refused:?}"
        );
    }

    #[test]
    fn a_spec_with_two_namespaces_is_refused() {
        let refused = parse(&format!(
            "{DEMO}\nnamespace Other\ndef p : Prop := True\nend Other\n"
        ));
        assert!(
            matches!(refused, Err(SpecError::Namespaces { .. })),
            "{refused:?}"
        );
    }

    #[test]
    fn a_spec_that_runs_code_is_refused() {
        let refused = parse(&format!("{DEMO}\n#eval 1\n"));
        assert!(
            matches!(refused, Err(SpecError::RunsCode { .. })),
            "{refused:?}"
        );
    }

    #[test]
    fn a_spec_without_a_namespace_or_a_property_is_refused() {
        assert!(matches!(
            parse("def p : Prop := True\n"),
            Err(SpecError::UnregisteredProperty { .. })
        ));
        assert!(matches!(
            parse("def n : Nat := 1\n"),
            Err(SpecError::NoNamespace(_))
        ));
        assert!(matches!(
            parse("namespace E\ndef n : Nat := 1\nend E\n"),
            Err(SpecError::NoLeanProperties(_))
        ));
        assert!(matches!(
            LeanSpec::load("Relative.lean"),
            Err(SpecError::NotAbsolute { .. })
        ));
    }

    #[test]
    fn a_spec_that_ends_in_a_comment_or_a_string_is_refused() {
        for end in ["/-", "def s := \"a"] {
            let text = format!("namespace S\ndef p : Prop := True\nend S\n{end}");
            let refused = LeanSpec::parse(&PathBuf::from("/specs/S.lean"), &text);
            assert!(matches!(refused, Err(SpecError::EndsOpen(_))), "{end}");
        }
    }

    #[test]
    fn a_commented_property_after_a_quote_character_is_not_a_property() {
        let text = "namespace S\ndef q : Char := '\\\"' /- \"\ndef ghost : Prop := True\n-/\ndef p : Prop := True\nend S\n";
        let spec = LeanSpec::parse(&PathBuf::from("/specs/S.lean"), text).expect("a spec");
        assert_eq!(spec.properties, ["S.p"]);
    }

    #[test]
    fn lean_reads_a_spec_without_its_comments() {
        let text = "namespace S\n/-- a -/\ndef p : Prop := True -- b\nend S\n";
        let spec = LeanSpec::parse(&PathBuf::from("/specs/S.lean"), text).expect("a spec");
        assert!(
            spec.source
                .starts_with("namespace S\n        \ndef p : Prop := True     \nend S\n")
        );
    }

    #[test]
    fn a_property_may_break_across_lines_and_an_abbreviation_is_refused() {
        let spec =
            with("def split :\n  Prop := True\ndef late : Prop\n  := True").expect("it parses");
        assert_eq!(
            spec.properties,
            [
                "Demo.double_even",
                "Demo.double_mono",
                "Demo.split",
                "Demo.late"
            ]
        );
        let refused = with("abbrev shorthand : Prop := True");
        assert!(
            matches!(refused, Err(SpecError::UnregisteredProperty { .. })),
            "{refused:?}"
        );
    }
}
