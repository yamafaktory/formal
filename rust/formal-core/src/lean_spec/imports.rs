//! The specs and the libraries that a spec imports.

use std::{
    fs,
    path::{
        Path,
        PathBuf,
    },
};

use crate::{
    lean_text::{
        blank_comments,
        ends_open,
        imports,
        screened,
    },
    specs::SpecError,
};

const SPEC_IMPORT: &str = "Spec.";

const LIBRARY_IMPORT: &str = "Formal.";

pub(super) const LIBRARY_PATH: &str = "<formal>";

pub(super) fn resolved_by_formal(module: &str) -> bool {
    module.starts_with(SPEC_IMPORT) || module.starts_with(LIBRARY_IMPORT)
}

pub(super) const LIBRARIES: [(&str, &str); 3] = [
    ("Recursion", include_str!("../../lean/Recursion.lean")),
    ("Temporal", include_str!("../../lean/Temporal.lean")),
    ("Unicode", include_str!("../../lean/Unicode.lean")),
];

pub(super) fn imported_specs(path: &Path, text: &str) -> Result<Vec<(PathBuf, String)>, SpecError> {
    let root = path.parent().unwrap_or(path);
    let mut read = Vec::new();
    visit(root, path, text, &mut vec![path.to_path_buf()], &mut read)?;
    Ok(read)
}

fn visit(
    root: &Path,
    path: &Path,
    text: &str,
    importing: &mut Vec<PathBuf>,
    read: &mut Vec<(PathBuf, String)>,
) -> Result<(), SpecError> {
    for import in imports(text.trim_start_matches('\u{feff}')) {
        let library = import.module.strip_prefix(LIBRARY_IMPORT);
        let imported = match (library, import.module.strip_prefix(SPEC_IMPORT)) {
            (Some(name), _) => Path::new(LIBRARY_PATH).join(format!("{name}.lean")),
            (None, Some(name)) => root.join(format!("{}.lean", name.replace('.', "/"))),
            (None, None) => continue,
        };
        if read.iter().any(|(done, _)| *done == imported) {
            continue;
        }
        if let Some(name) = library {
            let Some((_, library_text)) = LIBRARIES.iter().find(|(known, _)| *known == name) else {
                let known: Vec<String> = LIBRARIES
                    .iter()
                    .map(|(known, _)| format!("`{LIBRARY_IMPORT}{known}`"))
                    .collect();
                return Err(SpecError::NoSuchLibrary {
                    spec: path.to_path_buf(),
                    import: import.module.clone(),
                    known: known.join(", "),
                });
            };
            read.push((imported, (*library_text).to_string()));
            continue;
        }
        if let Some(start) = importing.iter().position(|seen| *seen == imported) {
            let chain: Vec<String> = importing[start..]
                .iter()
                .chain(std::iter::once(&imported))
                .map(|step| step.display().to_string())
                .collect();
            return Err(SpecError::ImportCycle {
                chain: chain.join(" → "),
            });
        }
        let imported_text = fs::read_to_string(&imported).map_err(|_| SpecError::NoSuchImport {
            spec: path.to_path_buf(),
            import: import.module.clone(),
            path: imported.clone(),
        })?;
        if let Some(found) = screened(&imported_text) {
            return Err(SpecError::RunsCode {
                path: imported,
                found,
            });
        }
        importing.push(imported.clone());
        visit(root, &imported, &imported_text, importing, read)?;
        if ends_open(&imported_text) {
            return Err(SpecError::EndsOpen(imported));
        }
        importing.pop();
        read.push((imported, blank_comments(&imported_text)));
    }
    Ok(())
}

pub(super) fn import_lines<'a>(modules: impl Iterator<Item = &'a str>) -> Vec<String> {
    let mut lines: Vec<String> = Vec::new();
    for module in modules {
        let line = format!("import {module}");
        if !lines.contains(&line) {
            lines.push(line);
        }
    }
    lines
}

#[cfg(test)]
mod tests {
    use tempfile::TempDir;

    use super::{
        super::{
            LeanSpec,
            testing::{
                TEXT,
                USES,
                write,
            },
        },
        *,
    };

    #[test]
    fn importing_formal_temporal_brings_formal_s_library_once_and_an_unknown_library_is_refused() {
        let dir = TempDir::new().expect("a temporary directory");
        write(
            &dir,
            "Base.lean",
            "import Formal.Temporal\n\nnamespace Base\n\ndef q : Prop := True\n\nend Base\n",
        );
        let path = write(
            &dir,
            "Live.lean",
            "import Formal.Temporal\nimport Spec.Base\n\nnamespace Live\n\ndef p : Prop := Temporal.always (0 : Nat) (fun n (_ : Unit) => n) (fun n => n = 0)\n\nend Live\n",
        );
        let spec = LeanSpec::load(&path).expect("it loads");
        assert_eq!(
            spec.source.matches("namespace Temporal").count(),
            1,
            "{}",
            spec.source
        );
        assert!(
            spec.source.contains("theorem leadsTo_of_measure"),
            "{}",
            spec.source
        );
        assert!(!spec.source.contains("import Formal"), "{}", spec.source);
        assert!(spec.source.find("namespace Temporal") < spec.source.find("namespace Base"));
        assert!(spec.source.find("namespace Base") < spec.source.find("namespace Live"));
        let unknown = write(
            &dir,
            "Unknown.lean",
            "import Formal.Missing\n\nnamespace Unknown\n\ndef p : Prop := True\n\nend Unknown\n",
        );
        assert_eq!(
            LeanSpec::load(&unknown)
                .map(|spec| spec.source)
                .map_err(|error| error.to_string()),
            Err(format!(
                "{unknown} imports `Formal.Missing`, which formal does not ship. formal ships `Formal.Recursion`, `Formal.Temporal`, `Formal.Unicode`"
            ))
        );
    }

    #[test]
    fn a_string_of_an_imported_spec_adds_no_definition() {
        let dir = TempDir::new().expect("a temporary directory");
        write(
            &dir,
            "Lib.lean",
            "namespace Lib\n\ndef msg : String :=\n  \"use def fake here\"\n\ndef triple (n : Nat) : Nat := 3 * n\n\nend Lib\n",
        );
        let spec = LeanSpec::load(&write(
            &dir,
            "User.lean",
            "import Spec.Lib\n\nnamespace User\n\ndef p : Prop := ∀ n, Lib.triple n = 3 * n\n\nend User\n",
        ))
        .expect("it loads");
        assert!(
            spec.definitions.contains(&"Lib.triple".to_string()),
            "{:?}",
            spec.definitions
        );
        assert!(
            spec.definitions.iter().all(|name| !name.ends_with("fake")),
            "{:?}",
            spec.definitions
        );
    }

    #[test]
    fn the_definitions_of_an_imported_spec_are_unfolded_too() {
        let dir = TempDir::new().expect("a temporary directory");
        write(&dir, "Text.lean", TEXT);
        let spec = LeanSpec::load(&write(&dir, "Uses.lean", USES)).expect("it loads");
        assert!(
            spec.definitions.contains(&"Text.blank".to_string()),
            "{:?}",
            spec.definitions
        );
        assert!(spec.opening().contains("Text.blank"), "{}", spec.opening());
        let live = LeanSpec::load(&write(
            &dir,
            "Live.lean",
            "import Formal.Temporal\n\nnamespace Live\n\ndef p : Prop := True\n\nend Live\n",
        ))
        .expect("it loads");
        assert!(
            live.definitions
                .iter()
                .all(|name| !name.starts_with("Temporal.")),
            "{:?}",
            live.definitions
        );
    }

    #[test]
    fn an_imported_definition_keeps_the_name_lean_gives_it() {
        let dir = TempDir::new().expect("a temporary directory");
        write(
            &dir,
            "Base.lean",
            "namespace Base\n\nnamespace Inner\n\ndef k : Nat := 1\n\nend Inner\n\ndef two : Nat := 2\n\ndef _root_.top : Nat := 3\n\nend Base\n",
        );
        let spec = LeanSpec::load(&write(
            &dir,
            "Uses.lean",
            "import Spec.Base\n\nnamespace Uses\n\ndef p : Prop := Base.two = 2\n\nend Uses\n",
        ))
        .expect("it loads");
        for name in ["Base.Inner.k", "Base.two", "top"] {
            assert!(
                spec.definitions.contains(&name.to_string()),
                "{name}: {:?}",
                spec.definitions
            );
        }
        assert!(
            spec.definitions
                .iter()
                .all(|name| name != "Inner.k" && !name.contains("_root_")),
            "{:?}",
            spec.definitions
        );
    }

    #[test]
    fn an_imported_spec_comes_before_the_spec_and_its_imports_go_to_the_top() {
        let dir = TempDir::new().expect("a temporary directory");
        write(&dir, "Text.lean", TEXT);
        let spec = LeanSpec::load(&write(&dir, "Uses.lean", USES)).expect("it loads");
        assert_eq!(spec.properties, ["Uses.blank_is_all_space"]);
        assert!(
            spec.source.starts_with("import Mathlib\n"),
            "{}",
            spec.source
        );
        assert!(!spec.source.contains("Spec.Text"), "{}", spec.source);
        let text = spec
            .source
            .find("namespace Text")
            .expect("the import is in");
        let uses = spec.source.find("namespace Uses").expect("the spec is in");
        assert!(text < uses, "{}", spec.source);
        let composed = spec.compose("Uses.blank_is_all_space", "theorem t : True := trivial");
        assert!(
            composed.lean_code.starts_with("import Mathlib\n"),
            "{}",
            composed.lean_code
        );
        assert!(
            composed.lean_code.contains("namespace Text"),
            "{}",
            composed.lean_code
        );
    }

    #[test]
    fn a_spec_without_a_spec_import_reads_as_its_own_text() {
        let dir = TempDir::new().expect("a temporary directory");
        let text = TEXT.replace("end Text", "def p : Prop := True\n\nend Text");
        let spec = LeanSpec::load(&write(&dir, "Text.lean", &text)).expect("it loads");
        assert_eq!(spec.source, text);
    }

    #[test]
    fn a_spec_imported_twice_comes_in_once_and_a_nested_name_is_a_directory() {
        let dir = TempDir::new().expect("a temporary directory");
        write(&dir, "Lib/Text.lean", TEXT);
        write(
            &dir,
            "Words.lean",
            "import Spec.Lib.Text\n\nnamespace Words\n\ndef none : List Char := []\n\nend Words\n",
        );
        let path = write(
            &dir,
            "Uses.lean",
            &USES.replace(
                "import Spec.Text",
                "import Spec.Lib.Text\nimport Spec.Words",
            ),
        );
        let spec = LeanSpec::load(&path).expect("it loads");
        assert_eq!(
            spec.source.matches("namespace Text").count(),
            1,
            "{}",
            spec.source
        );
        assert!(spec.source.find("namespace Text") < spec.source.find("namespace Words"));
    }

    #[test]
    fn every_import_resolves_from_the_directory_of_the_spec_the_session_opens_on() {
        let dir = TempDir::new().expect("a temporary directory");
        write(&dir, "Text.lean", TEXT);
        write(
            &dir,
            "Lib/Inner.lean",
            "import Spec.Text\n\nnamespace Inner\n\nend Inner\n",
        );
        let top = write(
            &dir,
            "Top.lean",
            &USES.replace("import Spec.Text", "import Spec.Lib.Inner"),
        );
        assert!(LeanSpec::load(&top).is_ok(), "{:?}", LeanSpec::load(&top));
        let inner = write(
            &dir,
            "Lib/Inner.lean",
            "import Spec.Text\n\nnamespace Inner\n\ndef p : Prop := True\n\nend Inner\n",
        );
        assert!(
            matches!(LeanSpec::load(&inner), Err(SpecError::NoSuchImport { ref path, .. }) if path.ends_with("Lib/Text.lean")),
            "{:?}",
            LeanSpec::load(&inner)
        );
    }

    #[test]
    fn a_missing_import_a_cycle_and_an_import_that_runs_code_are_refused() {
        let dir = TempDir::new().expect("a temporary directory");
        let path = write(&dir, "Uses.lean", USES);
        assert!(
            matches!(LeanSpec::load(&path), Err(SpecError::NoSuchImport { ref import, .. }) if import == "Spec.Text"),
            "{:?}",
            LeanSpec::load(&path)
        );
        write(
            &dir,
            "Text.lean",
            &format!("import Spec.Uses\n{TEXT}").replace(
                "import Spec.Uses\nimport Mathlib",
                "import Mathlib\nimport Spec.Uses",
            ),
        );
        assert!(
            matches!(LeanSpec::load(&path), Err(SpecError::ImportCycle { .. })),
            "{:?}",
            LeanSpec::load(&path)
        );
        write(&dir, "Text.lean", &format!("{TEXT}\n#eval 1\n"));
        assert!(
            matches!(LeanSpec::load(&path), Err(SpecError::RunsCode { ref found, .. }) if found == "#eval"),
            "{:?}",
            LeanSpec::load(&path)
        );
    }
}
