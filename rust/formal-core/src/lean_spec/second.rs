//! A second model of the same code.

use std::{
    collections::{
        BTreeMap,
        BTreeSet,
    },
    path::PathBuf,
};

use super::{
    LeanSpec,
    blanked,
    compare::{
        Compared,
        from_lean,
    },
    draw::POOL,
    imports::{
        import_lines,
        resolved_by_formal,
    },
};
use crate::{
    lean_text::imports,
    specs::SpecError,
};

pub(super) const APART_MARK: &str = "formal-apart";

const SECOND_NAMESPACE: &str = "FormalSecond";

const APART_HELPERS: &str = "namespace FormalDraw
def apart {α β : Type} [Lean.ToJson α] [Lean.ToJson β] (f g : α → β) (drawn : List α)
    (pool : Unit → List α) : Lean.Json :=
  let differ (x : α) := answer (Lean.toJson (f x)) != answer (Lean.toJson (g x))
  let seen := drawn.map fun x => (Lean.toJson x).compress
  let pool := (pool ()).filter fun x => !seen.contains (Lean.toJson x).compress
  let found := (drawn ++ pool).filter differ
  Lean.Json.mkObj [(\"apart\", Lean.toJson ((found.take 10).map fun x => [Lean.toJson x, Lean.toJson (f x), Lean.toJson (g x)])),
    (\"tried\", Lean.toJson (drawn.length + pool.length))]
end FormalDraw";

/// A spec of both models, with one property for each function of the first that a function of the
/// second describes too: the two give the same answer on every input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Second {
    /// Both specs, then the properties.
    pub spec: LeanSpec,
    /// The functions of the two models that name the same code.
    pub pairs: Vec<Pair>,
}

/// A function of the first model and the function of the second that names the same code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pair {
    /// The function of the first model.
    pub first: String,
    /// The function of the second model.
    pub second: String,
    /// The property that states the two equal.
    pub id: String,
}

/// The inputs where the two functions of a pair answer differently, each with both answers.
#[derive(Clone, Debug, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Apart {
    /// Each input, then the first model's answer, then the second's.
    pub apart: Vec<(serde_json::Value, serde_json::Value, serde_json::Value)>,
    /// How many inputs the search tried.
    pub tried: u32,
}

/// What the file that compares the two models printed for the function `first`.
#[must_use]
pub fn read_apart(first: &str, printed: &[&str]) -> Option<Apart> {
    let mark = format!("{APART_MARK} {first} ");
    let mut lines = printed.iter().filter_map(|line| line.strip_prefix(&mark));
    let line = lines.next()?;
    if lines.next().is_some() {
        return None;
    }
    from_lean(line).ok()
}

fn target(compared: &Compared) -> String {
    match &compared.read {
        Ok(code) => format!("{} {}", code.path.display(), code.name),
        Err(_) => compared
            .code
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" "),
    }
}

impl LeanSpec {
    /// The spec of this model and `other`, with a property for each function of this model that
    /// a function of `other` compares with the same code: the two answer the same on every input.
    ///
    /// # Errors
    ///
    /// [`SpecError`] when `other` opens this spec's namespace, reads one of its files, or compares
    /// no function with the code of one of this spec.
    pub fn second(&self, other: &LeanSpec) -> Result<Second, SpecError> {
        if other.namespace == self.namespace {
            return Err(SpecError::SameNamespace {
                first: self.files[0].clone(),
                second: other.files[0].clone(),
                namespace: self.namespace.clone(),
            });
        }
        let mutable = self.mutable();
        let mut properties = Vec::new();
        let pairs: Vec<Pair> = self
            .compared
            .iter()
            .filter(|first| mutable.contains(&first.function.as_str()))
            .filter_map(|first| {
                let second = other
                    .compared
                    .iter()
                    .find(|second| target(second) == target(first))?;
                let name = first
                    .function
                    .strip_prefix(&format!("{}.", self.namespace))
                    .unwrap_or(&first.function);
                let valid = if self.has_valid(&first.function) {
                    format!("_root_.{}.valid x → ", first.function)
                } else {
                    String::new()
                };
                properties.push(format!(
                    "example : type_of% _root_.{} = type_of% _root_.{} := rfl\n\
                     def {SECOND_NAMESPACE}.{name} : Prop := ∀ x, {valid}_root_.{} x = _root_.{} x",
                    first.function, second.function, first.function, second.function
                ));
                Some(Pair {
                    first: first.function.clone(),
                    second: second.function.clone(),
                    id: format!("{SECOND_NAMESPACE}.{name}"),
                })
            })
            .collect();
        if pairs.is_empty() {
            return Err(SpecError::NoPairs {
                first: self.files[0].clone(),
                second: other.files[0].clone(),
            });
        }
        let source = self.joint_source(other, properties);
        let mut definitions: Vec<String> = self
            .definitions
            .iter()
            .chain(&other.definitions)
            .cloned()
            .chain(pairs.iter().map(|pair| pair.id.clone()))
            .collect();
        definitions.sort();
        definitions.dedup();
        let mut sampled: Vec<String> = self.sampled.iter().chain(&other.sampled).cloned().collect();
        sampled.sort();
        sampled.dedup();
        Ok(Second {
            spec: LeanSpec {
                files: self.files.iter().chain(&other.files).cloned().collect(),
                source,
                namespace: SECOND_NAMESPACE.to_string(),
                properties: pairs.iter().map(|pair| pair.id.clone()).collect(),
                incomplete: None,
                compared: Vec::new(),
                sampled,
                machine: None,
                definitions,
                closing: Vec::new(),
                parts: Vec::new(),
                tail: String::new(),
                ranges: BTreeMap::new(),
                unbounded: BTreeSet::new(),
                bare: false,
            },
            pairs,
        })
    }

    fn joint_source(&self, other: &LeanSpec, properties: Vec<String>) -> String {
        let mut read: Vec<&PathBuf> = Vec::new();
        let mut texts: Vec<String> = Vec::new();
        for spec in [self, other] {
            for (path, text) in &spec.parts {
                if read.contains(&path) {
                    continue;
                }
                read.push(path);
                let text = text.trim_start_matches('\u{feff}');
                texts.push(blanked(text, &imports(text)));
                if *path == spec.files[0] {
                    texts.extend(spec.closing.iter().cloned());
                }
            }
        }
        let modules: Vec<String> = [self, other]
            .iter()
            .flat_map(|spec| &spec.parts)
            .flat_map(|(_, text)| imports(text.trim_start_matches('\u{feff}')))
            .map(|import| import.module)
            .filter(|module| !resolved_by_formal(module))
            .collect();
        let mut lines = import_lines(modules.iter().map(String::as_str));
        lines.extend(texts);
        lines.push(self.tail.clone());
        lines.push(other.tail.clone());
        lines.extend(properties);
        format!("{}\n", lines.join("\n"))
    }

    /// The file that runs both functions of each of `pairs` on the inputs this model draws for
    /// the first and on [`POOL`] more, and prints what [`read_apart`] reads. Each pair prints one
    /// line.
    #[must_use]
    pub fn apart(&self, second: &Second, pairs: &[&Pair]) -> String {
        let mut lines = second.spec.compare_prelude(None);
        lines.push(APART_HELPERS.to_string());
        for pair in pairs {
            lines.push(self.drawn_line(&pair.first));
            lines.push(format!(
                "open FormalCompare in\n#eval IO.println (\"{APART_MARK} {} \" ++ \
                 (FormalDraw.apart _root_.{} _root_.{} _root_.{}.formal_drawn \
                 (fun _ => FormalDraw.inputs [] {POOL} {POOL}{})).compress)",
                pair.first,
                pair.first,
                pair.second,
                pair.first,
                self.valid_filter(&pair.first)
            ));
        }
        format!("{}\n", lines.join("\n"))
    }
}

#[cfg(test)]
mod tests {
    use std::fs;

    use tempfile::TempDir;

    use super::{
        super::testing::{
            SMALL,
            in_directory,
        },
        *,
    };

    fn second_of(dir: &TempDir, text: &str) -> Result<Second, SpecError> {
        let first = in_directory(
            dir,
            SMALL,
            &[("src/small.py", "def small(n):\n    return n < 60\n")],
        );
        let path = dir.path().join("specs/Other.lean");
        fs::write(&path, text).expect("written");
        first.second(&LeanSpec::load(path.to_str().expect("the path is text")).expect("it loads"))
    }

    #[test]
    fn a_second_model_pairs_each_function_that_names_the_same_code() {
        let dir = TempDir::new().expect("a temporary directory");
        let other = SMALL
            .replace("Small", "Other")
            .replace("def small (n", "def tiny (n")
            .replace("small n = true", "tiny n = true")
            .replace("def small.inputs", "def tiny.inputs")
            .replace("n < 60\n\ndef tiny", "n ≤ 59\n\ndef tiny");
        let second = second_of(&dir, &other).expect("the models pair");
        assert_eq!(
            second.pairs,
            [Pair {
                first: "Small.small".to_string(),
                second: "Other.tiny".to_string(),
                id: "FormalSecond.small".to_string(),
            }]
        );
        assert_eq!(second.spec.properties, ["FormalSecond.small"]);
        assert!(second.spec.source.ends_with(
            "example : type_of% _root_.Small.small = type_of% _root_.Other.tiny := rfl\n\
             def FormalSecond.small : Prop := ∀ x, _root_.Small.small x = _root_.Other.tiny x\n"
        ));
        assert!(second.spec.source.contains("namespace Small\n"));
        assert!(second.spec.source.contains("namespace Other\n"));
    }

    #[test]
    fn a_file_both_models_read_is_read_once_and_valid_inputs_bound_the_pair() {
        let dir = TempDir::new().expect("a temporary directory");
        let timed = |name: &str| {
            format!("import Formal.Temporal\n\n{}", SMALL.replace("Small", name)).replace(
                "def below",
                "def small.valid (n : Int) : Prop := n ≠ 0\n\ndef below",
            )
        };
        let first = in_directory(
            &dir,
            &timed("Small"),
            &[("src/small.py", "def small(n):\n    return n < 60\n")],
        );
        let path = dir.path().join("specs/Other.lean");
        fs::write(&path, timed("Other").replace("small.valid", "other_valid")).expect("written");
        let other = LeanSpec::load(path.to_str().expect("the path is text")).expect("it loads");
        let second = first.second(&other).expect("the models pair");
        assert_eq!(second.spec.source.matches("namespace Temporal").count(), 1);
        assert_eq!(first.source.matches("namespace Temporal").count(), 1);
        assert!(second.spec.source.ends_with(
            "def FormalSecond.small : Prop := ∀ x, _root_.Small.small.valid x → \
             _root_.Small.small x = _root_.Other.small x\n"
        ));
    }

    #[test]
    fn a_second_model_in_the_same_namespace_or_naming_other_code_is_refused() {
        let dir = TempDir::new().expect("a temporary directory");
        assert!(matches!(
            second_of(&dir, &SMALL.replace("def small (n", "def tiny (n").replace("small n", "tiny n").replace("small.inputs", "tiny.inputs")),
            Err(SpecError::SameNamespace { namespace, .. }) if namespace == "Small"
        ));
        assert!(matches!(
            second_of(
                &dir,
                &SMALL
                    .replace("Small", "Other")
                    .replace("src/small.py small", "src/small.py large")
            ),
            Err(SpecError::NoPairs { .. })
        ));
    }
}
