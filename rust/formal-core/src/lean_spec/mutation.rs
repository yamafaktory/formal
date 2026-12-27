//! The mutants of a compared function, and what they say about its inputs and properties.

use super::{
    LeanSpec,
    compare::{
        Advice,
        from_lean,
    },
    draw::POOL,
    search::{
        COUNTED,
        Search,
        search_of,
    },
    syntax::names,
};

const MUTATION_IMPORT: &str = "FormalMutate";

const MUTANT_MARK: &str = "formal-mutant ";

pub(super) const SEPARATE_MARK: &str = "formal-separate";

const LINT_MARK: &str = "formal-lint ";

const STEPS_HELPER: &str = "namespace FormalSteps
open Lean Meta Elab Command
partial def lists (type : Expr) (listed : Bool) (seen : IO.Ref NameSet) : MetaM (List Name) := do
  let type ← whnfR type
  let some name := type.getAppFn.constName? | return []
  let args := type.getAppArgs
  if name == ``List || name == ``Array then return ← lists args[0]! true seen
  let env ← getEnv
  let some (.inductInfo info) := env.find? name | return []
  let held := (← args.toList.mapM fun arg => lists arg listed seen).flatten
  if (env.getModuleIdxFor? name).isSome then return held
  let [made] := info.ctors | return if listed then name :: held else held
  if (← seen.get).contains name then return held
  seen.modify (·.insert name)
  let fields ← instantiateForall (← inferType (.const made type.getAppFn.constLevels!)) (args.take info.numParams)
  let found ← forallTelescopeReducing fields fun fields _ =>
    fields.toList.mapM fun field => do lists (← inferType field) listed seen
  seen.modify (·.erase name)
  return held ++ found.flatten
elab \"#formal_steps \" id:ident : command => do
  let f := id.getId
  let some ci := (← getEnv).find? f | return
  let found ← liftTermElabM <| forallTelescopeReducing ci.type fun inputs _ =>
    inputs.toList.mapM fun input => do lists (← inferType input) false (← IO.mkRef {})
  for name in found.flatten.eraseDups do
    logInfo m!\"formal-lint {f}\\x1fthe inputs hold a list of {name.componentsRev.head!}: drawn \\
      lists can miss a fault that needs one order of steps (`formal guide machines`)\"
end FormalSteps";

/// The module that changes one operation or numeral of a compared function at a time, and
/// searches for an input that tells each change apart when the drawn inputs do not.
pub const MUTATE_SOURCE: &str = include_str!("../../lean/FormalMutate.lean");

/// What the search for inputs that tell changes apart found for one function.
#[derive(Debug, serde::Deserialize)]
pub struct Separated {
    /// Each input it added, with the spec's answer.
    pub added: Vec<(serde_json::Value, serde_json::Value)>,
    /// The changes no input tells apart, by index.
    pub same: Vec<u32>,
}

/// What the separation file printed for `function`, when it printed one line that reads.
#[must_use]
pub fn read_separation(function: &str, printed: &[&str]) -> Option<Separated> {
    let mark = format!("{SEPARATE_MARK} {function} ");
    let line = printed.iter().find_map(|line| line.strip_prefix(&mark))?;
    from_lean(line).ok()
}

/// A compared function with one operation or numeral changed, and its answers on the inputs.
#[derive(Clone, Debug, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Mutant {
    /// The function, as `<namespace>.<name>`.
    pub function: String,
    /// Which change, counted from 0 in the function.
    pub index: u32,
    /// The change, such as "`Int.fmod` for `%`".
    pub said: String,
    /// Whether the changed function gives the function's answer to each drawn input.
    pub same: bool,
}

/// What the mutation file printed.
#[derive(Clone, Debug, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Mutation {
    /// Each mutant that ran, in the order Lean printed them.
    pub mutants: Vec<Mutant>,
    /// Each operation of a compared function that Lean defines where the code may not.
    pub lints: Vec<Advice>,
}

/// The mutants and the lints that the mutation file printed.
#[must_use]
pub fn read_mutation(printed: &[&str]) -> Mutation {
    let mutants = printed
        .iter()
        .flat_map(|said| said.lines())
        .filter_map(|line| {
            let mut fields = line.strip_prefix(MUTANT_MARK)?.split('\u{1f}');
            let (function, index, said, same) = (
                fields.next()?,
                fields.next()?,
                fields.next()?,
                fields.next()?,
            );
            Some(Mutant {
                function: function.to_string(),
                index: index.parse().ok()?,
                said: said.to_string(),
                same: same.trim_end().parse().ok()?,
            })
        })
        .collect();
    let lints = printed
        .iter()
        .filter_map(|line| {
            let (subject, said) = line.strip_prefix(LINT_MARK)?.split_once('\u{1f}')?;
            Some(Advice {
                subject: subject.to_string(),
                said: said.trim_end().to_string(),
            })
        })
        .collect();
    Mutation { mutants, lints }
}

impl LeanSpec {
    pub(super) fn separate_line(&self, function: &str) -> String {
        format!(
            "#formal_separate {function} (fun _ => FormalDraw.inputs [] {POOL} {POOL}{})",
            self.valid_filter(function)
        )
    }

    /// The file that searches, for each of `functions`, an input that tells apart each change
    /// the drawn inputs give the function's answers. Each function prints one line:
    /// [`SEPARATE_MARK`], the function, and what [`read_separation`] reads.
    #[must_use]
    pub fn separation(&self, functions: &[&str]) -> String {
        let mut lines = self.compare_prelude(Some(MUTATION_IMPORT));
        for function in functions {
            lines.push(self.drawn_line(function));
            lines.push(self.separate_line(function));
        }
        format!("{}\n", lines.join("\n"))
    }

    /// The compared functions formal can change: each one but the machine's `run`.
    #[must_use]
    pub fn mutable(&self) -> Vec<&str> {
        self.compared
            .iter()
            .map(|compared| compared.function.as_str())
            .filter(|function| !self.is_replayed(function))
            .collect()
    }

    /// The file that changes one operation or numeral of each of `functions` at a time and
    /// says whether each change keeps the function's answers on its inputs, then prints the lints of each.
    #[must_use]
    pub fn mutation(&self, functions: &[&str]) -> String {
        let mut lines = self.compare_prelude(Some(MUTATION_IMPORT));
        lines.extend(functions.iter().map(|function| self.drawn_line(function)));
        if names(&self.key_source(), &["inductive"]) {
            lines.push(STEPS_HELPER.to_string());
            lines.extend(
                functions
                    .iter()
                    .map(|function| format!("#formal_steps {function}")),
            );
        }
        lines.extend(
            functions
                .iter()
                .map(|function| format!("#formal_mutate {function}")),
        );
        format!("{}\n", lines.join("\n"))
    }

    /// The property `id` with the mutant at `position` of a weak search in place of its function.
    #[must_use]
    pub fn weak_id(id: &str, position: usize) -> String {
        format!("{id}.formal_weak_{position}")
    }

    /// The file that searches each property of `ids` that is not an invariant again, with each
    /// function of `mutants` replaced by the mutant of that index.
    ///
    /// Each search is for [`LeanSpec::weak_id`]. A property that does not name the function
    /// gets no definition, so Lean answers its line with an error.
    #[must_use]
    pub fn weak_search(&self, mutants: &[(&str, u32)], ids: &[&str]) -> Search {
        let ids: Vec<&str> = ids
            .iter()
            .copied()
            .filter(|id| self.invariant_of(id).is_none())
            .collect();
        let mut lines = self.search_prelude(&[MUTATION_IMPORT]);
        let mut searched = Vec::new();
        for (position, (function, index)) in mutants.iter().enumerate() {
            lines.push(format!(
                "#formal_weak {function} {index} {position} {}",
                ids.join(" ")
            ));
            for id in &ids {
                let weak = Self::weak_id(id, position);
                let line = search_of(&weak, &format!("_root_.{weak}"));
                lines.extend([
                    COUNTED.to_string(),
                    format!("#formal_direct {function} {id} {line}"),
                ]);
                searched.push((weak, u32::try_from(lines.len()).unwrap_or(u32::MAX)));
            }
        }
        Search {
            lean_code: format!("{}\n", lines.join("\n")),
            lines: searched,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        super::testing::{
            COUNTER,
            parse,
        },
        *,
    };

    const RING: &str = include_str!("../../../../tests/fixtures/check/ring_differs/Ring.lean");

    #[test]
    fn the_mutation_file_reads_formal_mutate_and_changes_each_function_but_run() {
        let spec = parse(RING).expect("it parses");
        assert_eq!(spec.mutable(), ["Ring.wrap"]);
        let file = spec.mutation(&spec.mutable());
        assert!(
            file.starts_with("import Lean.Data.Json\nimport Plausible\nimport FormalMutate\n"),
            "{file}"
        );
        assert!(
            file.ends_with(
                "def _root_.Ring.wrap.formal_drawn := FormalDraw.inputs _root_.Ring.wrap.inputs 100 (seeds := { ints := [] ++ FormalDraw.near (formal_numerals% _root_.Ring.wrap.valid) false, strings := [] }) |>.filter fun input => decide (_root_.Ring.wrap.valid input)\n#formal_mutate Ring.wrap\n"
            ),
            "{file}"
        );
    }

    #[test]
    fn a_function_named_run_is_changed_unless_a_machine_makes_its_runs() {
        let source = "namespace Log\n\ninductive Op where\n  | add\n  | clear\n\n\
                      /-- code: log.rs run -/\ndef run (ops : List Op) : Nat := ops.length\n\n\
                      def run.inputs : List (List Op) := []\n\n\
                      def empty : Prop := run [] = 0\n\nend Log\n";
        let spec = parse(source).expect("it parses");
        assert_eq!(spec.mutable(), ["Log.run"]);
        assert!(
            spec.mutation(&spec.mutable())
                .ends_with("\n#formal_steps Log.run\n#formal_mutate Log.run\n")
        );
        assert_ne!(
            spec.answers_key("Log.run"),
            "a314253f2dda4b7b5818df0f7801a4d6ddfe041b24301085116a98e69ce808d9"
        );
        let machine = COUNTER.replace("def step", "/-- code: counter.rs step -/\ndef step");
        let machine = parse(&machine).expect("it parses");
        assert_eq!(machine.compared[0].function, "Counter.run");
        assert_eq!(machine.mutable(), [] as [&str; 0]);
    }

    #[test]
    fn mutants_and_lints_are_read_from_what_lean_printed() {
        let printed = [
            "formal-lint Ring.wrap\u{1f}`%` with no guard that the divisor is not 0",
            "formal-mutant Ring.wrap\u{1f}0\u{1f}`Int.fmod` for `%`\u{1f}true\n\
             formal-mutant Ring.wrap\u{1f}1\u{1f}`Int.tmod` for `%`\u{1f}false\n",
            "formal-mutant Ring.wrap\u{1f}2\u{1f}broken",
            "something else",
        ];
        let read = read_mutation(&printed);
        assert_eq!(
            read.lints,
            [Advice {
                subject: "Ring.wrap".to_string(),
                said: "`%` with no guard that the divisor is not 0".to_string(),
            }]
        );
        let said: Vec<(u32, &str, bool)> = read
            .mutants
            .iter()
            .map(|mutant| (mutant.index, mutant.said.as_str(), mutant.same))
            .collect();
        assert_eq!(
            said,
            [
                (0, "`Int.fmod` for `%`", true),
                (1, "`Int.tmod` for `%`", false)
            ]
        );
    }

    #[test]
    fn a_function_whose_name_holds_a_space_keeps_its_mutants_and_lints() {
        let printed = [
            "formal-lint T.«my fn»\u{1f}Nat subtraction stops at 0",
            "formal-mutant T.«my fn»\u{1f}0\u{1f}`1` for `0`\u{1f}false",
        ];
        let read = read_mutation(&printed);
        assert_eq!(read.lints[0].subject, "T.«my fn»");
        assert_eq!(read.mutants[0].function, "T.«my fn»");
        assert_eq!(read.mutants[0].said, "`1` for `0`");
    }

    #[test]
    fn the_weak_search_points_each_line_at_a_mutated_property_and_skips_invariants() {
        let spec = parse(RING).expect("it parses");
        let search = spec.weak_search(&[("Ring.wrap", 0), ("Ring.wrap", 3)], &["Ring.in_range"]);
        let lines: Vec<&str> = search.lean_code.lines().collect();
        assert_eq!(
            search
                .lines
                .iter()
                .map(|(id, _)| id.as_str())
                .collect::<Vec<_>>(),
            ["Ring.in_range.formal_weak_0", "Ring.in_range.formal_weak_1"]
        );
        for (id, line) in &search.lines {
            let at = lines[usize::try_from(*line).expect("a line") - 1];
            assert!(at.contains(&format!("example : _root_.{id}")), "{at}");
        }
        assert!(
            search
                .lean_code
                .contains("#formal_weak Ring.wrap 3 1 Ring.in_range\n")
        );
        assert!(search.lean_code.contains("import FormalMutate\n"));
    }
}
