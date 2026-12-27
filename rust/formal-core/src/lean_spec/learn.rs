//! The files of the learner, which proposes invariants.

use std::sync::OnceLock;

use regex::Regex;

use super::{
    HOLDS_COMMAND,
    LeanSpec,
    blanked,
    imports::{
        LIBRARIES,
        import_lines,
    },
    induction::{
        GROUND,
        START_FIRST,
        obtained,
        tuple,
    },
    syntax::pattern,
};
use crate::lean_text::{
    imports,
    names_code,
};

const FINITE_MODULE: &str = "FormalFinite";

const LEARN_MODULE: &str = "FormalLearn";

const OPEN_FINITE: &str = "open scoped FormalFinite";

const WIDER: &str =
    "attribute [local instance] FormalFinite.lists FormalLearn.small FormalLearn.keyed";

const RUNTIME_SIZE: &str = "initialize FormalFinite.input : String ← do
  match ← IO.getEnv \"FORMAL_INPUT\" with
  | some path => IO.FS.readFile path
  | none => return \"\"
def FormalFinite.lines : List String := FormalFinite.input.splitOn \"\\n\"
def FormalFinite.words : List String := (FormalFinite.lines.headD \"\").splitOn \" \"
def FormalFinite.size : Nat := ((FormalFinite.words.getD 1 \"\").toNat?).getD 2";

pub(super) const LEARN_MARK: &str = "formal-learned";

pub(super) const LEARNED: &str = "formal_learned";

pub(super) const FINITE_MARK: &str = "formal-finite";

const FINITE_BUDGET: u32 = 30_000;

const FINITE_DEPTH: u32 = 12;

const LEARN_VARS: u32 = 2;

const LEARN_STATES: u32 = 3_000;

const CHECK_STATES: u32 = 500;

const CHOOSE_STATES: u32 = 1_500;

const NEAR_STATES: u32 = 20_000;

const DRAWN_STATES: u32 = 30_000;

const BLOCK_STATES: u32 = 1_500;

const LEARN_LITERALS: u32 = 5;

const LEARN_ROUNDS: u32 = 14;

const LAYERS: u32 = 10;

const LEVEL_STATES: u32 = 1_500;

const LAYER_DRAWN: u32 = 120_000;

const LAYER_STATES: u32 = 4_000;

const LAYER_LITERALS: u32 = 4;

/// Which clauses formal learns.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Clauses {
    /// Those that hold for every value of their variables.
    Plain,
    /// Those that may also say that some value satisfies a relation.
    Existential,
    /// Those that may also compare two numbers of the state.
    Comparing,
    /// Those that may also name a constant of the spec, or say that two values satisfy a relation.
    Constant,
    /// Those that may also say that a number of the state equals a variable or a constant, compare two
    /// numbers or the length of a list, or say that some node below a count lacks a mark.
    /// They come from longer runs and an instance with more nodes, and name as few fields as they can.
    Equal,
}

/// What the learning printed, one entry per clause or layer.
#[must_use]
pub fn read_learned(printed: &[&str]) -> Vec<String> {
    printed
        .iter()
        .filter(|message| message.starts_with(LEARN_MARK))
        .flat_map(|message| message.split(LEARN_MARK))
        .map(|text| text.split_whitespace().collect::<Vec<_>>().join(" "))
        .filter(|text| !text.is_empty() && !names_code(text))
        .collect()
}

fn maybe(size: Option<u32>) -> &'static str {
    if size.is_some() { "" } else { "#formal_maybe " }
}

/// The spec with an `abbrev` for each `def`, so that Lean can decide a condition that uses a helper.
/// formal's own library stays as it is, because its proofs need its definitions closed.
fn softened(source: &str) -> String {
    static CLASSICAL: OnceLock<Regex> = OnceLock::new();
    static DEF: OnceLock<Regex> = OnceLock::new();
    for (_, library) in LIBRARIES {
        if let Some((before, after)) = source.split_once(library.trim()) {
            return [&softened(before), library.trim(), &softened(after)].concat();
        }
    }
    let computable = pattern(&CLASSICAL, || {
        r"\bnoncomputable\b|\bopen[ \t]+Classical[ \t]+in\b".to_string()
    })
    .replace_all(source.trim_start_matches('\u{feff}'), "");
    pattern(&DEF, || r"\bdef\b".to_string())
        .replace_all(&computable, "abbrev")
        .into_owned()
}

impl LeanSpec {
    /// The file that prints invariants it reads from the step of the machine. A field holds what
    /// a step wrote only when some arguments made the step's guard true. When the guard reads a
    /// flag that the same step sets, one value of the other keys at most holds what it wrote.
    #[must_use]
    pub fn history(&self) -> Option<String> {
        let namespace = &self.namespace;
        let state = self.state()?;
        let action = self.action()?;
        let mut lines = self.after_spec(&[LEARN_MODULE]);
        lines.push(format!(
            "#formal_history \"{LEARN_MARK}\" {namespace}.{state} {namespace}.step {action} {namespace}.init"
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    pub(super) fn instance(
        &self,
        size: Option<u32>,
        module: &str,
    ) -> Option<(Vec<String>, String)> {
        let namespace = &self.namespace;
        let machine = self.machine.as_ref()?;
        let declared = machine.action.as_ref()?;
        let action = self.action()?;
        let softened = softened(&self.source);
        let soft_imports = imports(&softened);
        let mut lines = import_lines(
            std::iter::once(module).chain(soft_imports.iter().map(|import| import.module.as_str())),
        );
        lines.push(size.map_or_else(
            || RUNTIME_SIZE.to_string(),
            |size| format!("def FormalFinite.size : Nat := {size}"),
        ));
        lines.push("instance : FormalFinite.Bound := ⟨FormalFinite.size⟩".to_string());
        lines.push("axiom FormalFinite.assumed {p : Prop} : p".to_string());
        lines.push("instance : FormalFinite.Assume := ⟨FormalFinite.assumed⟩".to_string());
        lines.push("set_option synthInstance.maxSize 2000".to_string());
        lines.push(OPEN_FINITE.to_string());
        lines.push(blanked(&softened, &soft_imports));
        let state = self.state();
        let conditions = !machine.conditions.is_empty();
        let optional = if conditions { maybe(size) } else { "" };
        let samples = |known: &String| {
            let samples = if self.sampled.contains(known) {
                format!("{namespace}.{known}.samples")
            } else {
                format!("formal_samples {namespace}.{known}")
            };
            format!("{optional}instance : FormalFinite.Samples {namespace}.{known} := ⟨{samples}⟩")
        };
        lines.extend(
            machine
                .types
                .iter()
                .filter(|known| *known != declared && Some(*known) != state.as_ref())
                .map(samples),
        );
        lines.extend(self.deriving(Some(machine), &["Repr"], maybe(size)));
        lines.extend(self.deriving(Some(machine), &["BEq", "Hashable"], optional));
        if conditions {
            lines.extend(self.deriving(Some(machine), &["DecidableEq"], optional));
            lines.push(samples(declared));
            lines.push("attribute [local instance] FormalFinite.part".to_string());
        }
        Some((lines, action))
    }

    fn witnessed(&self, invariant: &str) -> String {
        let name = format!("{}.{invariant}", self.namespace);
        format!(
            "instance (s : _) : FormalFinite.Witness ({name} s) := by unfold {name}; infer_instance"
        )
    }

    /// The file that searches an instance of the machine, where `Nat` has `size` values, for a
    /// trace that breaks `invariant`.
    #[must_use]
    pub fn finite(&self, invariant: &str, size: u32) -> Option<String> {
        let namespace = &self.namespace;
        let (mut lines, action) = self.instance(Some(size), FINITE_MODULE)?;
        lines.push(self.witnessed(invariant));
        lines.push(format!(
            "open {namespace} in #eval IO.println (FormalFinite.report \"{FINITE_MARK}\" \"{invariant}\" \
             (FormalFinite.walk {namespace}.init {namespace}.step (formal_samples {action}) \
             (fun s => FormalFinite.Witness.run ({namespace}.{invariant} s)) {FINITE_DEPTH} {FINITE_BUDGET}))"
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    fn learner(
        &self,
        invariants: &[&str],
        size: Option<u32>,
        clauses: Clauses,
        wider: bool,
        body: &str,
    ) -> Option<String> {
        let maybe = maybe(size);
        let namespace = &self.namespace;
        let state = self.state()?;
        let (mut lines, action) = self.instance(size, LEARN_MODULE)?;
        let sampler = if wider {
            let at = lines.iter().position(|line| line == OPEN_FINITE)?;
            lines.insert(at + 1, WIDER.to_string());
            "formal_some"
        } else {
            "formal_listed"
        };
        for line in &mut lines {
            *line = line.replace("⟨formal_samples ", &format!("⟨{sampler} "));
        }
        let types = &self.machine.as_ref()?.types;
        lines.extend(
            types
                .iter()
                .filter(|declared| **declared != state)
                .chain(types.iter().filter(|declared| **declared == state))
                .map(|declared| {
                    format!(
                        "open FormalLearn in\n{maybe}instance : FormalLearn.Draw {namespace}.{declared} := formal_draw {namespace}.{declared}"
                    )
                }),
        );
        lines.extend(invariants.iter().map(|name| self.witnessed(name)));
        let sources: Vec<String> = std::iter::once("step")
            .chain(invariants.iter().copied())
            .map(|name| format!("{namespace}.{name}"))
            .collect();
        lines.push(format!(
            "open {namespace} FormalLearn in\n\
             def FormalLearn.lang : FormalLearn.Lang {namespace}.{state} := formal_lang {namespace}.{state} {LEARN_VARS} {} from {}\n\
             open {namespace} in\n\
             def FormalLearn.actions := ({sampler} {action})\n\
             {body}",
            clauses as u8,
            sources.join(" ")
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    /// The program that learns clauses for `invariants`, which takes its stage as an argument.
    #[must_use]
    pub fn program(&self, invariants: &[&str], kind: Clauses) -> Option<String> {
        self.native(invariants, kind, false)
    }

    /// The program of [`LeanSpec::program`] for a machine whose actions hold a list, or whose state
    /// holds a function of another type than `Nat`. It draws short lists, and takes a sample of
    /// the actions when there are many.
    #[must_use]
    pub fn wider_program(&self, invariants: &[&str]) -> Option<String> {
        self.native(invariants, Clauses::Plain, true)
    }

    fn native(&self, invariants: &[&str], kind: Clauses, wider: bool) -> Option<String> {
        if self.source.contains("export") {
            return None;
        }
        let namespace = &self.namespace;
        let state = self.state()?;
        let conditions: Vec<String> = invariants
            .iter()
            .filter(|name| self.is_condition(name))
            .map(|name| format!("\"{name}\""))
            .collect();
        let held: Vec<String> = invariants
            .iter()
            .map(|name| {
                format!(
                    "(\"{name}\", fun (s : {namespace}.{state}) => FormalFinite.Witness.run ({namespace}.{name} s))"
                )
            })
            .collect();
        let action = self.action()?;
        let body = format!(
            "open {namespace} in\n\
             def main : IO Unit :=\n  \
             FormalLearn.serve ⟨\"{LEARN_MARK}\", {LEARN_STATES}, {CHECK_STATES}, {LEARN_LITERALS}, {NEAR_STATES}, {DRAWN_STATES}, {BLOCK_STATES}, {CHOOSE_STATES}, {LEARN_ROUNDS}⟩ {action}.ctorIdx\n    \
             {namespace}.init {namespace}.step FormalLearn.actions [{}] [{}] FormalLearn.lang {}\n    \
             (FormalFinite.words.headD \"\") (\"\\n\".intercalate (FormalFinite.lines.drop 1))",
            held.join(", "),
            conditions.join(", "),
            kind as u8
        );
        self.learner(invariants, None, kind, wider, &body)
    }

    /// The file that learns the clauses true in every state an instance of the machine reaches.
    #[must_use]
    pub fn candidates(&self, invariants: &[&str], size: u32, kind: Clauses) -> Option<String> {
        let namespace = &self.namespace;
        let state = self.state()?;
        let blocking = match kind {
            Clauses::Plain | Clauses::Equal => "cs".to_string(),
            Clauses::Existential | Clauses::Comparing | Clauses::Constant => format!(
                "(FormalLearn.blocking lang (FormalLearn.draw {namespace}.{state} {BLOCK_STATES}) cs)"
            ),
        };
        self.learner(
            invariants,
            Some(size),
            kind,
            false,
            &format!(
                "#eval do\n  \
                 let lang := FormalLearn.lang\n  \
                 if lang.atoms.isEmpty then return\n  \
                 let reached := FormalLearn.reach {namespace}.init {namespace}.step FormalLearn.actions {LEARN_STATES}\n  \
                 let cs := FormalLearn.clauses lang reached {LEARN_LITERALS}\n  \
                 IO.println s!\"{LEARN_MARK} {{repr {blocking}.toList}}\""
            ),
        )
    }

    /// The file that keeps the clauses that a larger instance does not break.
    #[must_use]
    pub fn surviving(
        &self,
        invariants: &[&str],
        clauses: &str,
        size: u32,
        kind: Clauses,
    ) -> Option<String> {
        let namespace = &self.namespace;
        self.learner(
            invariants,
            Some(size),
            kind,
            false,
            &format!(
                "#eval do\n  \
                 let cs : List (List (Nat × Bool)) := {clauses}\n  \
                 let reached := FormalLearn.reach {namespace}.init {namespace}.step FormalLearn.actions {CHECK_STATES}\n  \
                 let full := 2 ^ reached.size - 1\n  \
                 let tab := FormalLearn.table FormalLearn.lang reached\n  \
                 IO.println s!\"{LEARN_MARK} {{repr (cs.filter fun c => FormalLearn.truth full tab c == full)}}\""
            ),
        )
    }

    /// The file that picks the clauses that block the states from which a step breaks
    /// `invariants`.
    #[must_use]
    pub fn choosing(
        &self,
        invariants: &[&str],
        clauses: &str,
        size: u32,
        kind: Clauses,
    ) -> Option<String> {
        let namespace = &self.namespace;
        let state = self.state()?;
        let holds = |names: &[&str]| {
            std::iter::once("true".to_string())
                .chain(names.iter().map(|name| {
                    format!("(FormalFinite.Witness.run ({namespace}.{name} s)).isNone")
                }))
                .collect::<Vec<_>>()
                .join(" && ")
        };
        let kept = self.kept_by_steps(invariants);
        self.learner(
            invariants,
            Some(size),
            kind,
            false,
            &format!(
                "#eval do\n  \
                 let cs : Array (List (Nat × Bool)) := ({clauses} : List (List (Nat × Bool))).toArray\n  \
                 let reached := FormalLearn.reach {namespace}.init {namespace}.step FormalLearn.actions {LEARN_STATES}\n  \
                 let all := FormalLearn.near reached {NEAR_STATES} ++ FormalLearn.draw {namespace}.{state} {DRAWN_STATES}\n  \
                 let chosen := FormalLearn.choose all {namespace}.step FormalLearn.actions (fun s => {}) (fun s => {}) FormalLearn.lang cs {CHOOSE_STATES} {LEARN_ROUNDS}\n  \
                 for i in FormalLearn.lang.mirrors cs chosen do IO.println s!\"{LEARN_MARK} {{FormalLearn.text FormalLearn.lang (cs.getD i [])}}\"",
                holds(&kept),
                holds(invariants)
            ),
        )
    }

    /// The file that learns the clauses true within each number of actions.
    #[must_use]
    pub fn levels(&self, name: &str, size: u32) -> Option<String> {
        let namespace = &self.namespace;
        self.learner(
            &[name],
            Some(size),
            Clauses::Plain,
            false,
            &format!(
                "#eval do\n  \
                 let levels := FormalLearn.levels {namespace}.init {namespace}.step FormalLearn.actions {LAYERS} {LEVEL_STATES}\n  \
                 let cs := levels.map fun reached => FormalLearn.clauses FormalLearn.lang reached {LAYER_LITERALS}\n  \
                 IO.println s!\"{LEARN_MARK} {{repr (cs.map Array.toList).toList}}\""
            ),
        )
    }

    /// The file that picks a layer of clauses for each number of actions, so that each layer
    /// leads to the next.
    #[must_use]
    pub fn layering(&self, name: &str, clauses: &str, size: u32) -> Option<String> {
        let namespace = &self.namespace;
        let state = self.state()?;
        let target = format!("(FormalFinite.Witness.run ({namespace}.{name} s)).isNone");
        self.learner(
            &[name],
            Some(size),
            Clauses::Plain,
            false,
            &format!(
                "#eval do\n  \
                 let cs : List (List (List (Nat × Bool))) := {clauses}\n  \
                 let all := FormalLearn.sample ((FormalLearn.draw {namespace}.{state} {LAYER_DRAWN}).filter fun s => {target}) {LAYER_STATES}\n  \
                 match FormalLearn.layers all {namespace}.step FormalLearn.actions (fun s => {target}) FormalLearn.lang (cs.map List.toArray).toArray {LAYERS} {LEARN_ROUNDS} with\n  \
                 | none => pure ()\n  \
                 | some layers => for layer in layers do\n    \
                 IO.println s!\"{LEARN_MARK} {{\";\".intercalate (\"layer\" :: layer.map fun c => FormalLearn.text FormalLearn.lang c)}}\""
            ),
        )
    }

    /// The file that states that the invariant `name` holds after any list of actions no longer
    /// than `layers`.
    #[must_use]
    pub fn layered(&self, name: &str, layers: &[Vec<String>]) -> Option<String> {
        let namespace = &self.namespace;
        let state = self.state()?;
        let id = format!("{namespace}.{name}.formal_symbolic");
        let part = |at: usize, of: usize| format!("formal_layer_{at}_{of}");
        let parts = |at: usize| -> Vec<String> {
            let rest = (0..layers[at].len()).map(|of| part(at, of));
            std::iter::once(name.to_string()).chain(rest).collect()
        };
        let holds = |at: usize, state: &str| {
            let parts = parts(at);
            let parts: Vec<&str> = parts.iter().map(String::as_str).collect();
            self.conjunction(&parts, state)
        };
        let last = layers.len().checked_sub(1)?;
        let mut lines = self.after_spec(&[GROUND]);
        for (at, layer) in layers.iter().enumerate() {
            for (of, clause) in layer.iter().enumerate() {
                lines.push(format!(
                    "def _root_.{namespace}.{} (s : _root_.{namespace}.{state}) : Prop := {clause}",
                    part(at, of)
                ));
            }
        }
        let closed = |at: usize, first: &str| {
            let before = parts(at.saturating_sub(1));
            let now = parts(at);
            let names: Vec<&str> = std::iter::once(name)
                .chain(before.iter().skip(1).map(String::as_str))
                .chain(now.iter().skip(1).map(String::as_str))
                .collect();
            self.closed(&names, first)
        };
        let start: Vec<String> = parts(0)
            .iter()
            .map(|part| {
                format!(
                    "(show _root_.{namespace}.{part} _root_.{namespace}.init by {})",
                    closed(0, START_FIRST)
                )
            })
            .collect();
        for at in 0..last {
            let assumed = holds(at, "s");
            let split = obtained(parts(at).len());
            for (of, part) in parts(at + 1).iter().enumerate() {
                lines.push(format!(
                    "theorem _root_.{namespace}.formal_layer_step_{at}_{of} (s : _) (a : _) (h : {assumed}) : _root_.{namespace}.{part} (_root_.{namespace}.step s a) := by\n  \
                     {split}cases a <;> {}",
                    closed(at + 1, "")
                ));
            }
        }
        let run = format!("(List.foldl _root_.{namespace}.step s l)");
        for at in (0..=last).rev() {
            let own = if parts(at).len() == 1 { "h" } else { "h.1" };
            let next = if at == last {
                "exact absurd len (Nat.not_succ_le_zero _)".to_string()
            } else {
                let steps: Vec<String> = (0..parts(at + 1).len())
                    .map(|of| format!("_root_.{namespace}.formal_layer_step_{at}_{of} s a h"))
                    .collect();
                format!(
                    "exact _root_.{namespace}.formal_layer_run_{} _ {} l (Nat.le_of_succ_le_succ len)",
                    at + 1,
                    tuple(&steps)
                )
            };
            lines.push(format!(
                "theorem _root_.{namespace}.formal_layer_run_{at} (s : _) (h : {}) (l : List _) (len : l.length ≤ {}) : _root_.{namespace}.{name} {run} := by\n  \
                 cases l with\n  | nil => exact {own}\n  | cons a l => {next}",
                holds(at, "s"),
                last - at
            ));
        }
        lines.push(format!(
            "def _root_.{id} : Prop := ∀ actions, actions.length ≤ {last} → _root_.{namespace}.{name} (List.foldl _root_.{namespace}.step _root_.{namespace}.init actions)\n\
             theorem _root_.{id}.holds : _root_.{id} :=\n  \
             fun actions len => _root_.{namespace}.formal_layer_run_0 _ {} actions len\n\
             {HOLDS_COMMAND} \"{id}\"",
            tuple(&start)
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    /// The spec with `learned` as further invariants, and their definitions, for a proof.
    #[must_use]
    pub fn with_learned(&self, learned: &[String]) -> Option<(Self, String)> {
        let namespace = &self.namespace;
        let state = self.state().filter(|_| !learned.is_empty())?;
        let names: Vec<String> = (0..learned.len())
            .map(|at| format!("{LEARNED}_{at}"))
            .collect();
        let mut lines = Vec::new();
        for (name, clause) in names.iter().zip(learned) {
            lines.push(format!(
                "def _root_.{namespace}.{name} (s : _root_.{namespace}.{state}) : Prop := {clause}"
            ));
        }
        let definitions = lines.join("\n");
        let mut spec = self.clone();
        spec.source.extend(["\n", definitions.as_str(), "\n"]);
        for name in &names {
            spec.definitions.push(format!("{namespace}.{name}"));
        }
        spec.machine.as_mut()?.invariants.extend(names);
        Some((spec, definitions))
    }
}

#[cfg(test)]
mod tests {
    use super::{
        super::{
            broken::read_finite,
            testing::{
                COUNTER,
                FLIP,
                parse,
            },
        },
        *,
    };

    #[test]
    fn printed_text_that_runs_code_is_dropped() {
        let learned = format!("{LEARN_MARK} a ∨ b");
        let running = format!("{LEARN_MARK} (by run_tac f)");
        let commented = format!("{LEARN_MARK} /- ; #eval 1 -/ True");
        assert_eq!(read_learned(&[&learned, &running, &commented]), ["a ∨ b"]);
        let broken = format!("{FINITE_MARK} p broken 0\u{1f}[by run_tac f]");
        assert_eq!(read_finite("p", &[&broken]), None);
    }

    #[test]
    fn a_learned_clause_becomes_an_invariant_of_the_proof_and_not_of_the_spec() {
        let spec = parse(COUNTER).expect("it parses");
        let clause = "s.count = 0".to_string();
        let (extended, definitions) = spec
            .with_learned(std::slice::from_ref(&clause))
            .expect("a machine");
        assert_eq!(
            extended.invariants(),
            ["count_below_three", "formal_learned_0"]
        );
        assert_eq!(spec.invariants(), ["count_below_three"]);
        assert!(definitions.contains("def _root_.Counter.formal_learned_0 (s : _root_.Counter.State) : Prop := s.count = 0"), "{definitions}");
        assert!(extended.source.ends_with(&format!("{definitions}\n")));
        assert!(!spec.source.contains("formal_learned"));
        assert!(spec.with_learned(&[]).is_none());
    }

    #[test]
    fn a_spec_that_exports_a_symbol_gets_no_native_program() {
        let spec = parse(COUNTER).expect("it parses");
        let program = |spec: &LeanSpec| spec.program(&["count_below_three"], Clauses::Plain);
        assert!(program(&spec).is_some_and(|text| text.contains("def main : IO Unit")));
        let exporting = parse(&COUNTER.replace("def step", "@[export lean_nat_add] def step"));
        assert_eq!(program(&exporting.expect("it parses")), None);
    }

    #[test]
    fn a_wider_program_adds_its_instances_and_samples_the_actions() {
        let spec = parse(COUNTER).expect("it parses");
        let plain = spec
            .program(&["count_below_three"], Clauses::Plain)
            .expect("a machine");
        assert!(!plain.contains(WIDER) && plain.contains("(formal_listed Counter.Action)"));
        let wider = spec
            .wider_program(&["count_below_three"])
            .expect("a machine");
        assert_eq!(
            wider
                .replace(&format!("{WIDER}\n"), "")
                .replace("formal_some", "formal_listed"),
            plain
        );
    }

    #[test]
    fn existential_clauses_are_learned_only_when_asked_for() {
        let spec = parse(COUNTER).expect("it parses");
        let asked = |kind| {
            spec.candidates(&["count_below_three"], 3, kind)
                .expect("a machine")
        };
        let lang = "formal_lang Counter.State 2";
        assert!(asked(Clauses::Plain).contains(&format!("{lang} 0 from")));
        assert!(asked(Clauses::Existential).contains(&format!("{lang} 1 from")));
        assert!(asked(Clauses::Comparing).contains(&format!("{lang} 2 from")));
        assert!(asked(Clauses::Constant).contains(&format!("{lang} 3 from")));
        assert!(asked(Clauses::Equal).contains(&format!("{lang} 4 from")));
    }

    #[test]
    fn the_history_file_reads_the_step_of_the_machine() {
        let spec = parse(COUNTER).expect("it parses");
        let history = spec.history().expect("a machine");
        assert!(history.starts_with("import FormalLearn\n"), "{history}");
        assert!(
            history.ends_with("#formal_history \"formal-learned\" Counter.State Counter.step Counter.Action Counter.init\n"),
            "{history}"
        );
        assert_eq!(
            parse(&COUNTER.replace("def init", "def start"))
                .expect("it parses")
                .history(),
            None
        );
    }

    #[test]
    fn the_layered_bound_states_every_list_of_at_most_that_many_actions() {
        let spec = parse(COUNTER).expect("it parses");
        let layers = [vec!["s.count = 0".to_string()], Vec::new(), Vec::new()];
        let proof = spec
            .layered("count_below_three", &layers)
            .expect("a machine");
        assert!(proof.contains("formal_symbolic : Prop := ∀ actions, actions.length ≤ 2 → _root_.Counter.count_below_three (List.foldl _root_.Counter.step _root_.Counter.init actions)\n"), "{proof}");
        assert!(proof.contains("def _root_.Counter.formal_layer_0_0 (s : _root_.Counter.State) : Prop := s.count = 0\n"), "{proof}");
        assert!(
            proof.ends_with("#formal_holds \"Counter.count_below_three.formal_symbolic\"\n"),
            "{proof}"
        );
        assert_eq!(spec.layered("count_below_three", &[]), None);
    }

    #[test]
    fn the_softened_copy_leaves_the_library_as_it_is() {
        let spec = parse(FLIP).expect("it parses");
        let soft = softened(&spec.source);
        assert!(soft.contains(include_str!("../../lean/Temporal.lean").trim()));
        assert!(soft.contains("abbrev done (s : State) : Prop"));
    }

    #[test]
    fn every_spelling_of_noncomputable_is_softened() {
        for spelling in [
            "noncomputable  def f := 1",
            "noncomputable abbrev f := 1",
            "noncomputable private def f := 1",
            "open Classical in noncomputable def f := 1",
            "noncomputable section",
        ] {
            let soft = softened(spelling);
            assert!(
                !soft.contains("noncomputable") && !soft.contains("Classical"),
                "{soft}"
            );
        }
    }

    #[test]
    fn the_softened_copy_lets_lean_decide_a_helper_predicate() {
        for (spelled, soft) in [
            (
                "def near (a b : Nat) : Prop := a = b",
                "abbrev near (a b : Nat) : Prop := a = b",
            ),
            (
                "noncomputable def near (a b : Nat) :\n    Prop :=\n  a = b",
                " abbrev near (a b : Nat) :\n    Prop :=\n  a = b",
            ),
            (
                "def near : Nat → Prop := fun _ => True",
                "abbrev near : Nat → Prop := fun _ => True",
            ),
            (
                "def two : Nat := 2\ndef near : Prop := True",
                "abbrev two : Nat := 2\nabbrev near : Prop := True",
            ),
            (
                "def near (k : Nat := 0) : Prop := k = 0",
                "abbrev near (k : Nat := 0) : Prop := k = 0",
            ),
            (
                "def near : Nat → Prop\n  | x => x = 0",
                "abbrev near : Nat → Prop\n  | x => x = 0",
            ),
            (
                "def near (x : Nat) := x = 0",
                "abbrev near (x : Nat) := x = 0",
            ),
            (
                "/-- why -/ @[simp] private def near : Prop := True",
                "/-- why -/ @[simp] private abbrev near : Prop := True",
            ),
            (
                "theorem default : undef = undef := rfl",
                "theorem default : undef = undef := rfl",
            ),
        ] {
            assert_eq!(softened(spelled), soft);
        }
    }
}
