//! The runner against a real Lean, not a fixture.
//!
//! Nothing else in the port can answer whether formal still checks proofs. These
//! pay a Mathlib import each, so there are few of them and each asks several
//! questions.
//!
//! They do nothing where Lean or the Lake project is not there — a machine that
//! cannot run Lean has no verdict to give.

use std::{
    collections::HashSet,
    fs,
    path::Path,
    time::{
        Duration,
        Instant,
    },
};

use formal_core::{
    hints::Table,
    lean_spec::{
        Answer,
        Evaluated,
        Explored,
        LeanSpec,
        Recorded,
        Traced,
        cover,
        read_apart,
        read_evaluation,
        read_exploration,
        read_search,
        read_separation,
        read_traces,
        unmarked,
    },
};
use formal_lean::{
    env::Env,
    run::Runner,
    sandbox::{
        Mode,
        Sandbox,
    },
    toolchain::Toolchain,
    verifier::BatchEntry,
};

fn runner() -> Option<Runner> {
    let runner = Runner::from_env();
    let project = &runner.paths().lean_project_dir;
    (project.join("lakefile.toml").is_file() && project.join(".lake").is_dir()).then_some(runner)
}

#[test]
fn formal_first_names_a_goal_by_the_text_a_person_reads() {
    let Some(runner) = runner() else {
        return;
    };
    let result = runner.verify(
        "import FormalGround\n\n\
         theorem t : ∀ n : Nat, n = 1 → n + 0 = 1 := by\n  \
         intro n h\n  \
         formal_first [assumption | (omega; done)]\n\n\
         #eval IO.println s!\"read {mixHash (hash \"n + 0 = 1\") (hash 2)}\"\n",
        None,
    );
    assert!(result.success, "{}", result.output);
    let printed = result.printed();
    let said = |prefix: &str| {
        printed
            .iter()
            .find_map(|line| line.strip_prefix(prefix))
            .map(|rest| rest.trim().to_string())
    };
    let read = said("read ").expect("the hash of the text");
    assert_eq!(said("formal_first "), Some(format!("{read}:0")));
}

#[test]
fn formal_first_moves_on_from_a_branch_that_logs_an_error_as_first_does() {
    let Some(runner) = runner() else {
        return;
    };
    for combinator in ["first |", "formal_first ["] {
        let close = if combinator == "first |" { "" } else { "]" };
        let result = runner.verify(
            &format!(
                "import FormalGround\n\n\
                 theorem t (n : Nat) (h : n = 1) : n + 0 = 1 := by\n  \
                 {combinator} (simp only [missing, Nat.add_zero]; exact h) | omega{close}\n"
            ),
            None,
        );
        assert!(result.success, "{combinator}: {}", result.output);
    }
}

const SHARDED: &str = r"import FormalGround

structure S where
  f : Nat → Nat
  owner : Nat → Nat → Bool
  sent : Nat → Nat → Nat → Bool

";

#[test]
fn formal_guard_splits_a_condition_that_simp_rewrote() {
    let Some(runner) = runner() else {
        return;
    };
    let proof = |close: &str| {
        r"import FormalGround

structure S where
  f : Nat → Nat

def size : Nat := 3

theorem t (s : S) (k : Nat) : ∀ i, (if k < size then { s with f := fun _ => 0 } else s).f i = 0 ∨ size ≤ k := by
  simp only [size]
  CLOSE
"
        .replace("CLOSE", close)
    };
    let split = runner.verify(&proof("split <;> intro i <;> simp_all"), None);
    assert!(split.output.contains("`split` failed"), "{}", split.output);
    let guard = runner.verify(
        &proof("formal_guard <;> intro i <;> simp_all <;> omega"),
        None,
    );
    assert!(guard.success, "{}", guard.output);
}

#[test]
fn formal_majority_finds_a_list_without_duplicates_behind_an_abbreviation() {
    let Some(runner) = runner() else {
        return;
    };
    let proof = |hypothesis: &str| {
        format!(
            "import FormalGround\n\nabbrev Distinct (l : List Nat) : Prop := l.Nodup\n\n\
             theorem t (l : List Nat) (h : {hypothesis}) : True := by\n  formal_majority\n  trivial\n"
        )
    };
    for named in ["l.Nodup", "Distinct l", "∀ n, Distinct (l.drop n)"] {
        let found = runner.verify(&proof(named), None);
        assert!(found.success, "{named}: {}", found.output);
    }
    let none = runner.verify(&proof("l.length = 3"), None);
    assert!(
        none.output.contains("no list without duplicates"),
        "{}",
        none.output
    );
}

#[test]
fn formal_witness_instantiates_the_goal_with_what_a_hypothesis_says_exists() {
    let Some(runner) = runner() else {
        return;
    };
    let proof = |close: &str| {
        format!(
            "{SHARDED}{}",
            r"theorem moved (s : S) (n m k v : Nat) (h : s.owner n k = true)
    (kept : ∀ j, (∃ w, s.owner w j = true) ∨ ∃ w u, s.sent w j u = true) :
    ∀ j, (∃ w, (if w = n ∧ j = k then false else s.owner w j) = true) ∨
      ∃ w u, (if w = m ∧ j = k ∧ u = v then true else s.sent w j u) = true := by
  CLOSE
"
            .replace("CLOSE", close)
        )
    };
    let ground = runner.verify(&proof("intros; formal_negate; formal_ground; grind"), None);
    assert!(
        ground.output.contains("`grind` has failed"),
        "{}",
        ground.output
    );
    let witness = runner.verify(&proof("intros; formal_witness <;> grind"), None);
    assert!(witness.success, "{}", witness.output);
}

#[test]
fn formal_witness_uses_only_terms_that_are_in_scope_and_well_typed() {
    let Some(runner) = runner() else {
        return;
    };
    let result = runner.verify(
        &format!(
            "{SHARDED}{}",
            r"theorem inner (f : Nat → Bool) (g : Nat → Nat → Bool) (k : Nat)
    (kept : ∀ j, g j j = false ∨ ∃ w, w = j ∧ f w = true) (h : g k k = true) :
    ∃ w, f w = true ∧ w = k := by
  formal_witness <;> grind

theorem chosen (s : S) (a b i k : Nat) (kept : ∀ j, s.f j = 0 ∨ ∃ w, s.owner w j = true)
    (h : s.f (if i = k then a else b) = 1) : ∃ w j, s.owner w j = true := by
  formal_witness <;> grind
"
        ),
        None,
    );
    assert!(result.success, "{}", result.output);
}

#[test]
fn formal_witness_tries_the_first_number_of_a_range() {
    let Some(runner) = runner() else { return };
    let proof = "\
import FormalGround
theorem first (n : Nat) (f : Nat → Bool) (some_ : n ≠ 0) (all : ∀ c, c < n → f c = false) :
    ∃ w, w < n ∧ f w = false := by
  formal_witness <;> grind
theorem known (n k : Nat) (h : k < n) : ∃ w, w < n ∧ k ≤ w := by
  formal_witness <;> grind
";
    let result = runner.verify(proof, None);
    assert!(result.success, "{:?}", result.errors);
}

#[test]
fn the_learner_draws_each_short_list_once() {
    let Some(runner) = runner() else { return };
    let proof = "\
import FormalLearn
open FormalFinite FormalLearn
local instance : Bound := ⟨3⟩
#eval
  let n := Draw.count (List Nat)
  let all := (List.range n).map (Draw.nth (α := List Nat))
  (n, all.eraseDups.length, all.all (·.length ≤ 3), all.all (·.all (· < 3)))
";
    let result = runner.verify(proof, None);
    assert!(result.success, "{:?}", result.errors);
    assert!(
        result.output.contains("(40, 40, true, true)"),
        "{}",
        result.output
    );
}

#[test]
fn the_learner_draws_a_type_with_several_constructors() {
    let Some(runner) = runner() else { return };
    let proof = "\
import FormalLearn
open FormalFinite FormalLearn
local instance : Bound := ⟨3⟩
inductive Kind where
  | plain
  | one (n : Nat)
  | two (n : Nat) (b : Bool)
deriving DecidableEq, Repr
instance : Draw Kind := formal_draw Kind
#eval
  let n := Draw.count Kind
  let all := (List.range n).map (Draw.nth (α := Kind))
  let varied := (List.range 40).map fun i => Draw.vary i (Kind.one 1)
  (n, all.eraseDups.length, varied.eraseDups.length, all.all fun k => (Draw.tables k).1 == k)
";
    let result = runner.verify(proof, None);
    assert!(result.success, "{:?}", result.errors);
    assert!(
        result.output.contains("(10, 10, 10, true)"),
        "{}",
        result.output
    );
}

fn evaluated(output: &str) -> Vec<String> {
    output
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .filter(|message| message["severity"] == "information")
        .filter_map(|message| Some(message["data"].as_str()?.trim().to_string()))
        .collect()
}

#[test]
fn the_learner_drops_a_clause_that_no_proof_can_keep() {
    let Some(runner) = runner() else { return };
    let proof = "\
import FormalLearn
open FormalFinite FormalLearn
local instance : Bound := ⟨6⟩
def among (l : List Nat) : Atom Nat := ⟨toString l, fun s _ => l.contains s, toString l, #[], 0⟩
def lang : Lang Nat := ⟨#[⟨#[], #[]⟩], [among [1, 2, 5], among [1], among [2]]⟩
def move (s : Nat) (a : Bool) : Nat :=
  if s == 1 || s == 2 then 3 else if s == 0 && a then 5 else s
def target (s : Nat) : Bool := s != 3
def pool : Array Nat := #[0, 1, 2, 4, 5]
def many : Array Nat := (Array.replicate 24 4).set! 12 2 |>.set! 13 1 |>.set! 14 0
def known : Array Clause := #[[(0, false)], [(1, false)], [(2, false)]]
def far : Nat := 1000000000000
#eval choose pool move [true, false] target target lang known 100 14
#eval choose many move [true, false] target target lang known 6 14
#eval choose pool move [true, false] target target lang #[[(0, false)]] 100 14
#eval widen #[(pool, #[1, 2])] move [true, false] lang known 20 far false
#eval widen #[(pool, #[1, 2])] move [true, false] lang #[[(0, false)]] 20 far false
";
    let result = runner.verify(proof, None);
    assert!(result.success, "{:?}", result.errors);
    assert_eq!(
        evaluated(&result.output),
        ["[1, 2]", "[1, 2]", "[]", "some ([1, 2], true)", "none"]
    );
}

#[test]
fn the_learner_keeps_a_clause_that_only_a_number_outside_the_instance_breaks() {
    let Some(runner) = runner() else { return };
    let proof = r"
import FormalLearn
open FormalFinite FormalLearn
namespace M
structure State where
  flag : Bool
  broken : Bool
  cur : Nat
  ok : Nat → Bool
inductive Action where
  | jump | down | reset | check
def init : State := ⟨false, false, 0, fun _ => false⟩
def missing (s : State) (v : Nat) : Prop := s.flag = true ∧ s.cur = v ∧ s.ok v = false
instance (s : State) (v : Nat) : Decidable (missing s v) := by unfold missing; infer_instance
def step (s : State) : Action → State
  | .jump => if s.flag = false then { s with flag := true, cur := 8, ok := fun q => if q = 8 then true else s.ok q } else s
  | .down => if s.cur ≠ 0 then { s with cur := s.cur - 1, ok := fun q => if q = s.cur - 1 then s.ok s.cur else s.ok q } else s
  | .reset => { s with flag := false, ok := fun _ => false }
  | .check => if missing s 0 then { s with broken := true } else s
def safe (s : State) : Prop := s.broken = false
end M
local instance : BEq M.State := ⟨fun a b => a.flag == b.flag && a.broken == b.broken && a.cur == b.cur && (List.range 10).all fun i => a.ok i == b.ok i⟩
local instance : Hashable M.State := ⟨fun a => hash (a.flag, a.broken, a.cur, (List.range 10).map a.ok)⟩
def acts : List M.Action := [.jump, .down, .reset, .check]
section
local instance : Bound := ⟨2⟩
instance : Draw M.State := formal_draw M.State
def lang : Lang M.State := formal_lang M.State 3 0 from M.step M.safe
def reached := reach M.init M.step acts 3000
def all := near reached 20000 ++ draw M.State 20000
def cs := clauses lang reached 3
def holds (s : M.State) : Bool := !s.broken
def said (cs : Array Clause) (chosen : List Nat) : List String :=
  (lang.mirrors cs chosen).map fun i => text lang (cs.getD i [])
#eval said cs (choose all M.step acts holds holds lang cs 1500 14)
#eval show IO _ from do
  let (cs, chosen) ← fewest ((sample all 6000).filter holds) M.step acts holds lang cs 1500 40 1000000000000
  return said cs chosen
end
";
    let result = runner.verify(proof, None);
    assert!(result.success, "{:?}", result.errors);
    let clause = "∀ v0 : Nat, (¬(_root_.M.missing s v0))";
    assert_eq!(
        evaluated(&result.output),
        [format!("[\"{clause}\"]"), format!("[\"{clause}\"]")]
    );
}

#[test]
fn formal_witness_gives_up_when_the_hypotheses_make_too_many_cases() {
    let Some(runner) = runner() else {
        return;
    };
    let result = runner.verify(
        &format!(
            "{SHARDED}{}",
            r"theorem many (s : S) (kept : ∀ j, s.f j = 0 ∨ (∃ w, s.f w = 1) ∨ ∃ w, s.f w = 2)
    (h0 : s.f 0 = 5) (h1 : s.f 1 = 5) (h2 : s.f 2 = 5) (h3 : s.f 3 = 5) (h4 : s.f 4 = 5)
    (h5 : s.f 5 = 5) (h6 : s.f 6 = 5) (h7 : s.f 7 = 5) (h8 : s.f 8 = 5) (h9 : s.f 9 = 5) :
    ∃ w, s.f w = 7 := by
  formal_witness
"
        ),
        None,
    );
    assert!(
        result.output.contains("too many cases"),
        "{}",
        result.output
    );
}

#[test]
fn a_race_of_branches_ends_whichever_of_them_close_the_goal() {
    let Some(runner) = runner() else {
        return;
    };
    let many = (0..100)
        .map(|n| {
            format!(
                "theorem many{n} (a b : Nat) (h : a < b) : a + {n} < b + {n} := by\n  \
                 formal_first [fail | formal_first [fail | (wait 1; omega) | grind] | (wait 1; omega)]\n"
            )
        })
        .collect::<Vec<String>>()
        .concat();
    let prelude = "import FormalGround\n\n\
                   open Lean Elab Tactic in\n\
                   elab \"wait\" n:num : tactic => do\n  \
                   for _ in [0:n.getNat] do\n    \
                   Core.checkInterrupted\n    \
                   IO.sleep 10\n\
                   open Lean Elab Tactic in\n\
                   elab \"deep\" : tactic => throwMaxRecDepthAt .missing\n\n";
    let closed = runner.verify(
        &format!(
            "{prelude}\
             theorem quick : 1 = 1 := by formal_first [fail | wait 100000 | deep | rfl]\n\
             theorem split : 1 = 1 ∧ 2 = 2 := by\n  \
             formal_first [fail | (wait 100000; constructor) | exact ⟨rfl, rfl⟩]\n{many}"
        ),
        None,
    );
    assert!(closed.success, "{}", closed.output);
    let open = runner.verify(
        &format!("{prelude}theorem wrong : 1 = 2 := by formal_first [fail | deep | fail | rfl]\n"),
        None,
    );
    assert!(!open.success);
    assert!(
        open.output.contains("no branch closed the goal"),
        "{}",
        open.output
    );
}

#[test]
fn the_full_export_is_the_one_lean_s_exporter_writes() {
    let Some(runner) = runner() else {
        return;
    };
    let compared = runner.verify(
        "import FormalCheck\n\n\
         theorem Small.two : 2 + 2 = 4 := rfl\n\
         theorem Small.quot : Nonempty (Quot (fun (_ _ : Nat) => True)) := ⟨Quot.mk _ 3⟩\n\
         theorem Small.text : \"ab\".length = 2 := by decide\n\
         open Lean Elab Command in\n\
         #eval show CommandElabM Unit from do\n  \
           let env ← getEnv\n  \
           for root in [`Small.two, `Small.quot, `Small.text] do\n    \
             let ours ← FormalCheck.fullExport env.toKernelEnv [root]\n    \
             let buffer ← IO.mkRef {}\n    \
             IO.withStdout (IO.FS.Stream.ofBuffer buffer) (LeanExport.dumpEnv env (some [root]))\n    \
             unless ours == String.fromUTF8! (← buffer.get).data do\n      \
               throwError s!\"{root} differs\"\n",
        None,
    );
    assert!(compared.success, "{:?}", compared.errors);
}

#[test]
fn con_ron_accepts_a_true_export_and_refuses_a_changed_one() {
    let Some(runner) = runner() else {
        return;
    };
    let replay = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/replay");
    let read = |name: &str| fs::read_to_string(replay.join(name)).expect("the fixture is readable");
    let timeout = Duration::from_secs(30);
    for (true_export, changed, at) in [
        ("two.ndjson", "five.ndjson", "Small.two"),
        ("projection.ndjson", "other.ndjson", "Other.n"),
    ] {
        assert_eq!(runner.independent(&read(true_export), timeout), None);
        let refused = runner
            .independent(&read(changed), timeout)
            .expect("con-ron refuses the changed export");
        assert!(
            refused.starts_with("con-ron, a kernel written apart from Lean's, refuses it: ")
                && refused.contains(at),
            "{refused}"
        );
    }
}

#[test]
fn con_ron_replays_a_proof_about_each_built_in_operation_on_nat() {
    let Some(runner) = runner() else {
        return;
    };
    for operation in [
        "add",
        "sub",
        "mul",
        "pow",
        "gcd",
        "div",
        "mod",
        "beq",
        "ble",
        "land",
        "lor",
        "xor",
        "shiftLeft",
        "shiftRight",
        "log2",
    ] {
        let passed = runner.check(
            &format!("theorem t : Nat.{operation} = Nat.{operation} := rfl\n"),
            None,
        );
        assert!(passed.success, "{operation}: {passed:?}");
        let rechecked = runner.recheck(passed, None, None);
        assert!(rechecked.success, "{operation}: {:?}", rechecked.errors);
    }
}

#[test]
fn the_lean_version_is_the_one_the_project_pins() {
    let Some(runner) = runner() else {
        return;
    };
    let pinned = runner
        .paths()
        .pinned_lean()
        .expect("the project pins a Lean");
    let release = pinned
        .trim()
        .rsplit(":v")
        .next()
        .expect("the pin names a release");
    let version = runner.lean_version().unwrap_or_default();
    assert!(
        version.starts_with(&format!("Lean (version {release}")),
        "{version}"
    );
}

#[test]
fn lean_accepts_a_true_theorem_and_rejects_a_false_one() {
    let Some(runner) = runner() else {
        return;
    };

    let accepted = runner.verify("import Mathlib\n\ntheorem t : True := trivial\n", None);
    assert!(accepted.success, "{}", accepted.output);
    assert!(accepted.errors.is_empty(), "{:?}", accepted.errors);

    let rejected = runner.verify(
        "import Mathlib\n\ntheorem t : (1 : Nat) = 2 := by rfl\n",
        None,
    );
    assert!(!rejected.success);
    let first = rejected.first_error().expect("Lean said what was wrong");
    assert_ne!(first.data, "");
    assert_eq!(first.position().0, Some(3), "{first:?}");
}

#[test]
fn a_proof_with_a_hole_in_it_does_not_pass() {
    let Some(runner) = runner() else {
        return;
    };
    let result = runner.verify(
        "import Mathlib\n\ntheorem t : (1 : Nat) = 1 := by sorry\n",
        None,
    );
    assert!(!result.success, "{}", result.output);
    assert!(
        result
            .errors
            .iter()
            .any(|error| error.data.contains("sorry")),
        "{:?}",
        result.errors
    );
}

#[test]
fn a_batch_attributes_each_failure_to_the_proof_that_caused_it() {
    let Some(runner) = runner() else {
        return;
    };
    let mut entries = vec![
        BatchEntry::new("good", "import Mathlib\n\ntheorem good : True := trivial\n"),
        BatchEntry::new(
            "bad",
            "import Mathlib\n\ntheorem bad : (1 : Nat) = 2 := by rfl\n",
        ),
    ];
    let results = runner
        .verify_batch(&mut entries, None)
        .expect("the batch ran");
    let verdicts: Vec<(String, bool)> = results
        .iter()
        .map(|(key, result)| (key.clone(), result.success))
        .collect();
    assert_eq!(
        verdicts,
        [("good".to_string(), true), ("bad".to_string(), false)]
    );

    let failed = &results[1].1;
    let line = failed.first_error().expect("a diagnostic").position().0;
    assert_eq!(
        line,
        Some(3),
        "the position points into the submitted proof, not the batch"
    );
}

#[test]
fn a_run_that_will_not_finish_is_killed_rather_than_waited_on() {
    let Some(runner) = runner() else {
        return;
    };
    let result = runner.verify(
        "import Mathlib\n\ntheorem t : True := by\n  sleep 60000\n  trivial\n",
        Some(Duration::from_secs(2)),
    );
    assert!(!result.success);
    assert!(
        result.output.contains("timed out after 2s"),
        "{}",
        result.output
    );
    assert_eq!(
        result.first_error().map(|e| e.data.as_str()),
        Some("timeout")
    );
}

fn copy(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("writable");
    for entry in fs::read_dir(from).expect("readable") {
        let entry = entry.expect("an entry");
        let target = to.join(entry.file_name());
        if entry.path().is_dir() {
            copy(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).expect("writable");
        }
    }
}

#[test]
fn a_project_without_mathlib_checks_core_lean_and_searches() {
    let Some(full) = runner() else {
        return;
    };
    let home = tempfile::tempdir().expect("a temporary directory");
    let here = std::env::vars().filter(|(key, _)| key != "LEAN_PROJECT_DIR");
    let moved = ("FORMAL_HOME".to_string(), home.path().display().to_string());
    let bare = Runner::resolve(&Env::from_pairs(here.chain([moved])));
    let project = &bare.paths().lean_project_dir;
    copy(
        &full.paths().package_lib("plausible"),
        &bare.paths().package_lib("plausible"),
    );
    fs::copy(
        full.paths().lean_project_dir.join("lean-toolchain"),
        project.join("lean-toolchain"),
    )
    .expect("writable");

    let accepted = bare.verify("theorem t (a b : Nat) : a + b = b + a := by omega\n", None);
    assert!(accepted.success, "{}", accepted.output);

    let refuted = bare.verify(
        "import Plausible\n\nexample (n : Nat) : n < 5 := by plausible\n",
        None,
    );
    assert!(
        refuted.output.contains("Found a counter-example"),
        "{}",
        refuted.output
    );

    let missing = bare.verify("import Mathlib\n\ntheorem t : True := trivial\n", None);
    assert!(!missing.success);
    let hint = missing.hint_for_error(Table::shipped().expect("the table parses"));
    assert!(hint.contains("formal setup --mathlib"), "{hint}");
}

#[test]
fn a_native_program_runs_where_lean_runs_unconfined() {
    let Some(confined) = runner() else {
        return;
    };
    let without = |mode| {
        let paths = confined.paths().clone();
        let toolchain = Toolchain::resolve(&Env::process());
        let sandbox = Sandbox::new(mode, None, &paths, &toolchain);
        Runner::new(paths, toolchain, sandbox, Duration::from_mins(1))
    };
    let program = "def main : IO Unit := do\n  \
                   let some path ← IO.getEnv \"FORMAL_INPUT\" | return\n  \
                   IO.print (← IO.FS.readFile path)\n";
    let run = |mode| {
        let printed = without(mode).compute(program, "told", Duration::from_mins(1), &|| false);
        printed.map(|ran| ran.stdout)
    };
    assert_eq!(run(Mode::Auto).as_deref(), Some("told"));
    assert_eq!(run(Mode::Required), None);
}

const THRESHOLD: &str = "namespace Threshold\n\n/-- code: small.py small -/\ndef small (n : Nat) : Bool := n < 60\n\ndef small.inputs : List Nat := [3]\n\ndef small_below : Prop := ∀ n, small n = true → n < 60\n\nend Threshold\n";

#[test]
fn an_input_that_tells_a_change_apart_joins_the_drawn_ones() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Threshold.lean");
    fs::write(&path, THRESHOLD).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let result = runner.verify(
        &spec.separation(&["Threshold.small"]),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let separated = read_separation("Threshold.small", &printed).expect("Lean printed the search");
    let added: Vec<&serde_json::Value> = separated.added.iter().map(|(input, _)| input).collect();
    assert!(added.contains(&&serde_json::json!(60)), "{added:?}");
    assert!(separated.same.is_empty(), "{:?}", separated.same);
}

#[test]
fn a_constant_of_the_code_and_its_neighbours_join_the_drawn_inputs() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    fs::write(
        dir.path().join("small.py"),
        "def small(n):\n    return n < 60\n",
    )
    .expect("written");
    let path = dir.path().join("Threshold.lean");
    fs::write(&path, THRESHOLD).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let result = runner.verify(
        &spec.evaluation(&["Threshold.small"]),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let compared: Vec<_> = spec.compared.iter().collect();
    let evaluated = read_evaluation(&compared, &printed).expect("Lean printed the answers");
    for near in [59, 60, 61] {
        assert!(
            evaluated[0].inputs.contains(&serde_json::json!(near)),
            "{near}"
        );
    }
}

const OTHER: &str = "namespace Other\n\n/-- code: small.py small -/\ndef small (n : Nat) : Bool := BODY\n\ndef small.inputs : List Nat := [3]\n\ndef small_true : Prop := small 0 = true\n\nend Other\n";

fn two_models(dir: &std::path::Path, body: &str) -> (LeanSpec, formal_core::lean_spec::Second) {
    pair_of_models(dir, THRESHOLD, body)
}

fn pair_of_models(
    dir: &std::path::Path,
    first: &str,
    body: &str,
) -> (LeanSpec, formal_core::lean_spec::Second) {
    fs::write(dir.join("small.py"), "def small(n):\n    return n < 60\n").expect("written");
    fs::write(dir.join("Threshold.lean"), first).expect("written");
    fs::write(dir.join("Other.lean"), OTHER.replace("BODY", body)).expect("written");
    let load = |name: &str| {
        LeanSpec::load(dir.join(name).to_str().expect("the path is text")).expect("the spec loads")
    };
    let first = load("Threshold.lean");
    let second = first.second(&load("Other.lean")).expect("the models pair");
    (first, second)
}

#[test]
fn two_models_that_answer_apart_print_the_inputs_where_they_do() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let (first, second) = two_models(dir.path(), "n ≤ 60");
    let joint = runner.verify(&second.spec.source, Some(Duration::from_mins(2)));
    assert!(joint.success, "{:?}", joint.errors);
    let result = runner.verify(
        &first.apart(&second, &second.pairs.iter().collect::<Vec<_>>()),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let apart = read_apart("Threshold.small", &printed).expect("Lean printed the search");
    assert_eq!(
        apart.apart,
        [(
            serde_json::json!(60),
            serde_json::json!(false),
            serde_json::json!(true)
        )]
    );
}

#[test]
fn two_models_that_agree_print_no_input_and_how_many_they_tried() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let (first, second) = two_models(dir.path(), "!(60 ≤ n)");
    let result = runner.verify(
        &first.apart(&second, &second.pairs.iter().collect::<Vec<_>>()),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let apart = read_apart("Threshold.small", &printed).expect("Lean printed the search");
    assert_eq!(apart.apart, []);
    let evaluation = runner.verify(
        &first.evaluation(&["Threshold.small"]),
        Some(Duration::from_mins(2)),
    );
    let printed = evaluation.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let compared: Vec<_> = first.compared.iter().collect();
    let drawn = read_evaluation(&compared, &printed).expect("Lean printed the answers")[0]
        .inputs
        .len();
    assert!(apart.tried as usize > drawn, "{} {drawn}", apart.tried);
}

const EVERY: &str = "import Formal.Temporal\n\nnamespace Every\n\nabbrev State := Fin 3\n\ninductive Action where\n  | inc\n\ndef init : State := ⟨0, by decide⟩\n\ndef step (s : State) : Action → State\n  | .inc => if h : s.val + 1 < 3 then ⟨s.val + 1, h⟩ else s\n\ndef small (s : State) : Prop := s.val < 3\n\ndef top : Prop := Temporal.reachable init step (fun s => s.val = 2)\n\ndef comes : Prop :=\n  Temporal.eventually init step (Temporal.fair Action.inc) (fun s => s.val = 2)\n\ndef settles : Prop := Temporal.stable (fun _ => True) step (fun s => s.val = 2)\n\nend Every\n";

#[test]
fn a_native_walk_answers_every_kind_of_property() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Every.lean");
    fs::write(&path, EVERY).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let mut ids = spec.explorable();
    ids.extend(spec.stepped());
    let ids: Vec<&str> = ids.iter().map(String::as_str).collect();
    assert_eq!(
        ids,
        [
            "Every.small.always",
            "Every.comes",
            "Every.top",
            "Every.settles",
            "Every.step"
        ]
    );
    let program = spec.exploration_program(&ids).expect("a program");
    let ran = runner
        .compute(&program.lean_code, "", Duration::from_mins(2), &|| false)
        .expect("the program builds");
    assert_eq!(ran.code, Some(0), "{}", ran.stderr);
    let records: Vec<&str> = ran.stdout.split('\u{1e}').collect();
    let read = read_exploration(&program, &records);
    let answered: Vec<&str> = read.iter().map(|(id, _)| id.as_str()).collect();
    assert_eq!(answered, ids, "{}", ran.stdout);
    let progress: Vec<&str> = ran.stderr.lines().rev().collect();
    let last = read_exploration(&program, &progress);
    assert_eq!(last, read[..1], "{}", ran.stderr);
}

const COVER: &str = r"namespace Cover

structure State where
  last : Nat
  low : Int
  place : Nat

inductive Action where
  | grow
  | sink
  | move

def init : State := ⟨1, 0, 1⟩

def step (s : State) : Action → State
  | .grow => if s.last < 6 then { s with last := s.last + 1 } else s
  | .sink => if s.low > -3 then { s with low := s.low - 1 } else s
  | .move => { s with place := (s.place + 1) % 5 }

def covered (s : State) : Prop := ∃ l, 1 ≤ l ∧ l ≤ s.last ∧ l = s.place

def above (s : State) : Prop := ∀ i : Int, s.low ≤ i → i < 0 → i ≠ -3

def ordered (s : State) : Prop := ∃ l, l ≤ s.last ∧ ∀ j, l ≤ j → j < s.last → j < 6

def depth : Nat := 20

end Cover
";

#[test]
fn a_walk_decides_an_invariant_over_a_range() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Cover.lean");
    fs::write(&path, COVER).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let ids = spec.explorable();
    let ids: Vec<&str> = ids.iter().map(String::as_str).collect();
    let program = spec.exploration_program(&ids).expect("a program");
    let ran = runner
        .compute(&program.lean_code, "", Duration::from_mins(2), &|| false)
        .expect("the program builds");
    assert_eq!(ran.code, Some(0), "{}", ran.stderr);
    let records: Vec<&str> = ran.stdout.split('\u{1e}').collect();
    let read = read_exploration(&program, &records);
    let [(_, covered), (_, above), (_, ordered)] = read.as_slice() else {
        panic!("three answers: {}", ran.stdout);
    };
    assert_eq!(
        *covered,
        Explored::Falsified("[Cover.Action.move]".to_string())
    );
    assert_eq!(
        *above,
        Explored::Falsified(
            "[Cover.Action.sink, Cover.Action.sink, Cover.Action.sink]".to_string()
        )
    );
    assert!(
        matches!(ordered, Explored::Bounded { states: 120, .. }),
        "{ordered:?}"
    );
}

const DEEP: &str = "namespace Deep\n\nstructure State where\n  count : Nat\n\ninductive Action where\n  | inc\n  | stay\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨s.count + 1⟩\n  | .stay => s\n\ndef below_forty (s : State) : Prop := s.count < 40\n\ndef below_a_million (s : State) : Prop := s.count < 1000000\n\nend Deep\n";

#[test]
fn a_native_walk_runs_past_its_depth_and_finds_a_bug_there_without_loops() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Deep.lean");
    fs::write(&path, DEEP).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let ids = spec.explorable();
    let ids: Vec<&str> = ids.iter().map(String::as_str).collect();
    assert_eq!(
        ids,
        ["Deep.below_forty.always", "Deep.below_a_million.always"]
    );
    let program = spec.exploration_program(&ids).expect("a program");
    let ran = runner
        .compute(&program.lean_code, "", Duration::from_mins(2), &|| false)
        .expect("the program builds");
    assert_eq!(ran.code, Some(0), "{}", ran.stderr);
    let records: Vec<&str> = ran.stdout.split('\u{1e}').collect();
    let read = read_exploration(&program, &records);
    let [(_, broken), (_, held)] = read.as_slice() else {
        panic!("two answers: {}", ran.stdout);
    };
    let Explored::Falsified(trace) = broken else {
        panic!("a trace: {broken:?}");
    };
    let actions: Vec<&str> = trace
        .trim_matches(['[', ']'])
        .split(',')
        .map(str::trim)
        .collect();
    assert_eq!(actions, ["Deep.Action.inc"; 40], "{trace}");
    assert_eq!(
        *held,
        Explored::Bounded {
            depth: 10,
            states: 11,
            runs: 1000,
            steps: 1000
        }
    );

    let deeper = DEEP.replace("end Deep", "def depth : Nat := 200\n\nend Deep");
    fs::write(&path, deeper).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let program = spec
        .exploration_program(&["Deep.below_a_million.always"])
        .expect("a program");
    let ran = runner
        .compute(&program.lean_code, "", Duration::from_mins(2), &|| false)
        .expect("the program builds");
    let records: Vec<&str> = ran.stdout.split('\u{1e}').collect();
    assert_eq!(
        read_exploration(&program, &records),
        [(
            "Deep.below_a_million.always".to_string(),
            Explored::Bounded {
                depth: 200,
                states: 201,
                runs: 50,
                steps: 20000
            }
        )],
        "{}",
        ran.stderr
    );
}

const MERGED: &str = "namespace Merged\n\nstructure State where\n  x : Nat\n  y : Nat\n  deriving BEq, Hashable, DecidableEq, Repr\n\ninstance : BEq State := ⟨fun a b => a.x == b.x⟩\n\ninstance : Hashable State := ⟨fun s => hash s.x⟩\n\ninductive Action where\n  | incX\n  | incY\n\ndef init : State := ⟨0, 0⟩\n\ndef step (s : State) : Action → State\n  | .incX => { s with x := s.x + 1 }\n  | .incY => { s with y := s.y + 1 }\n\ndef small (s : State) : Prop := s.y < 3\n\nend Merged\n";

#[test]
fn a_random_run_goes_on_from_the_state_its_trace_reaches() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Merged.lean");
    fs::write(&path, MERGED).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let program = spec
        .exploration_program(&["Merged.small.always"])
        .expect("a program");
    let ran = runner
        .compute(&program.lean_code, "", Duration::from_mins(2), &|| false)
        .expect("the program builds");
    assert_eq!(ran.code, Some(0), "{}", ran.stderr);
    let records: Vec<&str> = ran.stdout.split('\u{1e}').collect();
    let read = read_exploration(&program, &records);
    let [(_, explored)] = read.as_slice() else {
        panic!("one answer: {}", ran.stdout);
    };
    assert!(
        matches!(explored, Explored::Bounded { runs, .. } if *runs > 0),
        "{explored:?}"
    );
}

const COUNTER: &str = "namespace Counter\n\nstructure State where\n  count : Nat\n  name : List Char\n\ninductive Action where\n  | inc\n  | add (n : Nat)\n  | rename (s : List Char)\n\ndef init : State := ⟨0, []⟩\n\ndef step (s : State) : Action → State\n  | .inc => { s with count := s.count + 1 }\n  | .add n => { s with count := s.count + n }\n  | .rename t => { s with name := t }\n\ndef small (s : State) : Prop := s.count < 100\n\nend Counter\n";

fn recorded(actions: &str, states: &str) -> Recorded {
    let parse = |text: &str| -> Vec<serde_json::Value> {
        serde_json::from_str(text).expect("the trace is JSON")
    };
    let actions = parse(actions);
    let states = parse(states);
    Recorded::new(
        actions
            .iter()
            .map(|action| Some(action).filter(|action| **action != HIDDEN))
            .zip(states.iter().map(|state| state.get(0))),
    )
}

const HIDDEN: &str = "?";

const NODES: &str = "namespace Nodes\n\nstructure Clock where\n  hand : Fin 3 → Nat\n  ticks : Nat\n\nstructure State where\n  term : Nat → Nat\n  voted : Nat → Nat → Bool\n  leader : Option Nat\n  clock : Clock\n\ninductive Action where\n  | bump (n : Nat)\n  | vote (n m : Nat)\n  | tick (i : Fin 3)\n\ndef init : State := ⟨fun _ => 0, fun _ _ => false, none, ⟨fun _ => 0, 0⟩⟩\n\ndef step (s : State) : Action → State\n  | .bump n => { s with term := fun m => if m = n then s.term m + 1 else s.term m, leader := some n }\n  | .vote n m => { s with voted := fun a b => (a == n && b == m) || s.voted a b }\n  | .tick i => { s with clock := ⟨fun j => if j = i then 1 else s.clock.hand j, s.clock.ticks + 1⟩ }\n\ndef fine (s : State) : Prop := s.clock.ticks < 100\n\nend Nodes\n";

fn traced(name: &str, text: &str, traces: &[(&str, &str)]) -> Option<Vec<Traced>> {
    let runner = runner()?;
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join(format!("{name}.lean"));
    fs::write(&path, text).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let recorded: Vec<Recorded> = traces
        .iter()
        .map(|(actions, states)| recorded(actions, states))
        .collect();
    let file = spec.trace_check(&recorded.iter().collect::<Vec<_>>());
    let result = runner.verify(&file, Some(Duration::from_mins(1)));
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    Some(read_traces(traces.len(), &printed).unwrap_or_else(|e| panic!("{e}: {}", result.output)))
}

fn last_state(traced: &Traced) -> &serde_json::Value {
    let Traced::States { states, .. } = traced else {
        panic!("states, got {traced:?}");
    };
    states.last().expect("a state")
}

fn states_of(traced: &Traced) -> Vec<serde_json::Value> {
    let Traced::States { states, .. } = traced else {
        panic!("states, got {traced:?}");
    };
    states.iter().map(unmarked).collect()
}

fn holds_to(spec: &serde_json::Value, recorded: &str) -> (bool, String) {
    let coverage = cover(
        spec,
        &serde_json::from_str(recorded).expect("the recorded state is JSON"),
    );
    let left_out: Vec<String> = coverage.left_out.into_iter().collect();
    (coverage.same, left_out.join(" "))
}

#[test]
fn a_trace_of_a_state_with_functions_prints_them_at_the_recorded_arguments() {
    let Some(read) = traced(
        "Nodes",
        NODES,
        &[
            (
                r#"[{"bump":{"n":2}},{"vote":{"n":1,"m":2}},{"tick":{"i":1}}]"#,
                r#"[[],[],[{"term":[[2,1],[0,0]],"voted":[[1,[[2,true],[1,false]]]],"clock":{"hand":[[1,1]],"ticks":1}}]]"#,
            ),
            (r#"[{"tick":{"i":1}}]"#, r#"[[{"clock":{"hand":[[3,1]]}}]]"#),
            (r#"[{"bump":{"n":2}}]"#, r#"[[{"term":{"2":1}}]]"#),
        ],
    ) else {
        return;
    };
    assert_eq!(
        unmarked(last_state(&read[0])),
        serde_json::json!({
            "term": [[2, 1], [0, 0]],
            "voted": [[1, [[2, true], [1, false]]]],
            "leader": 2,
            "clock": { "hand": [[1, 1]], "ticks": 1 },
        })
    );
    assert_eq!(
        read[1],
        Traced::Misread("clock.hand: expected a number below 3, got 3".to_string())
    );
    assert_eq!(
        read[2],
        Traced::Misread(
            "term: expected a list of [argument, value] pairs, got {\"2\":1}".to_string()
        )
    );
}

const SHAPES: &str = "import Std.Data.TreeMap\n\nabbrev Expr := Nat\n\nnamespace Shapes\n\nabbrev Name := Nat\nabbrev Json := Nat\n\ninductive Mode where\n  | idle\n  | busy (id : Nat) (since : Nat)\n\nstructure Inner where\n  a : Nat\n  b : Nat\n\nstructure State where\n  locks : List (Name × Nat)\n  leader? : Option Expr\n  mode : Mode\n  inner : Inner\n  count : Json\n\ninductive Action where\n  | go (n : Nat)\n\ndef init : State := ⟨[], none, .idle, ⟨0, 0⟩, 0⟩\n\ndef step (s : State) : Action → State\n  | .go n => ⟨[(n, 1)], if n = 0 then none else some n, .busy n 3, ⟨n, n⟩, s.count + 1⟩\n\ndef fine (s : State) : Prop := s.count < 100\n";

#[test]
fn only_a_field_of_a_structure_can_be_left_out() {
    let Some(read) = traced(
        "Shapes",
        SHAPES,
        &[
            (r#"[{"go":{"n":1}}]"#, "[[]]"),
            (r#"[{"go":{"n":0}}]"#, "[[]]"),
        ],
    ) else {
        return;
    };
    let (one, zero) = (last_state(&read[0]), last_state(&read[1]));
    for (state, recorded, want) in [
        (
            one,
            r#"{"leader":1,"inner":{"a":1}}"#,
            (true, "count inner.b locks mode"),
        ),
        (
            one,
            r#"{"leader":1,"mode":{"busy":{"id":1}}}"#,
            (false, "count inner locks"),
        ),
        (one, r#"{"count":1}"#, (false, "inner locks mode")),
        (zero, r#"{"count":1}"#, (true, "inner locks mode")),
        (
            one,
            r#"{"leader":1,"inner":{"a":2}}"#,
            (false, "count inner.b locks mode"),
        ),
        (
            one,
            r#"{"locks":[[1,1]],"leader":1,"mode":{"busy":{"id":1,"since":3}},"inner":{"a":1,"b":1},"count":1}"#,
            (true, ""),
        ),
    ] {
        assert_eq!(
            holds_to(state, recorded),
            (want.0, want.1.to_string()),
            "{recorded}"
        );
    }
}

const KEYED: &str = "namespace Keyed\n\nstructure Key where\n  id : Nat\n  tag : Option Nat\nderiving DecidableEq\n\nstructure State where\n  val : Key → Nat\n  pair : Nat × (Nat → Nat)\n  leader? : Option Nat\n\ninductive Action where\n  | put (k : Key) (n : Nat)\n\ndef init : State := ⟨fun _ => 0, (0, id), none⟩\n\ndef step (s : State) : Action → State\n  | .put k n => ⟨fun j => if j = k then n else s.val j, (n, s.pair.2), some n⟩\n\ndef fine (s : State) : Prop := s.pair.1 < 100\n\nend Keyed\n";

#[test]
fn a_function_is_read_at_exactly_the_recorded_argument() {
    let put = r#"[{"put":{"k":{"id":1,"tag":5},"n":7}}]"#;
    let Some(read) = traced(
        "Keyed",
        KEYED,
        &[
            (
                put,
                r#"[[{"val":[[{"id":1,"tag":5},7]],"pair":[7,[[3,3]]],"leader":7}]]"#,
            ),
            (put, r#"[[{"val":[[{"id":1},0]]}]]"#),
            (put, r#"[[{"val":[[{"id":1,"tga":5},0]]}]]"#),
        ],
    ) else {
        return;
    };
    let state = last_state(&read[0]);
    assert_eq!(
        unmarked(state),
        serde_json::json!({ "val": [[{ "id": 1, "tag": 5 }, 7]], "pair": [7, [[3, 3]]], "leader": 7 })
    );
    assert_eq!(
        holds_to(
            state,
            r#"{"val":[[{"id":1,"tag":5},7]],"pair":[7,[[3,3]]],"leader":7}"#
        ),
        (true, String::new())
    );
    for misread in &read[1..] {
        assert!(
            matches!(misread, Traced::Misread(reason) if reason.starts_with("val: the argument")),
            "{misread:?}"
        );
    }
}

const DOORS: &str = "namespace Doors\n\nstructure State where\n  count : Nat\n  heat : Float\n  open_ : Nat → Bool\n\ninductive Action where\n  | add (n : Nat)\n  | toggle (n : Nat)\n\ndef Action.samples : List Action := [.add 1, .add 5, .toggle 0, .toggle 1]\n\ndef init : State := ⟨0, 0.1, fun _ => false⟩\n\ndef step (s : State) : Action → State\n  | .add n => { s with count := s.count + n, heat := s.heat + 0.1 }\n  | .toggle n => { s with open_ := fun m => if m = n then !s.open_ m else s.open_ m }\n\ndef fine (s : State) : Prop := s.count < 1000\n\nend Doors\n";

#[test]
fn a_step_without_an_action_gets_one_that_explains_the_log() {
    let hidden = vec![HIDDEN; 30];
    let blind = vec![serde_json::json!([]); 30];
    let (hidden, blind) = (
        serde_json::json!(hidden).to_string(),
        serde_json::json!(blind).to_string(),
    );
    let Some(read) = traced(
        "Doors",
        DOORS,
        &[
            (
                r#"["?","?"]"#,
                r#"[[],[{"count":5,"heat":0.2,"open_":[[1,true]]}]]"#,
            ),
            (r#"["?",{"add":{"n":1}},"?"]"#, r#"[[],[{"count":3}],[]]"#),
            (&hidden, &blind),
        ],
    ) else {
        return;
    };
    let Traced::States { states, taken } = &read[0] else {
        panic!("states, got {:?}", read[0]);
    };
    assert_eq!(states.len(), 2);
    assert!(
        taken.contains(&serde_json::json!({ "add": { "n": 5 } })),
        "{taken:?}"
    );
    assert!(
        taken.contains(&serde_json::json!({ "toggle": { "n": 1 } })),
        "{taken:?}"
    );
    let Traced::States { states, .. } = &read[1] else {
        panic!("states, got {:?}", read[1]);
    };
    assert_eq!(
        states.len(),
        2,
        "the states end where no action explains the log"
    );
    assert!(matches!(read[2], Traced::TooMany(_)), "{:?}", read[2]);
}

#[test]
fn a_search_decides_a_split_of_a_list_and_a_list_that_does_not_start_with_a_value() {
    let Some(runner) = runner() else {
        return;
    };
    let text = "namespace Cut\n\ndef all (l : List Nat) : Prop := ∀ x ∈ l, x < 1000000\n\ndef suffix : Prop := ∀ s : List Nat, ∃ z, s = s.take 1 ++ z ∧ all z\n\ndef suffix_wrong : Prop := ∀ s : List Nat, ∃ z, s = s.take 1 ++ z ∧ z = []\n\ndef around : Prop := ∀ s : List Nat, ∃ x z, s = x ++ (s.drop 1).take 1 ++ z ∧ x.length ≤ 1 ∧ all z\n\ndef around_wrong : Prop := ∀ s : List Nat, ∃ x z, s = x ++ s.take 1 ++ z ∧ z = []\n\ndef start : Prop := ∀ b : List Nat, (∀ t, b ≠ 0 :: t) → b.head? ≠ some 0\n\ndef start_wrong : Prop := ∀ b : List Nat, (∀ t, b ≠ 0 :: t) → b = []\n\nend Cut\n";
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Cut.lean");
    fs::write(&path, text).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let ids: Vec<&str> = spec.properties.iter().map(String::as_str).collect();
    let search = spec.search(&ids);
    let result = runner.verify(&search.lean_code, None);
    for (id, answer) in ids.iter().zip(read_search(&search, &result.said())) {
        let refuted = matches!(answer, Answer::Refuted(_));
        assert!(
            refuted == id.ends_with("_wrong") && (refuted || answer == Answer::Unrefuted),
            "{id}: {answer:?}"
        );
    }
}

fn refuted_by_the_search(runner: &Runner, text: &str) -> Vec<String> {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Spec.lean");
    fs::write(&path, text).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let ids: Vec<&str> = spec.properties.iter().map(String::as_str).collect();
    let search = spec.search(&ids);
    let result = runner.verify(&search.lean_code, None);
    ids.iter()
        .zip(read_search(&search, &result.said()))
        .filter(|(_, answer)| matches!(answer, Answer::Refuted(_)))
        .map(|(id, _)| (*id).to_string())
        .collect()
}

#[test]
fn a_recursive_type_costs_no_other_property_its_counterexample() {
    let Some(runner) = runner() else {
        return;
    };
    let nested = "namespace NestTrue\n\ninductive Value where\n  | num (n : Nat)\n  | arr (l : List Value)\n\ndef Value.flag : Value → Bool\n  | .num _ => true\n  | .arr _ => true\n\ndef small : Prop := ∀ n : Nat, n < 2\n\ndef flagged : Prop := ∀ v w : Value, v.flag = w.flag\n\nend NestTrue\n";
    assert_eq!(refuted_by_the_search(&runner, nested), ["NestTrue.small"]);
    let tree = "namespace Tree\n\ninductive Tree where\n  | leaf (n : Nat)\n  | node (l r : Tree)\n\ndef Tree.size : Tree → Nat\n  | .leaf _ => 1\n  | .node l r => l.size + r.size\n\ndef sized : Prop := ∀ t : Tree, 0 < t.size\n\ndef small : Prop := ∀ n : Nat, n < 5\n\nend Tree\n";
    assert_eq!(refuted_by_the_search(&runner, tree), ["Tree.small"]);
}

#[test]
fn a_search_keeps_the_generators_of_the_spec_and_ends_on_each_recursion() {
    let Some(runner) = runner() else {
        return;
    };
    for (text, wrong) in [
        (
            "namespace Plain\n\nstructure Req where\n  path : Nat\n  body : Nat\n\ndef Req.samples : List Req := [⟨7, 9⟩, ⟨1, 2⟩]\n\ndef wrong : Prop := ∀ r : Req, r.path = 7 → r.body < 9\n\nstructure Other where\n  path : Nat\n\ndef other_wrong : Prop := ∀ r : Other, r.path < 5\n\nend Plain\n",
            "Plain.wrong",
        ),
        (
            "namespace Mach\n\nstructure State where\n  held : Nat → Bool\n  count : Nat\n\ninductive Action where\n  | take (n : Nat)\n  | drop\n\ndef init : State := ⟨fun _ => false, 0⟩\n\ndef step (s : State) : Action → State\n  | .take n => { s with held := fun m => if m = n then true else s.held m, count := s.count + 1 }\n  | .drop => init\n\ndef pos (s : State) : Prop := 0 ≤ s.count\n\ndef grows : Prop := ∀ (s : State) (n : Nat), (step s (.take n)).count < 3\n\nend Mach\n",
            "Mach.grows",
        ),
        (
            "namespace Mfn\n\nstructure State where\n  held : Nat → Bool\n\n\ndef quiet : Prop := ∀ s : State, s.held (15 + 15) = true → s.held 0 = true\n\ninductive Action where\n  | set (f : Nat → Bool)\n\n\ndef init : State := ⟨fun _ => false⟩\n\ndef step (_ : State) : Action → State\n  | .set f => ⟨f⟩\n\ndef low (s : State) : Prop := s.held 1 = s.held 0\n\nend Mfn\n",
            "Mfn.quiet",
        ),
        (
            "namespace Crowd3\n\nstructure State where\n  n : Nat\n  bb : Nat\n  ccc : Nat\n  dddd : Nat\n  eeeee : Nat\n  ffffff : Nat\n  ggggggg : Nat\n  hhhhhhhh : Nat\n  iiiiiiiii : Nat\n\ninductive Action where\n  | tick\n  | add (n : Nat)\n\ndef init : State := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩\n\ndef step (s : State) : Action → State\n  | .tick => { s with n := s.n + 1 }\n  | .add k => { s with bb := k }\n\ndef pos (s : State) : Prop := 0 ≤ s.n\n\nstructure Store where\n  held : Nat → Bool\n\ndef Store.owner (s : Store) : Bool := s.held 77\n\ndef Store.other (s : Store) : Bool := s.held 78\n\ndef wrong : Prop := ∀ s : Store, s.owner = s.other\n\nend Crowd3\n",
            "Crowd3.wrong",
        ),
        (
            "import Plausible\n\nnamespace Mut2\n\nmutual\ninductive Even where\n  | zero\n  | succ (n : Nat) (o : Odd)\ninductive Odd where\n  | succ (n : Nat) (e : Even)\nend\n\nderiving instance Repr for Even, Odd\n\ninstance : Plausible.Shrinkable Even := ⟨fun _ => []⟩\n\ndef Even.tag : Even → Nat\n  | .zero => 0\n  | .succ n _ => n\n\ninstance : Plausible.Arbitrary Even := ⟨pure (.succ 5000 (.succ 1 .zero))⟩\n\ndef odd_true : Prop := ∀ o : Odd, o = o\ndef wrong : Prop := ∀ e : Even, e.tag = 5000 → e.tag < 10\n\nend Mut2\n",
            "Mut2.wrong",
        ),
        (
            "namespace Hand2\n\nstructure Hand2ler (α : Type) where\n  run : Nat → α\n\ninductive Go where\n  | stop\n  | go (f : Option (Nat → Nat → Go))\n\ninductive Big where\n  | stop\n  | go (f g : Nat → Nat → Nat → Big)\n\ndef Go.stops : Go → Bool\n  | .stop => true\n  | .go _ => false\n\ndef Big.stops : Big → Bool\n  | .stop => true\n  | .go .. => false\n\ndef near (n : Nat) : Prop := n ∈ [10, 20, 30, 40, 50, 60, 70, 80, 90]\n\ndef go_true : Prop := ∀ n : Big, n.stops = n.stops\n\ndef small : Prop := ∀ n : Nat, n < 5\n\nend Hand2\n",
            "Hand2.small",
        ),
        (
            "namespace OptTrue\n\nstructure Node where\n  val : Nat\n  next : Option Node\n\ndef Node.len : Node → Nat\n  | ⟨_, none⟩ => 1\n  | ⟨_, some n⟩ => n.len + 1\n\ndef positive : Prop := ∀ n : Node, 0 < n.len\ndef rare : Prop := ∀ n : Node, n.len = 3 → n.val < 9\n\nend OptTrue\n",
            "OptTrue.rare",
        ),
        (
            "namespace Eq2\n\nstructure Pair where\n  a : Nat\n  b : Nat\n\ndef Pair.swap (p : Pair) : Pair := ⟨p.b, p.a⟩\n\ndef swap_same : Prop := ∀ p : Pair, p.swap = p\n\ninductive Tree where\n  | leaf\n  | node (l : Tree) (n : Nat) (r : Tree)\n\ndef Tree.mirror : Tree → Tree\n  | .leaf => .leaf\n  | .node l n r => .node r.mirror n l.mirror\n\ndef mirror_same : Prop := ∀ t : Tree, t.mirror = t\n\nend Eq2\n",
            "Eq2.swap_same",
        ),
        (
            "namespace Eq2\n\nstructure Pair where\n  a : Nat\n  b : Nat\n\ndef Pair.swap (p : Pair) : Pair := ⟨p.b, p.a⟩\n\ndef swap_same : Prop := ∀ p : Pair, p.swap = p\n\ninductive Tree where\n  | leaf\n  | node (l : Tree) (n : Nat) (r : Tree)\n\ndef Tree.mirror : Tree → Tree\n  | .leaf => .leaf\n  | .node l n r => .node r.mirror n l.mirror\n\ndef mirror_same : Prop := ∀ t : Tree, t.mirror = t\n\nend Eq2\n",
            "Eq2.mirror_same",
        ),
        (
            "namespace Enumb\n\ninductive Action where\n  | c0\n  | c1\n  | c2\n  | c3\n  | c4\n  | c5\n  | c6\n  | c7\n  | c8\n  | c9\n  | c10\n  | c11\n  | c12\n  | c13\n\nstructure Store where\n  held : Nat → Bool\n\ndef Store.owner (s : Store) : Bool := s.held 77\n\ndef Store.other (s : Store) : Bool := s.held 78\n\ndef wrong : Prop := ∀ s : Store, s.owner = s.other\n\nend Enumb\n",
            "Enumb.wrong",
        ),
        (
            "namespace Big4\n\ninductive Go where\n  | stop\n  | go (f g : Nat → Nat → Nat → Go)\n\ndef Go.stops : Go → Bool\n  | .stop => true\n  | .go .. => false\n\ndef near (n : Nat) : Bool := n ∈ [10, 20, 30, 40]\n\ndef wrong : Prop := ∀ g : Go, g.stops = true\n\nend Big4\n",
            "Big4.wrong",
        ),
        (
            "namespace Abbr\n\nabbrev Table (α : Type) := Nat → Nat → α\n\ninductive Go where\n  | stop\n  | go (f : Table Go)\n\ndef Go.stops : Go → Bool\n  | .stop => true\n  | .go .. => false\n\ndef wrong : Prop := ∀ g : Go, g.stops = true\n\ndef other : Prop := ∀ g : Go, g.stops = g.stops\n\ndef small : Prop := ∀ n : Nat, n < 5\n\nend Abbr\n",
            "Abbr.wrong",
        ),
        (
            "namespace Call\n\ndef a1 (n : Nat) : Prop := n < 5\ndef e (n : Nat) : Prop := a1 n\ndef d (n : Nat) : Prop := e n\ndef c (n : Nat) : Prop := d n\ndef b (n : Nat) : Prop := c n\ndef a (n : Nat) : Prop := b n\n\ndef wrong : Prop := ∀ n : Nat, a n\n\nend Call\n",
            "Call.wrong",
        ),
        (
            "namespace Samp\n\nstructure Req where\n  path : Nat\n  body : Nat\n\ndef Req.samples : List Req := [⟨7123, 9456⟩]\n\nstructure Box where\n  req : Req\n  tag : Nat\n\ndef direct : Prop := ∀ r : Req, r.path ≠ 7000 + 123\n\ndef boxed : Prop := ∀ b : Box, b.req.path ≠ 7000 + 123\n\nend Samp\n",
            "Samp.boxed",
        ),
    ] {
        let refuted = refuted_by_the_search(&runner, text);
        assert!(refuted.contains(&wrong.to_string()), "{wrong}: {refuted:?}");
    }
}

#[test]
fn a_function_in_a_counterexample_claims_a_value_only_where_it_was_read() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Own3.lean");
    fs::write(&path, "import Plausible\n\nnamespace Own3\n\nstructure State where\n  held : Nat → Bool\n\n\n\ninstance : Plausible.Arbitrary State := ⟨pure ⟨fun n => decide (n > 20)⟩⟩\n\ndef wrong : Prop := ∀ s : State, s.held (3 * 3) = true\n\nend Own3\n").expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let search = spec.search(&["Own3.wrong"]);
    let said = runner.verify(&search.lean_code, None).said();
    let found = read_search(&search, &said);
    let Answer::Refuted(refutation) = &found[0] else {
        panic!("{found:?}");
    };
    let shown = refutation.counterexample.join(" ");
    assert!(
        shown.contains("| 21 => true | …") && !shown.contains("| _"),
        "{shown}"
    );
}

#[test]
fn a_property_that_reaches_the_function_through_a_condition_is_not_called_weak() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Weak.lean");
    fs::write(&path, "namespace Weak\n\n/-- code: x.py f -/\ndef f (n : Nat) : Nat := n + 1\n\ndef f.inputs : List Nat := [0, 1, 2, 7]\n\ndef exact (n : Nat) : Prop := f n = n + 1\n\ndef direct : Prop := ∀ n : Nat, 0 ≤ f n\n\ndef pinned : Prop := ∀ n : Nat, 0 ≤ f n ∧ exact n\n\nend Weak\n").expect("the spec is written");
    fs::write(dir.path().join("x.py"), "def f(n):\n    return n + 1\n")
        .expect("the code is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let search = spec.weak_search(&[("Weak.f", 0)], &["Weak.direct", "Weak.pinned"]);
    let result = runner.verify(&search.lean_code, None);
    let found = read_search(&search, &result.said());
    assert_eq!(found[0], Answer::Unrefuted, "{}", result.output);
    assert!(
        matches!(&found[1], Answer::Untested { said } if said.contains("also reaches Weak.f")),
        "{}",
        result.output
    );
}

/// Every property of `text` gets an answer, and the search refutes those whose name ends in `_wrong`
/// and no other.
fn holds_to_its_names(runner: &Runner, text: &str) {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Kinds.lean");
    fs::write(&path, text).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let ids: Vec<&str> = spec.properties.iter().map(String::as_str).collect();
    let search = spec.search(&ids);
    let result = runner.verify(&search.lean_code, None);
    let wrong: Vec<String> = ids
        .iter()
        .zip(read_search(&search, &result.said()))
        .filter(|(id, answer)| match answer {
            Answer::Refuted(_) => !id.ends_with("_wrong"),
            Answer::Unrefuted => id.ends_with("_wrong"),
            _ => true,
        })
        .map(|(id, answer)| format!("{id}: {answer:?}"))
        .collect();
    assert!(wrong.is_empty(), "{}\n{}", wrong.join("\n"), result.output);
}

#[test]
fn a_search_draws_each_kind_of_type_a_spec_can_define() {
    let Some(runner) = runner() else {
        return;
    };
    let text = "namespace Kinds\n\ninductive Tree where\n  | leaf (n : Nat)\n  | node (l r : Tree)\n\ndef Tree.size : Tree → Nat\n  | .leaf _ => 1\n  | .node l r => l.size + r.size\n\ninductive Value where\n  | num (n : Nat)\n  | arr (l : List Value)\n\ndef Value.width : Value → Nat\n  | .num _ => 0\n  | .arr l => l.length\n\nmutual\ninductive Even where\n  | zero\n  | succ (o : Odd)\ninductive Odd where\n  | succ (e : Even)\nend\n\nmutual\ndef Even.count : Even → Nat\n  | .zero => 0\n  | .succ o => o.count + 1\ndef Odd.count : Odd → Nat\n  | .succ e => e.count + 1\nend\n\ninductive Fn where\n  | stop\n  | go (f : Nat → Fn)\n\ndef Fn.depth : Nat → Fn → Nat\n  | 0, _ => 0\n  | _, .stop => 0\n  | n + 1, .go f => (f n).depth n + 1\n\ninductive Color where\n  | red\n  | green\n\n@[ext] structure Store where\n  held : Nat → Bool\n  paint : Color → Nat\n\nprivate structure Cell where\n  runs : List (List Char)\n\nstructure Row where\n  cells : List Cell\n\nstructure Table where\n  rows : List Row\n\ndef near (a : Nat) := a < 3\n\ndef tree : Prop := ∀ t : Tree, 0 < t.size\ndef tree_wrong : Prop := ∀ t : Tree, t.size < 3\ndef value : Prop := ∀ v : Value, 0 ≤ v.width\ndef value_wrong : Prop := ∀ v : Value, v.width < 2\ndef mutual_ : Prop := ∀ o : Odd, o.count % 2 = 1\ndef mutual_wrong : Prop := ∀ e : Even, e.count = 0\ndef function : Prop := ∀ f : Fn, f.depth 3 ≤ 3\ndef function_wrong : Prop := ∀ f : Fn, f.depth 3 < 2\ndef store : Prop := ∀ s : Store, s.held 2 = s.held 2 ∧ s.paint .red = s.paint .red\ndef store_wrong : Prop := ∀ s : Store, s.paint .red = s.paint .green\ndef numeral_wrong : Prop := ∀ s : Store, s.held 77 = s.held 78\ndef table : Prop := ∀ t : Table, t.rows.length = t.rows.length\ndef inferred_wrong : Prop := ∀ a : Nat, near a\n\nend Kinds\n";
    holds_to_its_names(&runner, text);
}

#[test]
fn a_search_decides_a_condition_that_calls_itself() {
    let Some(runner) = runner() else {
        return;
    };
    holds_to_its_names(
        &runner,
        include_str!("../../../tests/fixtures/search/Recursive.lean"),
    );
}

#[test]
fn a_search_draws_a_type_at_each_of_its_parameters() {
    let Some(runner) = runner() else {
        return;
    };
    holds_to_its_names(
        &runner,
        include_str!("../../../tests/fixtures/search/Parameters.lean"),
    );
}

#[test]
fn a_search_decides_whether_an_integer_exists_between_two_bounds() {
    let Some(runner) = runner() else {
        return;
    };
    holds_to_its_names(
        &runner,
        include_str!("../../../tests/fixtures/search/Bounded.lean"),
    );
}

#[test]
fn a_search_keeps_the_instances_a_spec_writes() {
    let Some(runner) = runner() else {
        return;
    };
    holds_to_its_names(
        &runner,
        include_str!("../../../tests/fixtures/search/Instances.lean"),
    );
}

#[test]
fn a_search_ends_when_a_type_hides_its_lists_and_still_draws_large_numbers() {
    let Some(runner) = runner() else {
        return;
    };
    holds_to_its_names(
        &runner,
        include_str!("../../../tests/fixtures/search/Hidden.lean"),
    );
}

#[test]
fn a_condition_that_calls_itself_too_often_costs_no_other_property_its_search() {
    let Some(runner) = runner() else {
        return;
    };
    let text = "namespace Fib\n\ndef fib : Nat → Prop\n  | 0 => True\n  | 1 => True\n  | n + 2 => fib n ∧ fib (n + 1)\n\ndef noDup : List Nat → Prop\n  | [] => True\n  | a :: rest => (∀ b ∈ rest, a ≠ b ∨ a = b) ∧ noDup rest\n\ndef pairs (l : List Nat) : Prop := ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, a + b + c < 9999 ∧ noDup l\n\ndef fib_right : Prop := ∀ n : Nat, fib n\ndef pairs_right : Prop := ∀ l : List Nat, pairs l\ndef sum_wrong : Prop := ∀ a b : Nat, a + b < 9\ndef len_wrong : Prop := ∀ l : List Nat, l.length < 3\ndef low_wrong : Prop := ∀ n : Nat, n < 60\n\nend Fib\n";
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Fib.lean");
    fs::write(&path, text).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let ids: Vec<&str> = spec.properties.iter().map(String::as_str).collect();
    let search = spec.search(&ids);
    let answers = read_search(&search, &runner.verify(&search.lean_code, None).said());
    assert!(
        answers[..2].iter().all(
            |answer| matches!(answer, Answer::Untested { said } if said.contains("too often"))
        ),
        "{answers:?}"
    );
    assert!(
        answers[2..]
            .iter()
            .all(|answer| matches!(answer, Answer::Refuted(_))),
        "{answers:?}"
    );
}

#[test]
fn a_search_decides_a_match_and_the_equality_of_a_type_that_lists_itself() {
    let Some(runner) = runner() else {
        return;
    };
    holds_to_its_names(
        &runner,
        include_str!("../../../tests/fixtures/search/Matches.lean"),
    );
}

#[test]
fn a_condition_keeps_the_instance_its_spec_writes_and_gets_one_otherwise() {
    let Some(runner) = runner() else {
        return;
    };
    let own = "namespace Own\n\ndef covers (a b : Nat) : Prop := ∃ k, b = a + k\n\ninstance (a b : Nat) : Decidable (covers a b) :=\n  decidable_of_iff (a ≤ b) ⟨fun h => ⟨b - a, by omega⟩, fun ⟨_, h⟩ => by omega⟩\n\ndef total : Prop := ∀ a b : Nat, covers a b\n\ndef self : Prop := ∀ a : Nat, covers a a\n\nend Own\n";
    assert_eq!(refuted_by_the_search(&runner, own), ["Own.total"]);
    let live = "import Formal.Temporal\n\nnamespace Live\n\nstructure State where\n  n : Nat\n\ninductive Action where\n  | tick\n  | reset\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .tick => ⟨min 3 (s.n + 1)⟩\n  | .reset => ⟨0⟩\n\ndef fills : Prop := Temporal.reachable init step (fun s => s.n = 3)\n\ndef kept : Prop := ∀ s : State, (step s .tick).n = s.n + 1\n\nend Live\n";
    assert_eq!(refuted_by_the_search(&runner, live), ["Live.kept"]);
    let shapes = "namespace Shapes\n\nstructure Pair where\n  a : Nat\n  b : Nat\n\ndef Pair.ok (p : Pair) : Prop := p.a ≤ p.b\n\ndef near (a : Nat) (gap : Nat := 3) : Prop := a < gap\n\nprivate def hidden (a : Nat) : Prop := a < 4\n\ndef multi\n    (a : Nat)\n    (b : Nat) :\n    Prop :=\n  a < b\n\ndef byMatch : List Nat → Prop\n  | [] => True\n  | x :: xs => x < 5 ∧ byMatch xs\n\ndef arrow : Nat → Prop := fun n => n < 9\n\ndef dotted : Prop := ∀ p : Pair, p.ok\n\ndef defaulted : Prop := ∀ a : Nat, near a\n\ndef privately : Prop := ∀ a : Nat, hidden a\n\ndef lines : Prop := ∀ a b : Nat, multi a b\n\ndef recursion : Prop := ∀ l : List Nat, byMatch l\n\ndef arrowed : Prop := ∀ a : Nat, arrow a\n\nend Shapes\n";
    assert_eq!(
        refuted_by_the_search(&runner, shapes),
        [
            "dotted",
            "defaulted",
            "privately",
            "lines",
            "recursion",
            "arrowed"
        ]
        .map(|name| format!("Shapes.{name}"))
    );
}

const TICKS: &str = "namespace Ticks\n\ninductive Node where\n  | a\n  | b\n  deriving DecidableEq\n\nstructure State where\n  clock : Node → Nat\n\ninductive Action where\n  | send (i j : Node)\n\ndef init : State := ⟨fun _ => 0⟩\n\ndef step (s : State) : Action → State\n  | .send i j => { s with clock := fun m => if m == i then max (s.clock i) (s.clock j) + 1 else s.clock m }\n\ndef same (s : State) : Prop := s.clock .a = s.clock .a\n\ndef small (s : State) : Prop := s.clock .a < 3\n\nend Ticks\n";

#[test]
fn a_search_ends_on_a_state_that_holds_a_function_which_reads_itself_twice() {
    let Some(runner) = runner() else {
        return;
    };
    let state = "structure State where\n  clock : Node → Nat\n";
    let init = "⟨fun _ => 0⟩";
    let wrapped = TICKS
        .replace("{ s with clock := fun m =>", ".mk (fun m =>")
        .replace(" }\n", ")\n");
    let shapes = [
        ("a structure", TICKS.to_string()),
        (
            "an abbreviation",
            TICKS.replace(state, "structure Core where\n  clock : Node → Nat\n\nabbrev State := Core\n"),
        ),
        (
            "a definition",
            TICKS
                .replace(state, "def State := Node → Nat\n\ndef State.clock (s : State) : Node → Nat := s\n")
                .replace(init, "fun _ => 0")
                .replace("{ s with clock := fun m =>", "fun m =>")
                .replace(" }\n", "\n"),
        ),
        ("a type with `BEq` only", TICKS.replace("deriving DecidableEq", "deriving BEq, Repr")),
        (
            "a field that needs another field",
            TICKS
                .replace(state, "structure State where\n  n : Nat\n  f : Fin (n + 1) → Nat\n  clock : Node → Nat\n")
                .replace(init, "⟨1, fun _ => 0, fun _ => 0⟩"),
        ),
        (
            "a proof about another field",
            TICKS
                .replace(state, "structure State where\n  up : Node → Nat\n  ok : up .a = 0\n  clock : Node → Nat\n")
                .replace(init, "⟨fun _ => 0, rfl, fun _ => 0⟩"),
        ),
        (
            "an inductive type",
            wrapped
                .replace(state, "inductive State where\n  | off\n  | mk (clock : Node → Nat)\n\ndef State.clock : State → Node → Nat\n  | .off => fun _ => 0\n  | .mk f => f\n")
                .replace(init, ".off"),
        ),
        (
            "an option",
            TICKS
                .replace(state, "structure State where\n  row : Option (Node → Nat)\n\ndef State.clock (s : State) : Node → Nat := match s.row with | some f => f | none => fun _ => 0\n")
                .replace(init, "⟨some (fun _ => 0)⟩")
                .replace("{ s with clock := fun m =>", "⟨some (fun m =>")
                .replace(" }\n", ")⟩\n"),
        ),
        (
            "a list",
            TICKS
                .replace(state, "structure State where\n  row : List (Node → Nat)\n\ndef State.clock (s : State) : Node → Nat := s.row.headD (fun _ => 0)\n")
                .replace(init, "⟨[fun _ => 0]⟩")
                .replace("{ s with clock := fun m =>", "⟨[fun m =>")
                .replace(" }\n", "]⟩\n"),
        ),
        (
            "a sum",
            TICKS
                .replace(state, "structure State where\n  row : Sum (Node → Nat) Nat\n\ndef State.clock (s : State) : Node → Nat := match s.row with | .inl f => f | .inr n => fun _ => n\n")
                .replace(init, "⟨.inl (fun _ => 0)⟩")
                .replace("{ s with clock := fun m =>", "⟨.inl (fun m =>")
                .replace(" }\n", ")⟩\n"),
        ),
        (
            "an equality that Lean cannot run",
            TICKS
                .replace("namespace Ticks", "open Classical\n\nnamespace Ticks")
                .replace(state, "structure Id where\n  f : Nat → Nat\n\ninstance : BEq Id := ⟨fun x y => x.f 0 == y.f 0⟩\n\nstructure State where\n  held : Id → Nat\n\ndef State.clock (s : State) (n : Node) : Nat := s.held ⟨fun _ => match n with | .a => 0 | .b => 1⟩\n")
                .replace("def step (s : State) : Action → State\n  | .send i j => { s with clock := fun m => if m == i then max (s.clock i) (s.clock j) + 1 else s.clock m }", "def step (s : State) : Action → State\n  | .send _ _ => ⟨fun m => if m == ⟨fun _ => 0⟩ then s.held m + 1 else s.held m⟩"),
        ),
        (
            "a spec that takes the name",
            TICKS.replace("def same", "def run.formal_kept (_ : List Action) : State := ⟨fun _ => 9⟩\n\ndef same"),
        ),
    ];
    let dir = tempfile::tempdir().expect("a temporary directory");
    for (at, (shape, text)) in shapes.iter().enumerate() {
        let path = dir.path().join(format!("Ticks{at}.lean"));
        fs::write(&path, text).expect("the spec is written");
        let spec =
            LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
        let search = spec.search(&["Ticks.same.always", "Ticks.small.always"]);
        let result = runner.verify(&search.lean_code, Some(Duration::from_secs(20)));
        let answers = read_search(&search, &result.said());
        assert!(
            matches!(&answers[..], [Answer::Unrefuted, Answer::Refuted(found)] if !found.counterexample.concat().contains(":= []")),
            "{shape}: {answers:?}: {}",
            result.output
        );
    }
}

const VOTES: &str = "namespace Votes\n\nstructure State where\n  vote : Option (Option Nat)\n  won : Bool\n  count : Nat\n\ninductive Action where\n  | wait\n  | abstain\n  | close\n\ndef init : State := ⟨none, false, 0⟩\n\ndef step (s : State) : Action → State\n  | .wait => s\n  | .abstain => { s with vote := some none }\n  | .close => { s with won := s.vote == some none }\n\ndef fine (s : State) : Prop := s.count = 0\n\nend Votes\n";

#[test]
fn states_that_print_the_same_are_not_merged_and_the_named_steps_are_compared_first() {
    let hidden = serde_json::json!(
        std::iter::once("wait")
            .chain(std::iter::repeat_n(HIDDEN, 30))
            .collect::<Vec<_>>()
    )
    .to_string();
    let mut states = vec![serde_json::json!([]); 31];
    states[0] = serde_json::json!([{ "count": 9 }]);
    let states = serde_json::Value::from(states).to_string();
    let Some(read) = traced(
        "Votes",
        VOTES,
        &[
            (r#"["?","close"]"#, r#"[[],[{"won":true}]]"#),
            (&hidden, &states),
        ],
    ) else {
        return;
    };
    assert!(
        matches!(&read[0], Traced::States { states, taken } if states.len() == 2 && taken[0] == "abstain"),
        "{:?}",
        read[0]
    );
    assert!(
        matches!(&read[1], Traced::States { states, .. } if states.len() == 1),
        "{:?}",
        read[1]
    );
}

const RICH: &str = "namespace Rich\n\nstructure Inner where\n  a : Nat\n  b? : Option Nat\n\nstructure State where\n  x : Float\n  pair : Inner × Int\n  list : List Inner\n  maybe : Option Nat\n  f : Nat → Inner\n\ninductive Action where\n  | go\n\ndef init : State := ⟨0, (⟨0, none⟩, 0), [], none, fun _ => ⟨0, none⟩⟩\n\ndef step (s : State) : Action → State\n  | .go => ⟨0.1, (⟨1, some 2⟩, -3), [⟨4, none⟩], none, fun n => ⟨n, some n⟩⟩\n\ndef fine (s : State) : Prop := s.maybe = none\n\nend Rich\n";

#[test]
fn lean_and_rust_agree_on_what_fits_a_recorded_state() {
    let cases = [
        (r#"{"x":0.1}"#, true),
        (r#"{"x":0.2}"#, false),
        (r#"{"x":"0.1"}"#, false),
        (r#"{"pair":[{"a":1,"b":2},-3]}"#, true),
        (r#"{"pair":[{"b":2},-3]}"#, true),
        (r#"{"pair":[{"a":1},-3]}"#, false),
        (r#"{"pair":[{"a":1,"b":2}]}"#, false),
        (r#"{"list":[{"a":4}]}"#, true),
        (r#"{"list":[{"a":4,"b":null}]}"#, false),
        (r#"{"list":[{}]}"#, false),
        (r#"{"maybe":null}"#, true),
        (r#"{"maybe":0}"#, false),
        (r#"{"f":[[3,{"a":3,"b":3}],[4,{"b":4}]]}"#, true),
        (r#"{"f":[[3,{"a":3,"b":4}]]}"#, false),
        (r#"{"f":[[3,{"a":3}]]}"#, false),
        (r#"{"other":1}"#, false),
        ("null", false),
        ("[]", false),
    ];
    let states: Vec<String> = cases
        .iter()
        .map(|(state, _)| format!("[[{state}],[]]"))
        .collect();
    let traces: Vec<(&str, &str)> = states
        .iter()
        .map(|states| (r#"["?","go"]"#, states.as_str()))
        .collect();
    let Some(read) = traced("Rich", RICH, &traces) else {
        return;
    };
    for ((recorded, fits), read) in cases.iter().zip(&read) {
        let Traced::States { states, .. } = read else {
            panic!("states, got {read:?}");
        };
        assert_eq!(states.len() == 2, *fits, "Lean on {recorded}");
        assert_eq!(
            holds_to(&states[0], recorded).0,
            *fits,
            "Rust on {recorded}"
        );
    }
}

const CLOCKS: &str = "namespace Clocks\n\nstructure State where\n  clock : Nat → Nat\n\ninductive Action where\n  | send (a b : Nat)\n\ndef init : State := ⟨fun _ => 0⟩\n\ndef step (s : State) : Action → State\n  | .send a b => { s with clock := fun m => if m = b then max (s.clock a) (s.clock b) + 1 else s.clock m }\n\ndef fine (s : State) : Prop := s.clock 0 = s.clock 0\n\nend Clocks\n";

const UNCLOSED: &str = "namespace Unclosed\n\nstructure Name where\n  «my-c» : Char\n  seat : Fin 3\n\nstructure State where\n  last : Name × Nat\n  log : Nat → List Char\n\ninductive Action where\n  | put (c : Char) (s : List Char)\n\ndef init : State := ⟨(⟨'z', 0⟩, 0), fun _ => []⟩\n\ndef step (s : State) : Action → State\n  | .put c t => ⟨(⟨c, 2⟩, 1), fun n => if n = 0 then t else s.log n⟩\n\ndef fine (s : State) : Prop := s.last.2 < 100\n";

#[test]
fn a_spec_with_an_unclosed_namespace_reads_characters_and_escaped_names() {
    let Some(read) = traced(
        "Unclosed",
        UNCLOSED,
        &[(
            r#"[{"put":{"c":"a","s":"hi"}}]"#,
            r#"[[{"last":[{"my-c":"a"},1],"log":[[0,"hi"]]}]]"#,
        )],
    ) else {
        return;
    };
    let state = last_state(&read[0]);
    assert_eq!(
        holds_to(state, r#"{"last":[{"my-c":"a"},1],"log":[[0,"hi"]]}"#),
        (true, "last.seat".to_string())
    );
    assert!(!holds_to(state, r#"{"last":[{"my-c":"b"},1]}"#).0);
}

const MATRIX: &str = "namespace Matrix\n\ninductive Node where\n  | a\n  | b\n  deriving BEq\n\nstructure State where\n  seen : Nat → Nat → Nat\n  clock : Node → Nat\n\ninductive Action where\n  | go\n\ndef init : State := ⟨fun _ _ => 0, fun _ => 0⟩\n\ndef step (s : State) : Action → State\n  | .go => ⟨fun i j => max (s.seen i j) (s.seen j i) + 1, fun n => max (s.clock n) (s.clock .a) + 1⟩\n\ndef fine (s : State) : Prop := s.seen 0 0 = s.seen 0 0\n\nend Matrix\n";

#[test]
fn a_long_trace_of_a_function_of_two_arguments_or_without_decidable_equality_ends() {
    let steps = 200;
    let actions = serde_json::json!(vec!["go"; steps]).to_string();
    let mut states = vec![serde_json::json!([]); steps];
    let last = serde_json::json!({ "seen": [[1, [[2, steps]]]], "clock": [["b", steps]] });
    states[steps - 1] = serde_json::json!([last]);
    let states = serde_json::Value::from(states).to_string();
    let Some(read) = traced("Matrix", MATRIX, &[(&actions, &states)]) else {
        return;
    };
    assert_eq!(unmarked(last_state(&read[0])), last);
}

#[test]
fn a_long_trace_of_a_function_that_reads_itself_twice_ends() {
    let steps = 2_000;
    let actions: Vec<serde_json::Value> = (0..steps)
        .map(|at| serde_json::json!({ "send": { "a": at % 2, "b": (at + 1) % 2 } }))
        .collect();
    let mut states = vec![serde_json::json!([]); steps];
    states[steps - 1] = serde_json::json!([{ "clock": [[0, steps], [1, steps - 1], [2, 0]] }]);
    let actions = serde_json::Value::from(actions).to_string();
    let states = serde_json::Value::from(states).to_string();
    let Some(read) = traced("Clocks", CLOCKS, &[(&actions, &states)]) else {
        return;
    };
    assert_eq!(
        unmarked(last_state(&read[0])),
        serde_json::json!({ "clock": [[0, steps], [1, steps - 1], [2, 0]] })
    );
}

#[test]
fn a_trace_runs_the_spec_along_its_actions() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Counter.lean");
    fs::write(&path, COUNTER).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let file = spec.trace_check(&[
        &recorded(
            r#"["inc",{"add":{"n":3}},{"rename":{"s":"a\"b"}}]"#,
            "[[],[],[]]",
        ),
        &recorded(r#"["jump"]"#, "[[]]"),
    ]);
    let result = runner.verify(&file, Some(Duration::from_mins(2)));
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let read = read_traces(2, &printed).expect("an answer for each trace");
    assert_eq!(
        states_of(&read[0]),
        [
            serde_json::json!({ "count": 1, "name": "" }),
            serde_json::json!({ "count": 4, "name": "" }),
            serde_json::json!({ "count": 4, "name": "a\"b" }),
        ],
        "{}",
        result.output
    );
    assert!(matches!(read[1], Traced::Unread(_)), "{:?}", read[1]);
}

const TYPED: &str = "namespace Typed\n\nstructure State where\n  seen : List Char\n\ndef init : State := ⟨[]⟩\n\ndef step (s : State) (c : Char) : State := ⟨c :: s.seen⟩\n\ndef short (s : State) : Prop := s.seen.length < 100\n\nend Typed\n";

#[test]
fn a_trace_of_an_action_type_the_spec_does_not_declare_runs() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Typed.lean");
    fs::write(&path, TYPED).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let file = spec.trace_check(&[&recorded(r#"["a","b"]"#, "[[],[]]")]);
    let result = runner.verify(&file, Some(Duration::from_mins(2)));
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let read = read_traces(1, &printed).expect("an answer for the trace");
    assert_eq!(
        states_of(&read[0]),
        [
            serde_json::json!({ "seen": "a" }),
            serde_json::json!({ "seen": "ba" }),
        ],
        "{}",
        result.output
    );
}

#[test]
fn a_second_model_is_searched_when_the_first_defines_valid() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let bounded = THRESHOLD.replace(
        "def small_below",
        "def small.valid (n : Nat) : Bool := n < 1000\n\ndef small_below",
    );
    let (first, second) = pair_of_models(dir.path(), &bounded, "n ≤ 60");
    let result = runner.verify(
        &first.apart(&second, &second.pairs.iter().collect::<Vec<_>>()),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let apart = read_apart("Threshold.small", &printed).expect("Lean printed the search");
    assert_eq!(apart.apart.len(), 1, "{:?}", apart.apart);
}

#[test]
fn each_way_to_write_a_bound_in_valid_gives_the_inputs_at_it() {
    let Some(runner) = runner() else {
        return;
    };
    for bound in [
        "-9223372036854775808 ≤ n && n ≤ 9223372036854775807",
        "-2 ^ 63 ≤ n && n < 2 ^ 63",
        "Int64.minValue.toInt ≤ n && n ≤ Int64.maxValue.toInt",
        "-limit ≤ n && n < limit",
        "fits n",
        "n < 9223372036854775808 && n > -2 ^ 63 - 1",
    ] {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let path = dir.path().join("Wide.lean");
        fs::write(
            &path,
            format!(
                "namespace Wide\n\ndef limit : Int := 2 ^ 63\n\ndef fits (n : Int) : Bool := -limit ≤ n && n < limit\n\n/-- code: wide.rs same -/\ndef same (n : Int) : Int := n\n\ndef same.inputs : List Int := [3]\n\ndef same.valid (n : Int) : Bool := {bound}\n\ndef same_zero : Prop := same 0 = 0\n\nend Wide\n"
            ),
        )
        .expect("the spec is written");
        let spec =
            LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
        let result = runner.verify(
            &spec.evaluation(&["Wide.same"]),
            Some(Duration::from_mins(2)),
        );
        assert!(result.success, "{bound}: {:?}", result.errors);
        let printed = result.printed();
        let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
        let compared: Vec<_> = spec.compared.iter().collect();
        let inputs =
            &read_evaluation(&compared, &printed).expect("Lean printed the answers")[0].inputs;
        for end in [i64::MIN, i64::MAX] {
            assert!(inputs.contains(&serde_json::json!(end)), "{bound}: {end}");
        }
    }
}

#[test]
fn a_bound_of_valid_draws_no_integer_past_64_bits() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Open.lean");
    fs::write(
        &path,
        "namespace Open\n\n/-- code: open.rs same -/\ndef same (n : Int) : Int := n\n\ndef same.inputs : List Int := [3]\n\ndef same.valid (n : Int) : Bool := n < 18446744073709551616\n\ndef same_zero : Prop := same 0 = 0\n\nend Open\n",
    )
    .expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let result = runner.verify(
        &spec.evaluation(&["Open.same"]),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let compared: Vec<_> = spec.compared.iter().collect();
    let inputs = &read_evaluation(&compared, &printed).expect("Lean printed the answers")[0].inputs;
    assert!(inputs.contains(&serde_json::json!(u64::MAX)), "{inputs:?}");
    assert!(
        inputs.iter().all(|input| input.is_i64() || input.is_u64()),
        "{inputs:?}"
    );
}

#[test]
fn a_valid_with_more_numbers_than_formal_draws_says_how_many_it_left_out() {
    let Some(runner) = runner() else {
        return;
    };
    for (count, characters, left_out) in [(16, 0, 0), (18, 0, 2), (3, 20, 0)] {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let path = dir.path().join("Many.lean");
        let letters = (0..characters).map(|n| format!("'{}' != 'z'", char::from(b'a' + n)));
        let numbers: Vec<String> = letters
            .chain((0..count).map(|n| format!("n != {}", 500 + n)))
            .collect();
        fs::write(
            &path,
            format!(
                "namespace Many\n\n/-- code: many.rs same -/\ndef same (n : Nat) : Nat := n\n\ndef same.inputs : List Nat := [3]\n\ndef same.valid (n : Nat) : Bool := {}\n\ndef same_zero : Prop := same 0 = 0\n\nend Many\n",
                numbers.join(" && ")
            ),
        )
        .expect("the spec is written");
        let spec =
            LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
        let result = runner.verify(
            &spec.evaluation(&["Many.same"]),
            Some(Duration::from_mins(2)),
        );
        assert!(result.success, "{:?}", result.errors);
        let printed = result.printed();
        let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
        let compared: Vec<_> = spec.compared.iter().collect();
        let evaluated = read_evaluation(&compared, &printed).expect("Lean printed the answers");
        assert_eq!(evaluated[0].left_out, left_out, "{count}");
        assert!(
            evaluated[0].inputs.contains(&serde_json::json!(499)),
            "{:?}",
            evaluated[0].inputs
        );
    }
}

#[test]
fn a_float_crosses_from_lean_with_its_exact_value() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Real.lean");
    fs::write(
        &path,
        "namespace Real\n\n/-- code: real.py pick -/\ndef pick (n : Nat) : List Float := if n = 0 then [1e-20] else if n = 1 then [2.0 ^ 69.0, 0.1] else [2.0]\n\ndef pick.inputs : List Nat := [0, 1, 2]\n\ndef pick_zero : Prop := (0 : Nat) = 0\n\nend Real\n",
    )
    .expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let result = runner.verify(
        &spec.evaluation(&["Real.pick"]),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let compared: Vec<_> = spec.compared.iter().collect();
    let evaluated = read_evaluation(&compared, &printed).expect("Lean printed the answers");
    assert_eq!(
        evaluated[0].answers[..3],
        [
            serde_json::json!([1e-20]),
            serde_json::json!([2f64.powi(69), 0.1]),
            serde_json::json!([2.0])
        ]
    );
}

#[test]
fn floats_are_drawn_between_zero_and_one_and_far_outside() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    fs::write(
        dir.path().join("mix.py"),
        "def part(x):\n    return 1.0 if x < 0.35 else 0.0\n",
    )
    .expect("the code is written");
    let path = dir.path().join("Mix.lean");
    fs::write(
        &path,
        "namespace Mix\n\n/-- code: mix.py mix -/\ndef mix (x : Float × List Float) : Float := x.1\n\ndef mix.inputs : List (Float × List Float) := []\n\n/-- code: mix.py far -/\ndef far (x : Float) : Float := x\n\ndef far.valid (x : Float) : Bool := x.abs < 1e300\n\ndef far.inputs : List Float := []\n\n/-- code: mix.py part -/\ndef part (x : Float) : Float := x\n\ndef part.valid (x : Float) : Bool := 0 ≤ x && x ≤ 1\n\ndef part.inputs : List Float := []\n\ndef mix_zero : Prop := (0 : Nat) = 0\n\nend Mix\n",
    )
    .expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let result = runner.verify(
        &spec.evaluation(&["Mix.mix", "Mix.far", "Mix.part"]),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let compared: Vec<_> = spec.compared.iter().collect();
    let evaluated = read_evaluation(&compared, &printed).expect("Lean printed the answers");
    let drawn = |at: usize| -> Vec<f64> {
        evaluated[at]
            .answers
            .iter()
            .map(|answer| answer.as_f64().expect("each drawn float is a number"))
            .collect()
    };
    let mixed = drawn(0);
    assert!(mixed.iter().any(|x| *x != 0.0 && x.abs() < 1e-12));
    assert!(mixed.iter().all(|x| x.abs() < 1e3));
    assert!(drawn(1).iter().any(|x| *x > 1e12) && drawn(1).iter().any(|x| *x < -1e12));
    assert!(mixed.iter().any(|x| *x < 0.0));
    assert!(evaluated[0].inputs.iter().any(|input| {
        input[1]
            .as_array()
            .is_some_and(|list| list.len() > 1 && list.iter().all(serde_json::Value::is_f64))
    }));
    let part = drawn(2);
    for seed in [0.35_f64.next_down(), 0.35, 0.35_f64.next_up()] {
        assert!(part.contains(&seed), "{seed}");
    }
    assert!(part.iter().filter(|x| 0.0 < **x && **x < 1.0).count() > 20);
    assert!(part.iter().all(|x| (0.0..=1.0).contains(x)));
}

fn inputs_of(runner: &Runner, spec: &str, code: &str) -> Vec<Vec<serde_json::Value>> {
    evaluated_of(runner, spec, code)
        .into_iter()
        .map(|evaluated| evaluated.inputs)
        .collect()
}

fn evaluated_of(runner: &Runner, spec: &str, code: &str) -> Vec<Evaluated> {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Drawn.lean");
    fs::write(&path, spec).expect("the spec is written");
    fs::write(dir.path().join("m.rs"), code).expect("the code is written");
    evaluated_at(runner, &path)
}

fn evaluated_at(runner: &Runner, path: &Path) -> Vec<Evaluated> {
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let functions: Vec<&str> = spec
        .compared
        .iter()
        .map(|compared| compared.function.as_str())
        .collect();
    let result = runner.verify(&spec.evaluation(&functions), Some(Duration::from_mins(1)));
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let compared: Vec<_> = spec.compared.iter().collect();
    read_evaluation(&compared, &printed).expect("Lean printed the answers")
}

#[test]
fn each_recorded_input_is_still_drawn() {
    let Some(runner) = runner() else {
        return;
    };
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/drawn");
    let mut drawn = Vec::new();
    for evaluated in evaluated_at(&runner, &fixture.join("Drawn.lean")) {
        assert_eq!(evaluated.unseeded, Vec::<String>::new());
        for input in &evaluated.inputs {
            drawn.push(format!("{} {input}", evaluated.function));
        }
    }
    let recorded = fixture.join("inputs.txt");
    if std::env::var_os("FORMAL_RECORD_DRAWN").is_some() {
        fs::write(&recorded, drawn.join("\n") + "\n").expect("the inputs are recorded");
    }
    let recorded = fs::read_to_string(recorded).expect("the recorded inputs are readable");
    let drawn: HashSet<&str> = drawn.iter().map(String::as_str).collect();
    let lost: Vec<&str> = recorded
        .lines()
        .filter(|line| !drawn.contains(line))
        .collect();
    assert_ne!(recorded, "");
    assert!(
        lost.is_empty(),
        "formal no longer draws {} recorded inputs, such as {:#?}",
        lost.len(),
        &lost[..lost.len().min(10)]
    );
}

#[test]
fn a_type_that_gets_no_seeds_is_named_and_default_arguments_lose_none() {
    let Some(runner) = runner() else {
        return;
    };
    let evaluated = evaluated_of(
        &runner,
        "namespace N\n\nstructure Vec (α : Type) (a : α) where\n  x : Int\n\ninductive P where\n  | mk (x : Int := 3) (y : Int := 4)\n  | hidden {x : Int} (y : Int)\n  | z\n\nstructure Box (α : Type) where\n  v : α\n  n : Int\n\n/-- code: m.rs vec -/\ndef vec (_ : Vec Nat 2) : Int := 0\n\ndef vec.inputs : List (Vec Nat 2) := [⟨1⟩]\n\n/-- code: m.rs p -/\ndef p (_ : P) : Int := 0\n\ndef p.inputs : List P := []\n\n/-- code: m.rs q -/\ndef q (_ : P × Box Int) : Vec Nat 2 := ⟨0⟩\n\ndef q.inputs : List (P × Box Int) := []\n\ninductive I (α : Type) where\n  | mk {x : α} (y : Int := 2)\n\n/-- code: m.rs i -/\ndef i (_ : I Int) : Int := 0\n\ndef i.inputs : List (I Int) := []\n\nprivate structure «odd v» (α : Type) (a : α) where\n  x : Int\n\nabbrev Fun := «odd v» Nat 2 → Int\n\n/-- code: m.rs al -/\ndef al : Fun := fun _ => 0\n\ndef al.inputs : List («odd v» Nat 2) := [⟨1⟩]\n\n/-- code: m.rs hid -/\nprivate def hid (_ : Vec Nat 2) : Int := 0\n\nprivate def hid.inputs : List (Vec Nat 2) := [⟨1⟩]\n\ndef one : Prop := (0 : Nat) = 0\n\nend N\n",
        "fn vec(n: i64) -> i64 { n + 700 }\nfn p(n: i64) -> i64 { n + 700 }\nfn q(n: i64) -> i64 { n + 700 }\nfn i(n: i64) -> i64 { n + 700 }\nfn al(n: i64) -> i64 { n + 700 }\nfn hid(n: i64) -> i64 { n + 700 }\n",
    );
    assert_eq!(evaluated[0].unseeded, ["N.Vec"]);
    assert_eq!(evaluated[1].unseeded, Vec::<String>::new());
    assert_eq!(evaluated[2].unseeded, Vec::<String>::new());
    let p = &evaluated[1].inputs;
    assert!(p.iter().any(|p| p["mk"]["x"] == 700), "{p:?}");
    assert!(p.iter().any(|p| p["mk"]["y"] == 700), "{p:?}");
    assert!(p.iter().any(|p| p["hidden"]["y"] == 700), "{p:?}");
    assert!(p.iter().any(|p| p["hidden"]["x"] == 700), "{p:?}");
    assert_eq!(evaluated[3].unseeded, Vec::<String>::new());
    assert!(evaluated[3].inputs.iter().any(|i| i["mk"]["x"] == 700));
    assert!(evaluated[3].inputs.iter().any(|i| i["mk"]["y"] == 700));
    assert_eq!(evaluated[4].unseeded, ["N.«odd v»"]);
    assert_eq!(evaluated[5].unseeded, ["N.Vec"]);
}

#[test]
fn recursive_types_get_the_constants_of_the_code_and_bounded_depth() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace R\n\ninductive Tree where\n  | leaf\n  | node (l : Tree) (n : Nat) (r : Tree)\n\ninductive Rose where\n  | tip (n : Nat)\n  | all (cs : List Rose)\n\ninductive Chain where\n  | on (n : Nat) (next : Option Chain)\n\ninductive Held : Prop where\n  | yes\n\n/-- code: m.rs tree -/\ndef tree (t : Tree) : Nat := match t with | .leaf => 0 | .node _ n _ => n\n\ndef tree.inputs : List Tree := []\n\n/-- code: m.rs rose -/\ndef rose (t : Rose) : Nat := match t with | .tip n => n | .all cs => cs.length\n\ndef rose.inputs : List Rose := []\n\n/-- code: m.rs chain -/\ndef chain (t : Chain) : Nat := match t with | .on n _ => n\n\ndef chain.inputs : List Chain := []\n\ndef held (_ : Held) : Nat := 0\n\ndef one : Prop := (0 : Nat) = 0\n\nend R\n",
        "fn tree(n: u64) -> u64 { if n > 700 { 1 } else { n } }\nfn rose(n: u64) -> u64 { if n > 700 { 1 } else { n } }\nfn chain(n: u64) -> u64 { if n > 700 { 1 } else { n } }\n",
    );
    let [tree, rose, chain] = &inputs[..] else {
        panic!("three functions are evaluated");
    };
    assert!(tree.iter().any(|t| t["node"]["n"] == 701));
    assert!(tree.iter().any(|t| t["node"]["l"]["node"]["l"].is_object()));
    assert!(
        tree.iter()
            .any(|t| t["node"]["n"].as_u64() > Some(10) && t["node"]["n"].as_u64() < Some(60))
    );
    assert!(rose.contains(&serde_json::json!({ "tip": { "n": 701 } })));
    assert!(rose.contains(&serde_json::json!({ "all": { "cs": [{ "tip": { "n": 1 } }] } })));
    assert!(chain.iter().any(|t| t["on"]["n"] == 701));
}

#[test]
fn a_structure_reaches_the_bounds_that_need_another_field_and_stays_small() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace S\n\nstructure Req where\n  index : Int\n  size : Int\n\nstructure Wide where\n  a : Int\n  b : Int\n  c : Int\n  d : Int\n\n/-- code: m.rs req -/\ndef req (r : Req) : Int := r.index % r.size\n\ndef req.valid (r : Req) : Bool := 0 < r.size && r.size < 100 && -2 ^ 63 ≤ r.index && r.index < 2 ^ 63\n\ndef req.inputs : List Req := []\n\n/-- code: m.rs wide -/\ndef wide (w : Wide × Wide × Wide) : Int := w.1.a\n\ndef wide.inputs : List (Wide × Wide × Wide) := []\n\n/-- code: m.rs far -/\ndef far (n : Nat) : Nat := n\n\ndef far.valid (n : Nat) : Bool := n < 2 ^ 128\n\ndef far.inputs : List Nat := []\n\n/-- code: m.rs near -/\ndef near (n : Nat) : Nat := n\n\ndef near.valid (n : Nat) : Bool := n < 2 ^ 128\n\ndef near.inputs : List Nat := []\n\n/-- code: m.rs ticks -/\ndef ticks (n : Nat) : Nat := n\n\ndef ticks.valid (n : Nat) : Bool := n < 2 ^ 128\n\ndef ticks.inputs : List Nat := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend S\n",
        "fn req(i: i64) -> i64 { i }\nfn wide(a: i64) -> i64 { a + 11 + 222 + 3333 + 44444 + 555555 }\nfn far(n: u128) -> u128 { n }\nfn near(n: u64) -> u64 { n }\nfn ticks(n: Ticks) -> Ticks { n }\n",
    );
    let [req, wide, far, near, ticks] = &inputs[..] else {
        panic!("five functions are evaluated");
    };
    assert!(req.iter().any(|r| r["index"] == i64::MIN));
    assert!(req.iter().any(|r| r["index"] == i64::MAX));
    assert!(wide.len() < 2500, "{}", wide.len());
    for part in 0..3 {
        let part = |w: &serde_json::Value| match part {
            0 => w[0].clone(),
            1 => w[1][0].clone(),
            _ => w[1][1].clone(),
        };
        for field in ["a", "b", "c", "d"] {
            assert!(wide.iter().any(|w| part(w)[field] == 555_555), "{field}");
        }
    }
    let largest: serde_json::Value =
        serde_json::from_str(&u128::MAX.to_string()).expect("a number");
    assert!(far.contains(&largest));
    assert!(near.iter().chain(ticks).all(|n| n.as_u64().is_some()));
}

#[test]
fn a_float_constant_is_drawn_below_zero_and_in_the_width_of_the_code() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace F\n\n/-- code: m.rs small -/\ndef small (x : Float) : Bool := x < -0.35\n\ndef small.inputs : List Float := []\n\n/-- code: m.rs full -/\ndef full (x : Float) : Bool := x < -0.35\n\ndef full.inputs : List Float := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend F\n",
        "fn small(x: f32) -> bool { x < -0.35 }\nfn full(x: f64) -> bool { x < -0.35 }\n",
    );
    let [small, full] = &inputs[..] else {
        panic!("two functions are evaluated");
    };
    let floats = |inputs: &[serde_json::Value]| -> Vec<f64> {
        inputs
            .iter()
            .map(|x| x.as_f64().expect("a float"))
            .collect()
    };
    for x in [0.35_f32.next_down(), 0.35, 0.35_f32.next_up()] {
        assert!(floats(small).contains(&f64::from(-x)), "{x}");
    }
    assert!(
        floats(small)
            .iter()
            .all(|x| x.to_bits().trailing_zeros() >= 29)
    );
    for x in [0.35_f64.next_down(), 0.35, 0.35_f64.next_up()] {
        assert!(floats(full).contains(&-x), "{x}");
    }
}

#[test]
fn each_constant_reaches_each_position_of_a_wide_input() {
    let Some(runner) = runner() else {
        return;
    };
    let constants: Vec<i64> = (1..=15).map(|n| n * 110).collect();
    let sum: Vec<String> = constants.iter().map(ToString::to_string).collect();
    let sum = sum.join(" + ");
    let inputs = inputs_of(
        &runner,
        "namespace W\n\nstructure P where\n  x : Int\n  y : Int\n  z : Int\n\nstructure D where\n  a : P\n  b : P\n  c : P\n\ninductive K where\n  | a (x y : Int)\n  | b (x y : Int)\n  | c (x y : Int)\n  | d (x y : Int)\n  | e (x y : Int)\n  | f (x y : Int)\n  | g (x y : Int)\n\n/-- code: m.rs five -/\ndef five (t : Int × Int × Int × Int × Int) : Int := t.1\n\ndef five.inputs : List (Int × Int × Int × Int × Int) := []\n\n/-- code: m.rs deep -/\ndef deep (d : D) : Int := d.a.x\n\ndef deep.inputs : List D := []\n\n/-- code: m.rs kind -/\ndef kind (k : K) : Int := match k with | .a x _ => x | _ => 0\n\ndef kind.inputs : List K := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend W\n",
        &format!(
            "fn five(a: i64) -> i64 {{ a + {sum} }}\nfn deep(a: i64) -> i64 {{ a + {sum} }}\nfn kind(a: i64) -> i64 {{ a + {sum} }}\n"
        ),
    );
    let [five, deep, kind] = &inputs[..] else {
        panic!("three functions are evaluated");
    };
    for inputs in &inputs {
        assert!(inputs.len() < 5000, "{}", inputs.len());
    }
    for constant in constants {
        let after = constant + 1;
        for at in ["/0", "/1/0", "/1/1/0", "/1/1/1/0", "/1/1/1/1"] {
            assert!(
                five.iter()
                    .any(|t| *t.pointer(at).expect("a position") == after),
                "{at} {after}"
            );
        }
        for part in ["a", "b", "c"] {
            for field in ["x", "y", "z"] {
                assert!(
                    deep.iter().any(|d| d[part][field] == after),
                    "{part}.{field} {after}"
                );
            }
        }
        for constructor in ["a", "b", "c", "d", "e", "f", "g"] {
            for field in ["x", "y"] {
                assert!(
                    kind.iter().any(|k| k[constructor][field] == after),
                    "{constructor} {field} {after}"
                );
            }
        }
    }
}

#[test]
fn a_type_with_a_parameter_and_a_mutual_type_get_the_constants_of_the_code() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace M\n\nstructure Box (α : Type) where\n  v : α\n\nmutual\ninductive Ev where\n  | z\n  | s (n : Nat) (o : Od)\ninductive Od where\n  | s (e : Ev)\nend\n\n/-- code: m.rs box -/\ndef box (b : Box Nat) : Nat := b.v\n\ndef box.inputs : List (Box Nat) := []\n\n/-- code: m.rs ev -/\ndef ev (e : Ev) : Nat := match e with | .z => 0 | .s n _ => n\n\ndef ev.inputs : List Ev := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend M\n",
        "fn box(n: u64) -> u64 { n + 700 }\nfn ev(n: u64) -> u64 { n + 700 }\n",
    );
    let [boxed, ev] = &inputs[..] else {
        panic!("two functions are evaluated");
    };
    assert!(boxed.iter().any(|b| b["v"] == 701), "{boxed:?}");
    assert!(ev.iter().any(|e| e["s"]["n"] == 701), "{ev:?}");
}

#[test]
fn a_type_that_holds_a_recursive_one_is_drawn_to_a_bounded_depth() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace T\n\ninductive Tree where\n  | leaf (n : Int)\n  | node (l r : Tree)\n\nstructure Req where\n  t : Tree\n  x : Int\n\ninductive Tr (α : Type) where\n  | leaf (a : α)\n  | node (l r : Tr α)\n\n/-- code: m.rs req -/\ndef req (q : Req) : Int := q.x\n\ndef req.inputs : List Req := []\n\n/-- code: m.rs tr -/\ndef tr (t : Tr Int) : Int := match t with | .leaf a => a | _ => 0\n\ndef tr.inputs : List (Tr Int) := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend T\n",
        "fn req(n: i64) -> i64 { n + 700 }\nfn tr(n: i64) -> i64 { n + 700 }\n",
    );
    let [req, tr] = &inputs[..] else {
        panic!("two functions are evaluated");
    };
    assert!(req.iter().any(|q| q["t"]["node"]["l"]["node"].is_object()));
    assert!(tr.iter().any(|t| t["node"]["l"]["node"].is_object()));
    assert!(tr.iter().any(|t| t["leaf"]["a"] == 701));
}

#[test]
fn a_constant_meets_a_neighbour_whose_fields_are_not_the_default() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace N\n\nstructure Range where\n  start : Int\n  step : Int\n\nstructure Req where\n  r : Range\n  x : Int\n\n/-- code: m.rs f -/\ndef f (q : Req) : Bool := q.x < 7000\n\ndef f.valid (q : Req) : Bool := q.r.step != 0 && q.r.start != 0\n\ndef f.inputs : List Req := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend N\n",
        "fn f(x: i64) -> bool { x < 7000 }\n",
    );
    assert!(inputs[0].iter().any(|q| q["x"] == 7000), "{:?}", inputs[0]);
}

#[test]
fn a_mutual_type_and_one_with_its_own_generator_stay_finite() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "import Plausible\n\nnamespace G\n\nmutual\ninductive Ex where\n  | num (n : Int)\n  | call (g : Group)\ninductive Group where\n  | mk (a b c : Ex)\nend\n\ninductive Tree where\n  | leaf (n : Int)\n  | node (l r : Tree)\n  deriving Plausible.Arbitrary\n\n/-- code: m.rs ex -/\ndef ex (e : Ex) : Int := match e with | .num n => n | _ => 0\n\ndef ex.inputs : List Ex := []\n\n/-- code: m.rs tree -/\ndef tree (t : Tree) : Int := match t with | .leaf n => n | _ => 0\n\ndef tree.inputs : List Tree := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend G\n",
        "fn ex(n: i64) -> i64 { n + 700 }\nfn tree(n: i64) -> i64 { n + 700 }\n",
    );
    let [ex, tree] = &inputs[..] else {
        panic!("two functions are evaluated");
    };
    assert!(ex.iter().any(|e| e["num"]["n"] == 701));
    assert!(tree.iter().any(|t| t["leaf"]["n"] == 701));
    assert!(tree.iter().any(|t| t["node"]["l"]["node"].is_object()));
}

#[test]
fn many_constructors_leave_room_for_a_constant_next_to_a_neighbour() {
    let Some(runner) = runner() else {
        return;
    };
    let constructors: Vec<String> = (1..=21).map(|k| format!("  | c{k} (x y : Int)")).collect();
    let constructors = constructors.join("\n");
    let sum: Vec<String> = (1..=16).map(|k| (k * 1100).to_string()).collect();
    let sum = sum.join(" + ");
    let inputs = inputs_of(
        &runner,
        &format!(
            "namespace C\n\ninductive K where\n{constructors}\n\n/-- code: m.rs f -/\ndef f (k : K) : Int := match k with | .c1 x _ => x | _ => 0\n\ndef f.inputs : List K := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend C\n"
        ),
        &format!("fn f(a: i64) -> i64 {{ a + {sum} }}\n"),
    );
    for k in 1..=21 {
        let name = format!("c{k}");
        assert!(
            inputs[0]
                .iter()
                .any(|i| i[&name]["x"] == 1100 && i[&name]["y"] == 1),
            "{name}"
        );
        assert!(
            inputs[0]
                .iter()
                .any(|i| i[&name]["y"] == 1100 && i[&name]["x"] == 1),
            "{name}"
        );
    }
}

#[test]
fn a_neighbour_has_no_default_part_whatever_the_types_of_its_fields() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace A\n\nstructure Range where\n  start : Int\n  tag : Array Int\n  step : Int\n\nstructure Req where\n  r : Range\n  x : Int\n\n/-- code: m.rs f -/\ndef f (q : Req) : Bool := q.x < 700\n\ndef f.valid (q : Req) : Bool := q.r.start != 0 && q.r.step != 0\n\ndef f.inputs : List Req := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend A\n",
        "fn f(x: i64) -> bool { x < 700 }\n",
    );
    assert!(inputs[0].iter().any(|q| q["x"] == 700));
    let pairs = inputs_of(
        &runner,
        "namespace B\n\n/-- code: m.rs f -/\ndef f (q : (Int × Int) × Int) : Bool := q.2 < 700\n\ndef f.valid (q : (Int × Int) × Int) : Bool := q.1.1 != 0 && q.1.2 != 0\n\ndef f.inputs : List ((Int × Int) × Int) := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend B\n",
        "fn f(x: i64) -> bool { x < 700 }\n",
    );
    assert!(
        pairs[0].iter().any(|q| q[1] == 700 || q[1][1] == 700),
        "{:?}",
        pairs[0]
    );
}

#[test]
fn a_constant_reaches_each_field_of_a_recursive_type() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace R\n\ninductive E where\n  | add (l r : E) (k : Int)\n  | lit (n : Int)\n  | neg (e : E)\n\ndef E.ok : E → Bool\n  | .lit n => n != 0\n  | .add l r _ => l.ok && r.ok\n  | .neg e => e.ok\n\n/-- code: m.rs f -/\ndef f (e : E) : Bool := e.ok\n\ndef f.valid (e : E) : Bool := e.ok\n\ndef f.inputs : List E := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend R\n",
        "fn f(n: i64) -> bool { n == 5000 }\n",
    );
    assert!(inputs[0].iter().any(|e| e["add"]["k"] == 5000));
    assert!(inputs[0].iter().any(|e| e["neg"]["e"]["lit"]["n"] == 5000));
}

#[test]
fn a_generator_the_spec_writes_for_a_mutual_type_is_kept() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "import Plausible\n\nnamespace W\n\nmutual\ninductive Ex where\n  | num (n : Int)\n  | call (g : Group)\ninductive Group where\n  | mk (a b : Ex)\nend\n\ninstance : Plausible.Arbitrary Ex := ⟨do\n  let a ← Plausible.Arbitrary.arbitrary\n  return .call (.mk (.num a) (.num 4321))⟩\n\n/-- code: m.rs f -/\ndef f (e : Ex) : Bool := match e with | .num _ => true | _ => false\n\ndef f.inputs : List Ex := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend W\n",
        "fn f(n: i64) -> bool { true }\n",
    );
    assert!(
        inputs[0]
            .iter()
            .any(|e| e["call"]["g"]["mk"]["b"]["num"]["n"] == 4321)
    );
}

#[test]
fn a_constant_reaches_a_field_of_a_fixed_width_type() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace U\n\n/-- code: m.rs f -/\ndef f (q : UInt64 × Int) : Bool := q.1 != 0\n\ndef f.valid (q : UInt64 × Int) : Bool := q.1 != 0\n\ndef f.inputs : List (UInt64 × Int) := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend U\n",
        "fn f(a: u64, n: i64) -> bool { n == 5000 }\n",
    );
    let has = |at: usize| inputs[0].iter().any(|q| q[at] == 5000 || q[at] == "5000");
    assert!(has(0) && has(1), "{:?}", inputs[0]);
}

#[test]
fn a_structure_of_many_fields_is_drawn_in_time() {
    let Some(runner) = runner() else {
        return;
    };
    let fields: Vec<String> = (0..100).map(|k| format!("  a{k} : Int")).collect();
    let fields = fields.join("\n");
    let inputs = inputs_of(
        &runner,
        &format!(
            "namespace L\n\nstructure S where\n{fields}\n\n/-- code: m.rs f -/\ndef f (s : S) : Int := s.a0\n\ndef f.inputs : List S := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend L\n"
        ),
        "fn f(a: i64) -> i64 { a + 5000 }\n",
    );
    for k in 0..100 {
        let field = format!("a{k}");
        assert!(inputs[0].iter().any(|s| s[&field] == 5000), "{field}");
    }
}

fn sign_missing(drawn: &[Vec<i64>], constants: &[i64]) -> Option<String> {
    let width = drawn[0].len();
    constants.iter().find_map(|constant| {
        (0..width).find_map(|at| {
            (0..width).filter(|other| *other != at).find_map(|other| {
                [-1, 0, 1].into_iter().find_map(|sign| {
                    (!drawn
                        .iter()
                        .any(|q| q[at] == *constant && q[other].signum() == sign))
                    .then(|| format!("{constant} at {at} with sign {sign} at {other}"))
                })
            })
        })
    })
}

fn leaves(value: &serde_json::Value) -> Vec<i64> {
    match value {
        serde_json::Value::Array(items) => items.iter().flat_map(leaves).collect(),
        serde_json::Value::Object(fields) => fields.values().flat_map(leaves).collect(),
        other => other.as_i64().into_iter().collect(),
    }
}

#[test]
fn each_constant_meets_each_sign_at_each_other_position() {
    let Some(runner) = runner() else {
        return;
    };
    let constants: Vec<i64> = (1..=16).map(|k| k * 100).collect();
    let shapes = [
        ("Int × Int × Int", 3),
        ("Int × Int × Int × Int", 4),
        ("Int × Int × Int × Int × Int", 5),
        ("(Int × Int) × Int × Int", 4),
        ("T", 3),
        ("S", 5),
        ("Outer", 3),
        ("Box (Box Int) × Int", 4),
        ("Two Int (Int × Int)", 4),
    ];
    let sum: Vec<String> = constants.iter().map(ToString::to_string).collect();
    let mut functions = Vec::new();
    let mut code = Vec::new();
    for (k, (shape, _)) in shapes.iter().enumerate() {
        functions.push(format!("/-- code: m.rs f{k} -/\ndef f{k} (_ : {shape}) : Int := 0\n\ndef f{k}.inputs : List ({shape}) := []\n"));
        code.push(format!(
            "fn f{k}(a: i64) -> i64 {{ a + {} }}\n",
            sum.join(" + ")
        ));
    }
    let inputs = inputs_of(
        &runner,
        &format!(
            "namespace N\n\nstructure T where\n  a : Int\n  b : Int\n  c : Int\n\nstructure P where\n  x : Int\n  y : Int\n\nstructure S where\n  p : P\n  q : Int × Int\n  c : Int\n\nstructure Outer where\n  t : P\n  k : Int\n\nstructure Box (α : Type) where\n  v : α\n  n : Int\n\nstructure Two (α β : Type) where\n  a : α\n  b : β\n  n : Int\n\n{}\ndef one : Prop := (0 : Nat) = 0\n\nend N\n",
            functions.join("\n")
        ),
        &code.concat(),
    );
    for (drawn, (shape, width)) in inputs.iter().zip(shapes) {
        let drawn: Vec<Vec<i64>> = drawn.iter().map(leaves).collect();
        assert_eq!(drawn[0].len(), width, "{shape}");
        assert_eq!(sign_missing(&drawn, &constants), None, "{shape}");
    }
}

#[test]
fn a_constant_meets_a_negative_value_inside_an_option_and_a_list() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace O\n\nstructure R where\n  r : Option Int\n  l : List Int\n  x : Int\n\n/-- code: m.rs f -/\ndef f (_ : R) : Int := 0\n\ndef f.inputs : List R := []\n\n/-- code: m.rs g -/\ndef g (_ : (Int × Int) × Int) : Int := 0\n\ndef g.inputs : List ((Int × Int) × Int) := []\n\nstructure Inner where\n  a : Int\n  b : Int\n\nstructure Outer where\n  t : Inner\n  k : Int\n\n/-- code: m.rs h -/\ndef h (_ : Outer) : Int := 0\n\ndef h.inputs : List Outer := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend O\n",
        "fn f(a: i64) -> i64 { a + 700 }\nfn g(a: i64) -> i64 { a + 700 }\nfn h(a: i64) -> i64 { a + 700 }\n",
    );
    assert!(inputs[0].iter().any(|r| r["x"] == 700 && r["r"] == -1));
    assert!(inputs[0].iter().any(|r| r["x"] == 700 && r["l"][0] == -1));
    assert!(inputs[1].iter().any(|q| {
        let q = leaves(q);
        q[0] == 700 && q[1] == 0 && q[2] < 0
    }));
    assert!(
        inputs[2].iter().any(|o| o["t"]["a"] == 700
            && o["t"]["b"] == 0
            && o["k"].as_i64().is_some_and(|k| k < 0))
    );
}

#[test]
fn a_recursive_type_with_many_constructors_is_drawn_and_stays_small() {
    let Some(runner) = runner() else {
        return;
    };
    let constructors: Vec<String> = (0..20)
        .map(|k| format!("  | b{k} (l r : S) (k : Int)"))
        .collect();
    let sum: Vec<String> = (1..=16).map(|k| (k * 100).to_string()).collect();
    let inputs = inputs_of(
        &runner,
        &format!(
            "namespace B\n\ninductive S where\n  | num (n : Int)\n{}\n\nmutual\ninductive X where\n  | num (n : Int)\n  | var (n : Nat)\n  | bin (l r : X) (k : Int)\n  | cal (a : Args)\n  | blk (b : Blk)\ninductive Args where\n  | none\n  | one (a : X)\n  | two (a b : X)\ninductive Stm where\n  | set (n : Nat) (e : X)\n  | iff (c : X) (t e : Blk)\n  | whl (c : X) (b : Blk)\n  | ret (e : X)\ninductive Blk where\n  | nil\n  | seq (s : Stm)\nend\n\n/-- code: m.rs f -/\ndef f (s : S) : Int := match s with | .num n => n | _ => 0\n\ndef f.inputs : List S := []\n\n/-- code: m.rs g -/\ndef g (x : X) : Int := match x with | .num n => n | _ => 0\n\ndef g.inputs : List X := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend B\n",
            constructors.join("\n")
        ),
        &format!(
            "fn f(n: i64) -> i64 {{ n + {} }}\nfn g(n: i64) -> i64 {{ n + 700 }}\n",
            sum.join(" + ")
        ),
    );
    assert!(inputs[0].len() < 20_000, "{}", inputs[0].len());
    for k in 0..20 {
        let name = format!("b{k}");
        assert!(inputs[0].iter().any(|s| s[&name]["k"] == 1600), "{name}");
        for seed in 1..=16 {
            let nested = |s: &serde_json::Value| {
                s.as_object().is_some_and(|made| {
                    made.values()
                        .any(|b| ["l", "r"].iter().any(|at| b[at][&name]["k"] == seed * 100))
                })
            };
            assert!(inputs[0].iter().any(nested), "{name} holds {}", seed * 100);
        }
    }
    assert!(
        inputs[1]
            .iter()
            .any(|x| x["cal"]["a"]["one"]["a"]["num"]["n"] == 700)
    );
}

#[test]
fn chained_recursive_types_are_drawn_in_time_and_stay_small() {
    let Some(runner) = runner() else {
        return;
    };
    let constants: Vec<String> = (1..=16).map(|k| (k * 100).to_string()).collect();
    let inputs = inputs_of(
        &runner,
        "namespace C\n\nmutual\ninductive M0 where\n  | lit (k : Int) (j : Int)\n  | back (z : M2) (k : Int)\ninductive M1 where\n  | lit (k : Int) (j : Int)\n  | c0 (a : M0) (l : List M0) (o : Option M0)\n  | back (z : M2) (k : Int)\ninductive M2 where\n  | lit (k : Int) (j : Int)\n  | c0 (a : M0) (l : List M0) (o : Option M0)\n  | c1 (a : M1) (l : List M1) (o : Option M1)\nend\n\ninductive H0 where\n  | lit (k : Int)\n  | add (l r : H0)\n\ninductive H1 where\n  | w (l : List H0) (a : H0) (o : Option H0)\n  | seq (x y : H1)\n\ninductive H2 where\n  | w (l : List H1) (a : H1) (o : Option H1)\n  | seq (x y : H2)\n\n/-- code: m.rs f -/\ndef f (_ : M2) : Int := 0\n\ndef f.inputs : List M2 := []\n\n/-- code: m.rs g -/\ndef g (_ : H2) : Int := 0\n\ndef g.inputs : List H2 := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend C\n",
        &format!(
            "fn f(a: i64) -> i64 {{ a + {0} }}\nfn g(a: i64) -> i64 {{ a + {0} }}\n",
            constants.join(" + ")
        ),
    );
    for drawn in &inputs {
        assert!(drawn.len() < 60_000, "{}", drawn.len());
    }
    assert!(inputs[0].iter().any(|m| m["c1"]["a"]["lit"]["k"] == 1600));
    assert!(
        inputs[1]
            .iter()
            .any(|h| h["w"]["a"]["w"]["a"]["lit"]["k"] == 1600)
    );
}

#[test]
fn a_constant_meets_each_constructor_and_bounds_in_order() {
    let Some(runner) = runner() else {
        return;
    };
    let constants: Vec<i64> = (1..=16).map(|k| k * 100).collect();
    let sum: Vec<String> = constants.iter().map(ToString::to_string).collect();
    let sum = sum.join(" + ");
    let inputs = inputs_of(
        &runner,
        "namespace K\n\ninductive Kind where\n  | a\n  | b\n  | c\n\ninductive Shape where\n  | dot\n  | box (w h : Int)\n  | tag (n : Int)\n\nstructure Q where\n  kind : Kind\n  shape : Shape\n  x : Int\n  r : Option Int\n\nstructure Req where\n  r : Int × Int\n  x : Int\n\nstructure Flat where\n  a : Int\n  b : Int\n  x : Int\n\n/-- code: m.rs f -/\ndef f (_ : Q) : Int := 0\n\ndef f.inputs : List Q := []\n\n/-- code: m.rs g -/\ndef g (_ : Req) : Int := 0\n\ndef g.inputs : List Req := []\n\n/-- code: m.rs h -/\ndef h (_ : Flat) : Int := 0\n\ndef h.inputs : List Flat := []\n\n/-- code: m.rs k -/\ndef k (_ : Int × Int × Int) : Int := 0\n\ndef k.inputs : List (Int × Int × Int) := []\n\ninductive Op where\n  | add\n  | sub\n  | mul\n  | div\n  | mod\n\ninductive Figure where\n  | dot\n  | box (k : Op) (w : Int)\n  | tag (n : Int)\n\nstructure R where\n  s : Figure\n  o : Option Op\n  x : Int\n\n/-- code: m.rs r -/\ndef r (_ : R) : Int := 0\n\ndef r.inputs : List R := []\n\ninductive Tree where\n  | tip\n  | node (l r : Tree) (k j : Int) (op : Op)\n\n/-- code: m.rs t -/\ndef t (_ : Tree) : Int := 0\n\ndef t.inputs : List Tree := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend K\n",
        &format!(
            "fn f(a: i64) -> i64 {{ a + {sum} }}\nfn g(a: i64) -> i64 {{ a + {sum} }}\nfn h(a: i64) -> i64 {{ a + {sum} }}\nfn k(a: i64) -> i64 {{ a + {sum} }}\nfn t(a: i64) -> i64 {{ a + {sum} }}\nfn r(a: i64) -> i64 {{ a + {sum} }}\n"
        ),
    );
    let [_, _, _, _, holders, trees] = &inputs[..] else {
        panic!("six functions are evaluated");
    };
    for constant in constants {
        let holds = |test: &dyn Fn(&serde_json::Value) -> bool| {
            inputs[0].iter().any(|q| q["x"] == constant && test(q))
        };
        for kind in ["a", "b", "c"] {
            assert!(holds(&|q| q["kind"] == kind), "{constant} {kind}");
        }
        for shape in ["box", "tag"] {
            assert!(
                holds(&|q| q["shape"][shape].is_object()),
                "{constant} {shape}"
            );
        }
        assert!(holds(&|q| q["shape"] == "dot"), "{constant} dot");
        assert!(holds(&|q| q["r"] == 0), "{constant} some 0");
        for sign in [-1, 0, 1] {
            let beside = |t: &serde_json::Value| {
                t["node"]["k"] == constant && t["node"]["j"].as_i64().map(i64::signum) == Some(sign)
            };
            assert!(
                trees.iter().any(beside),
                "{constant} in a tree next to {sign}"
            );
        }
        for op in ["add", "sub", "mul", "div", "mod"] {
            let beside =
                |t: &serde_json::Value| t["node"]["k"] == constant && t["node"]["op"] == op;
            assert!(
                trees.iter().any(beside),
                "{constant} in a tree next to {op}"
            );
            let holds = |test: &dyn Fn(&serde_json::Value) -> bool| {
                holders.iter().any(|r| r["x"] == constant && test(r))
            };
            assert!(
                holds(&|r| r["s"]["box"]["k"] == op),
                "{constant} next to a box of {op}"
            );
            assert!(holds(&|r| r["o"] == op), "{constant} next to some {op}");
            assert!(
                holds(&|r| r["s"]["tag"]["n"] == 0),
                "{constant} next to tag 0"
            );
        }
        for drawn in &inputs[1..4] {
            let ordered = drawn
                .iter()
                .map(leaves)
                .any(|q| q[2] == constant && q[0] < q[1]);
            assert!(ordered, "{constant}");
        }
    }
}

#[test]
fn an_evaluator_with_a_power_and_types_behind_a_structure_end_in_time() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace V\n\ninductive E where\n  | num (n : Nat)\n  | add (a b : E)\n  | pow (b : E) (n : Nat)\n\n/-- code: m.rs eval -/\ndef eval : E → Nat\n  | .num n => n\n  | .add a b => eval a + eval b\n  | .pow b n => eval b ^ n % 1000003\n\ndef eval.inputs : List E := []\n\ninductive Ex where\n  | lit (k : Int)\n  | add (l r : Ex)\n\nstructure Args where\n  es : List Ex\n  k : Int\n\ninductive Stmt where\n  | call (a : Args)\n  | seq (x y : Stmt)\n\nstructure Body where\n  ss : List Stmt\n  k : Int\n\ninductive Module where\n  | fn (b : Body)\n  | both (x y : Module)\n\n/-- code: m.rs g -/\ndef g (_ : Module) : Int := 0\n\ndef g.inputs : List Module := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend V\n",
        "fn eval(n: u64) -> u64 { n + 7 }\nfn g(n: i64) -> i64 { n + 700 }\n",
    );
    assert!(inputs[0].iter().any(|e| e["pow"]["n"] == 7));
    let printed = serde_json::to_string(&inputs[1]).expect("it prints");
    assert!(printed.len() < 10_000_000, "{}", printed.len());
}

#[test]
fn a_constant_in_a_tree_meets_each_sign_and_a_wide_sum_meets_each_operand() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace W\n\ninductive E where\n  | num (n : Int)\n  | var (s : String)\n  | bool (b : Bool)\n  | div (l r : E)\n\n/-- code: m.rs eval -/\ndef eval (_ : E) : Int := 0\n\ndef eval.inputs : List E := []\n\ninductive Reg where\n  | a\n  | b\n  | c\n  | d\n  | e\n\ninductive Instr where\n  | push (r : Reg)\n  | pop (r : Reg)\n  | mov (r s : Reg)\n  | inc (r : Reg) (n : Int)\n  | jmp (n : Int)\n\nstructure Q where\n  s : Instr\n  x : Int\n\n/-- code: m.rs run -/\ndef run (_ : Q) : Int := 0\n\ndef run.inputs : List Q := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend W\n",
        "fn eval(n: i64) -> i64 { n + 100 + 300 + 5000 }\nfn run(n: i64) -> i64 { n + 100 + 300 + 5000 }\n",
    );
    for constant in [100, 300, 5000, -100, 5001] {
        for sign in [-1, 0, 1] {
            let apart = |e: &serde_json::Value| {
                let (l, r) = (&e["div"]["l"]["num"]["n"], &e["div"]["r"]["num"]["n"]);
                *l == constant && r != l && r.as_i64().map(i64::signum) == Some(sign)
            };
            assert!(inputs[0].iter().any(apart), "{constant} over {sign}");
        }
        for (made, field) in [
            ("push", "r"),
            ("pop", "r"),
            ("mov", "r"),
            ("mov", "s"),
            ("inc", "r"),
        ] {
            for reg in ["a", "b", "c", "d", "e"] {
                let beside =
                    |q: &serde_json::Value| q["x"] == constant && q["s"][made][field] == reg;
                assert!(
                    inputs[1].iter().any(beside),
                    "{constant} next to {made} {reg}"
                );
            }
        }
    }
}

#[test]
fn a_constant_in_a_large_tree_meets_the_default_of_each_leaf() {
    let Some(runner) = runner() else {
        return;
    };
    let (constants, sum) = sixteen_constants();
    let inputs = inputs_of(
        &runner,
        "namespace L\n\ninductive E where\n  | var (s : String)\n  | num (n : Int)\n  | add (l r : E)\n  | sub (l r : E)\n  | mul (l r : E)\n  | div (l r : E)\n  | lt (l r : E)\n  | letE (s : String) (v b : E)\n  | ite (c t e : E)\n\n/-- code: m.rs eval -/\ndef eval (_ : E) : Int := 0\n\ndef eval.inputs : List E := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend L\n",
        &format!("fn eval(n: i64) -> i64 {{ n + {sum} }}\n"),
    );
    for constant in constants {
        for sibling in [
            serde_json::json!({"num": {"n": 0}}),
            serde_json::json!({"var": {"s": ""}}),
        ] {
            let beside = |e: &serde_json::Value| {
                e.as_object().is_some_and(|e| {
                    e.values()
                        .any(|made| made["l"]["num"]["n"] == constant && made["r"] == sibling)
                })
            };
            assert!(inputs[0].iter().any(beside), "{constant} next to {sibling}");
        }
    }
}

fn sixteen_constants() -> (Vec<i64>, String) {
    let constants: Vec<i64> = (1..=16).map(|k| 100 * k).collect();
    let shown: Vec<String> = constants.iter().map(i64::to_string).collect();
    (constants, shown.join(" + "))
}

#[test]
fn a_constant_meets_each_relation_of_the_two_fields_beside_it() {
    let Some(runner) = runner() else {
        return;
    };
    let (constants, sum) = sixteen_constants();
    let names = ["s", "q5", "q6", "q7", "ps", "r", "far"];
    let code = names
        .map(|name| format!("fn {name}(n: i64) -> i64 {{ n + {sum} }}\n"))
        .concat();
    let enums: String = (5..=7)
        .map(|k| {
            let made: Vec<String> = (0..k).map(|c| format!("  | c{c}\n")).collect();
            format!(
                "inductive Op{k} where\n{}\nstructure Q{k} where\n  x : Int\n  y : Int\n  z : Int\n  op : Op{k}\n\n",
                made.concat()
            )
        })
        .collect::<Vec<_>>()
        .concat();
    let types = ["S", "Q5", "Q6", "Q7", "List P", "R", "Far"];
    let functions: String = names
        .iter()
        .zip(types)
        .map(|(name, of)| {
            format!(
                "/-- code: m.rs {name} -/\ndef {name} (_ : {of}) : Int := 0\n\ndef {name}.inputs : List ({of}) := []\n\n"
            )
        })
        .collect::<Vec<_>>()
        .concat();
    let inputs = inputs_of(
        &runner,
        &format!(
            "namespace W\n\ninductive E where\n  | num (n : Int)\n  | neg (e : E)\n  | add (l r : E)\n\nstructure S where\n  x : Int\n  a : E\n  b : E\n  c : E\n\n{enums}structure P where\n  x : Int\n  y : Int\n  z : Int\n\nstructure R where\n  x : Int\n  lo : Option P\n  hi : Option P\n\nstructure Far where\n  lo : Option Bool\n  x : Int\n  k : Bool\n  j : Bool\n  hi : Option Bool\n\n{functions}def one : Prop := (0 : Nat) = 0\n\nend W\n"
        ),
        &code,
    );
    let mut missing = Vec::new();
    let zero = |v: &serde_json::Value| {
        v.is_null() || *v == 0 || *v == serde_json::json!({ "num": { "n": 0 } })
    };
    for constant in &constants {
        for (name, drawn, fields) in [
            ("s", &inputs[0], vec!["a", "b", "c"]),
            ("q5", &inputs[1], vec!["y", "z"]),
            ("q6", &inputs[2], vec!["y", "z"]),
            ("q7", &inputs[3], vec!["y", "z"]),
            ("ps", &inputs[4], vec!["y", "z"]),
            ("r", &inputs[5], vec!["lo", "hi"]),
            ("far", &inputs[6], vec!["lo", "hi"]),
        ] {
            let found: Vec<&serde_json::Value> = drawn
                .iter()
                .map(|v| if name == "ps" { &v[0] } else { v })
                .filter(|v| v["x"] == *constant)
                .collect();
            for one in &fields {
                for other in fields.iter().filter(|other| *other != one) {
                    if !found.iter().any(|v| v[one] != v[other]) {
                        missing.push(format!("{name} {constant}: {one} != {other}"));
                    }
                    if matches!(name, "r" | "far")
                        && !found.iter().any(|v| !zero(&v[one]) && zero(&v[other]))
                    {
                        missing.push(format!("{name} {constant}: {one} alone"));
                    }
                }
            }
        }
    }
    assert!(
        missing.is_empty(),
        "{} missing, {:#?}",
        missing.len(),
        &missing[..missing.len().min(12)]
    );
}

#[test]
fn a_constant_in_a_recursive_type_meets_each_shape_beside_it() {
    let Some(runner) = runner() else {
        return;
    };
    let (constants, sum) = sixteen_constants();
    let code = ["a", "t", "o", "l", "r", "p"]
        .map(|name| format!("fn {name}(n: i64) -> i64 {{ n + {sum} }}\n"))
        .concat();
    let inputs = inputs_of(
        &runner,
        "namespace M\n\nmutual\ninductive A where\n  | stop\n  | mk (x : Int) (b : B)\ninductive B where\n  | b1\n  | b2\n  | b3\n  | b4\n  | b5\n  | b6\n  | more (a : A)\nend\n\ninductive T where\n  | t1\n  | t2\n  | t3\n  | t4\n  | t5\n  | t6\n  | node (x : Int) (cs : List T)\n\ninductive O where\n  | k1\n  | k2\n  | k3\n  | k4\n  | k5\n  | opt (o : Option O) (x : Int)\n\ninductive L where\n  | num (n : Int)\n  | lim (x : Int) (lo hi : L)\n\ninductive P where\n  | p1\n  | p2\n  | both (x : Int) (lo hi : List P)\n\nabbrev OI := Option Int\n\nstructure R where\n  x : Int\n  lo : OI\n  hi : OI\n\n/-- code: m.rs a -/\ndef a (_ : A) : Int := 0\n\ndef a.inputs : List A := []\n\n/-- code: m.rs t -/\ndef t (_ : T) : Int := 0\n\ndef t.inputs : List T := []\n\n/-- code: m.rs o -/\ndef o (_ : O) : Int := 0\n\ndef o.inputs : List O := []\n\n/-- code: m.rs l -/\ndef l (_ : L) : Int := 0\n\ndef l.inputs : List L := []\n\n/-- code: m.rs r -/\ndef r (_ : R) : Int := 0\n\ndef r.inputs : List R := []\n\n/-- code: m.rs p -/\ndef p (_ : P) : Int := 0\n\ndef p.inputs : List P := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend M\n",
        &code,
    );
    let [mutual, listed, optional, twice, pairs, lists] = &inputs[..] else {
        panic!("six functions are evaluated");
    };
    let mut missing = Vec::new();
    for constant in constants {
        let mut expect = |inputs: &[serde_json::Value], shape: serde_json::Value| {
            if !inputs.contains(&shape) {
                missing.push(shape.to_string());
            }
        };
        for k in 1..=6 {
            expect(
                mutual,
                serde_json::json!({"mk": {"x": constant, "b": format!("b{k}")}}),
            );
            expect(
                listed,
                serde_json::json!({"node": {"x": constant, "cs": [format!("t{k}")]}}),
            );
        }
        for k in 1..=5 {
            expect(
                optional,
                serde_json::json!({"opt": {"o": format!("k{k}"), "x": constant}}),
            );
        }
        let mut differs = |met: bool, what: &str| {
            if !met {
                missing.push(format!("{constant} {what}"));
            }
        };
        let lims = || twice.iter().map(|l| &l["lim"]).filter(|l| l.is_object());
        differs(
            lims().any(|l| l["x"] == constant && l["lo"] != l["hi"]),
            "in x next to unequal subtrees",
        );
        differs(
            lists
                .iter()
                .map(|p| &p["both"])
                .any(|p| p["x"] == constant && p["lo"] != p["hi"]),
            "in x next to unequal lists",
        );
        for (one, other) in [("lo", "hi"), ("hi", "lo")] {
            differs(
                lims().any(|l| l[one]["num"]["n"] == constant && l[other]["num"]["n"] == -1),
                &format!("in {one} next to -1"),
            );
            differs(
                pairs
                    .iter()
                    .any(|r| r["x"] == constant && r[one].is_null() && !r[other].is_null()),
                &format!("next to only {other}"),
            );
        }
    }
    assert!(
        missing.is_empty(),
        "{} missing, {:#?}",
        missing.len(),
        &missing[..missing.len().min(12)]
    );
}

#[test]
fn a_constant_meets_a_numeric_parameter_each_recursive_constructor_and_unequal_options() {
    let Some(runner) = runner() else {
        return;
    };
    let (constants, sum) = sixteen_constants();
    let code = ["vec", "q", "r"]
        .map(|name| format!("fn {name}(n: i64) -> i64 {{ n + {sum} }}\n"))
        .concat();
    let evaluated = evaluated_of(
        &runner,
        "namespace G\n\nstructure Vec (n : Nat) where\n  x : Int\n  y : Int\n\n/-- code: m.rs vec -/\ndef vec (_ : Vec 2) : Int := 0\n\ndef vec.inputs : List (Vec 2) := []\n\ninductive E where\n  | num (n : Int)\n  | neg (e : E)\n  | add (l r : E)\n\nstructure Q where\n  e : E\n  x : Int\n\n/-- code: m.rs q -/\ndef q (_ : Q) : Int := 0\n\ndef q.inputs : List Q := []\n\nstructure R where\n  lo : Option Int\n  hi : Option Int\n  x : Int\n\n/-- code: m.rs r -/\ndef r (_ : R) : Int := 0\n\ndef r.inputs : List R := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend G\n",
        &code,
    );
    let [vec, q, r] = &evaluated[..] else {
        panic!("three functions are evaluated");
    };
    assert_eq!(vec.unseeded, Vec::<String>::new());
    let mut missing = Vec::new();
    for constant in constants.iter().flat_map(|c| [*c, c - 1, c + 1, -c]) {
        let mut expect = |met: bool, what: &str| {
            if !met {
                missing.push(format!("{constant} {what}"));
            }
        };
        for sign in [-1, 0, 1] {
            let signed = |v: &serde_json::Value| v.as_i64().map(i64::signum) == Some(sign);
            expect(
                vec.inputs
                    .iter()
                    .any(|v| v["x"] == constant && signed(&v["y"])),
                &format!("in x of Vec next to {sign}"),
            );
        }
        for made in ["num", "neg", "add"] {
            expect(
                q.inputs
                    .iter()
                    .any(|q| q["x"] == constant && q["e"][made].is_object()),
                &format!("next to {made}"),
            );
        }
        let mut options = |lo: bool, hi: bool| {
            expect(
                r.inputs.iter().any(|r| {
                    r["x"] == constant && r["lo"].is_null() == lo && r["hi"].is_null() == hi
                }),
                &format!("next to lo none {lo}, hi none {hi}"),
            );
        };
        options(true, true);
        options(true, false);
        options(false, true);
        options(false, false);
    }
    assert!(
        missing.is_empty(),
        "{} missing, {:#?}",
        missing.len(),
        &missing[..missing.len().min(8)]
    );
}

#[test]
fn a_constant_in_a_heavy_tree_meets_a_negative_number_near_it() {
    let Some(runner) = runner() else {
        return;
    };
    let (constants, sum) = sixteen_constants();
    let inputs = inputs_of(
        &runner,
        "namespace L\n\ninductive E where\n  | var (s : String)\n  | num (n : Int)\n  | bool (b : Bool)\n  | add (l r : E)\n  | sub (l r : E)\n  | mul (l r : E)\n  | div (l r : E)\n  | lt (l r : E)\n  | letE (s : String) (v b : E)\n  | ite (c t e : E)\n\n/-- code: m.rs eval -/\ndef eval (_ : E) : Int := 0\n\ndef eval.inputs : List E := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend L\n",
        &format!("fn eval(n: i64) -> i64 {{ n + {sum} }}\n"),
    );
    let near = |value: &serde_json::Value, constant: i64| {
        value
            .as_i64()
            .is_some_and(|n| (n.abs() - constant).abs() <= 1)
    };
    let missing: Vec<i64> = constants
        .into_iter()
        .filter(|constant| {
            !inputs[0].iter().any(|e| {
                e.as_object().is_some_and(|e| {
                    e.values().any(|made| {
                        let (l, r) = (&made["l"]["num"]["n"], &made["r"]["num"]["n"]);
                        near(l, *constant) && r.as_i64().is_some_and(|r| (-2..0).contains(&r))
                    })
                })
            })
        })
        .collect();
    assert!(missing.is_empty(), "{missing:?}");
    assert!(inputs[0].len() < 12_000, "{}", inputs[0].len());
}

#[test]
fn a_type_that_holds_large_types_keeps_each_pair_and_its_random_draws() {
    let Some(runner) = runner() else {
        return;
    };
    let (constants, sum) = sixteen_constants();
    let colors: Vec<String> = (0..24).map(|k| format!("  | c{k}\n")).collect();
    let inputs = inputs_of(
        &runner,
        &format!(
            "namespace K\n\ninductive E where\n  | var (s : String)\n  | num (n : Int)\n  | add (l r : E)\n  | mul (l r : E)\n  | neg (e : E)\n\ninductive S where\n  | e (e : E)\n  | seq (a b : S)\n\ninductive Q where\n  | s (s : S)\n  | par (a b : Q)\n  | n (k : Int)\n\n/-- code: m.rs q -/\ndef q (_ : Q) : Int := 0\n\ndef q.inputs : List Q := []\n\ninductive Color where\n{}\nstructure I where\n  c : Color\n  w : Int\n  x : Int\n  y : Int\n  z : Int\n\ninductive P where\n  | done\n  | step (i : I) (rest : P)\n\n/-- code: m.rs p -/\ndef p (_ : P) : Int := 0\n\ndef p.inputs : List P := []\n\ninductive T where\n  | l (n : Int)\n  | n (a b : T)\n\ninductive R where\n  | t (ts : List T)\n  | r (a b : R)\n\nstructure G where\n  rs : List R\n  m : Int\n\n/-- code: m.rs g -/\ndef g (_ : G) : Int := 0\n\ndef g.inputs : List G := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend K\n",
            colors.concat()
        ),
        &format!(
            "fn q(n: i64) -> i64 {{ n + {sum} }}\nfn p(n: i64) -> i64 {{ n + 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8 + 100 }}\nfn g(n: i64) -> i64 {{ n + {sum} }}\n"
        ),
    );
    let mut missing = Vec::new();
    for constant in constants.iter().flat_map(|c| [c - 1, *c, c + 1]) {
        for (a, b) in [(constant, -1), (-1, constant)] {
            let pair = serde_json::json!({"par": {"a": {"n": {"k": a}}, "b": {"n": {"k": b}}}});
            if !inputs[0].contains(&pair) {
                missing.push(pair.to_string());
            }
        }
    }
    assert!(
        missing.is_empty(),
        "{} missing, {missing:#?}",
        missing.len()
    );
    for near in [1, 3, 4, -99, -101] {
        let held = |w: i64| serde_json::json!({"c": "c20", "w": w, "x": -1, "y": -1, "z": -1});
        let step = serde_json::json!({
            "step": {"i": held(-1), "rest": {"step": {"i": held(near), "rest": "done"}}}
        });
        assert!(inputs[1].contains(&step), "{step}");
    }
    assert!(inputs[2].contains(&serde_json::json!({"m": -6, "rs": []})));
}

#[test]
fn the_later_passes_reach_recursive_fields_parameters_and_a_long_list_of_inputs() {
    let Some(runner) = runner() else {
        return;
    };
    let (constants, sum) = sixteen_constants();
    let names = ["s", "o", "v", "b"];
    let code = names
        .map(|name| format!("fn {name}(n: i64) -> i64 {{ n + {sum} }}\n"))
        .concat();
    let inputs = inputs_of(
        &runner,
        "namespace N\n\ninductive E where\n  | num (n : Int)\n  | neg (e : E)\n  | add (l r : E)\n\nstructure S where\n  a : E\n  b : E\n\nstructure O where\n  e : E\n  lo : Option Int\n  hi : Option Int\n\ninductive Env (α : Type) where\n  | nil\n  | bind (k : Int) (v : α) (rest : Env α)\n\n/-- code: m.rs s -/\ndef s (_ : S) : Int := 0\n\ndef s.inputs : List S := []\n\n/-- code: m.rs o -/\ndef o (_ : O) : Int := 0\n\ndef o.inputs : List O := []\n\n/-- code: m.rs v -/\ndef v (_ : Env E) : Int := 0\n\ndef v.inputs : List (Env E) := []\n\n/-- code: m.rs b -/\ndef b (_ : Int × Int × Int) : Int := 0\n\ndef b.inputs : List (Int × Int × Int) := (List.range 61000).map fun k => (Int.ofNat k, 5, 5)\n\ndef one : Prop := (0 : Nat) = 0\n\nend N\n",
        &code,
    );
    let [s, o, v, b] = &inputs[..] else {
        panic!("four functions are evaluated");
    };
    let mut missing = Vec::new();
    for constant in constants {
        for made in ["neg", "add"] {
            for (one, other) in [("a", "b"), ("b", "a")] {
                if !s
                    .iter()
                    .any(|s| s[one]["num"]["n"] == constant && s[other][made].is_object())
                {
                    missing.push(format!("{constant} in {one} next to {made}"));
                }
            }
            if !v
                .iter()
                .any(|v| v["bind"]["k"] == constant && v["bind"]["v"][made].is_object())
            {
                missing.push(format!("{constant} in a list of {made}"));
            }
        }
        for (one, other) in [("lo", "hi"), ("hi", "lo")] {
            if !o
                .iter()
                .any(|o| o["e"]["num"]["n"] == constant && o[one].is_null() && !o[other].is_null())
            {
                missing.push(format!("{constant} in e next to only {other}"));
            }
        }
        if !b.contains(&serde_json::json!([constant, [1, 1]])) {
            missing.push(format!("{constant} after a long list"));
        }
    }
    assert!(
        missing.is_empty(),
        "{} missing, {missing:#?}",
        missing.len()
    );
}

#[test]
fn the_inputs_that_valid_refuses_are_counted_with_a_constant_of_the_code() {
    let Some(runner) = runner() else {
        return;
    };
    let evaluated = evaluated_of(
        &runner,
        "namespace V\n\n/-- code: m.rs double -/\ndef double (n : Int) : Int := 2 * n\n\ndef double.valid (n : Int) : Prop := 0 ≤ n ∧ n ≤ 10\n\ninstance (n : Int) : Decidable (double.valid n) := by unfold double.valid; infer_instance\n\ndef double.inputs : List Int := [1]\n\nstructure P where\n  name : String\n  size : Nat\n\n/-- code: m.rs held -/\ndef held (p : P) : Nat := p.size\n\ndef held.valid (p : P) : Bool := p.size < 3\n\ndef held.inputs : List P := []\n\n/-- code: m.rs every -/\ndef every (n : Int) : Int := n\n\ndef every.valid (n : Int) : Bool := n = n\n\ndef every.inputs : List Int := []\n\n/-- code: m.rs free -/\ndef free (n : Int) : Int := n\n\ndef free.inputs : List Int := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend V\n",
        "fn double(n: i64) -> i64 { if n == 500 { 0 } else { 2 * n } }\nfn held(p: P) -> u64 { if p.size == 90 { 70 } else { p.size } }\nfn every(n: i64) -> i64 { n }\nfn free(n: i64) -> i64 { n }\n",
    );
    let [double, held, every, free] = &evaluated[..] else {
        panic!("four functions are evaluated");
    };
    let refused = double.refused.as_ref().expect("double refuses some");
    assert_eq!(refused.example, 500);
    assert!(refused.count > 0 && refused.count < refused.drawn);
    assert_eq!(refused.drawn - refused.count, double.inputs.len());
    let refused = held.refused.as_ref().expect("held refuses some");
    assert_eq!(refused.example["size"], 90);
    assert_eq!(every.refused, None);
    assert_eq!(free.refused, None);
}

#[test]
fn a_refused_example_holds_each_kind_of_constant_and_few_empty_parts() {
    let Some(runner) = runner() else {
        return;
    };
    let evaluated = evaluated_of(
        &runner,
        "namespace V\n\n/-- code: m.rs neg -/\ndef neg (_ : Int) : Int := 0\n\ndef neg.valid (n : Int) : Bool := 0 ≤ n\n\ndef neg.inputs : List (Int) := []\n\n/-- code: m.rs word -/\ndef word (_ : String) : Int := 0\n\ndef word.valid (n : String) : Bool := n.length < 3 && n != \"\"\n\ndef word.inputs : List (String) := []\n\n/-- code: m.rs part -/\ndef part (_ : Float) : Int := 0\n\ndef part.valid (n : Float) : Bool := n < 3.0\n\ndef part.inputs : List (Float) := []\n\n/-- code: m.rs wide -/\ndef wide (_ : UInt64) : Int := 0\n\ndef wide.valid (n : UInt64) : Bool := n < 10\n\ndef wide.inputs : List (UInt64) := []\n\n/-- code: m.rs pair -/\ndef pair (_ : Int × Int) : Int := 0\n\ndef pair.valid (n : Int × Int) : Bool := n.1 < 10 && n.2 != 0\n\ndef pair.inputs : List (Int × Int) := []\n\n/-- code: m.rs bare -/\ndef bare (_ : Int × Int) : Int := 0\n\ndef bare.valid (n : Int × Int) : Bool := n.2 != 0 && n.1 < 1\n\ndef bare.inputs : List (Int × Int) := []\n\n/-- code: m.rs scale -/\ndef scale (_ : Float) : Int := 0\n\ndef scale.valid (n : Float) : Bool := n < 50.0\n\ndef scale.inputs : List Float := []\n\n/-- code: m.rs both -/\ndef both (_ : Float × Float) : Int := 0\n\ndef both.valid (n : Float × Float) : Bool := n.2 != 0 && n.1 < 1\n\ndef both.inputs : List (Float × Float) := []\n\n/-- code: m.rs unit -/\ndef unit (_ : Int) : Int := 0\n\ndef unit.valid (n : Int) : Bool := n ≤ 0\n\ndef unit.inputs : List Int := [7]\n\n/-- code: m.rs digit -/\ndef digit (_ : Char) : Int := 0\n\ndef digit.valid (c : Char) : Bool := '0' ≤ c && c ≤ '9'\n\ndef digit.inputs : List Char := ['0', 'x']\n\nstructure Fee where\n  f0 : Int\n  f1 : Int\n  f2 : Int\n  f3 : Int\n  f4 : Int\n  f5 : Int\n  f6 : Int\n  f7 : Int\n  f8 : Int\n  f9 : Int\n  f10 : Int\n  f11 : Int\n  f12 : Int\n  f13 : Int\n  status : String\n\n/-- code: m.rs fee -/\ndef fee (_ : Fee) : Int := 0\n\ndef fee.valid (x : Fee) : Bool := 0 < x.f0 && x.f0 < 50 && x.f1 < 81 && x.f2 < 112 && x.f3 < 143 && x.f4 < 174 && x.f5 < 205 && x.f6 < 236 && x.f7 < 267 && x.f8 < 298 && x.f9 < 329 && x.f10 < 360 && x.f11 < 391 && x.f12 < 422 && x.f13 < 453 && x.status.length ≤ 2\n\ndef fee.inputs : List Fee := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend V\n",
        "fn neg(n: i64) -> i64 { if n == -500 { 1 } else { 0 } }\nfn word(n: &str) -> i64 { if n == \"admin\" { 1 } else { 0 } }\nfn part(n: f64) -> i64 { if n == 7.25 { 1.0 } else { 0.0 } }\nfn wide(n: u64) -> i64 { if n == 500 { 1 } else { 0 } }\nfn pair(n: (i64, i64)) -> i64 { if n.0 == 500 { 1 } else { 0 } }\nfn bare(n: (i64, i64)) -> i64 { n.0 }\nfn scale(n: f64) -> i64 { if n > 100 { 1 } else { 0 } }\nfn both(n: (f64, f64)) -> i64 { n.0 }\nfn digit(n: char) -> i64 { 0 }\nfn fee(n: Fee) -> i64 { if n.status == \"express\" { 1 } else { 0 } }\nfn unit(n: i64) -> i64 { if n == 1 { 1 } else { 0 } }\n",
    );
    let examples: Vec<&serde_json::Value> = evaluated
        .iter()
        .map(|evaluated| {
            &evaluated
                .refused
                .as_ref()
                .expect("some are refused")
                .example
        })
        .collect();
    let wanted = [
        serde_json::json!(-500),
        serde_json::json!("admin"),
        serde_json::json!(7.25),
        serde_json::json!("500"),
        serde_json::json!([500, 1]),
    ];
    for (example, wanted) in examples.iter().zip(&wanted) {
        assert_eq!(*example, wanted, "{examples:?}");
    }
    for pair in [5, 7] {
        let parts = examples[pair].as_array().expect("a pair");
        assert!(
            parts.iter().all(|part| part.as_f64() != Some(0.0)),
            "{examples:?}"
        );
    }
    assert_eq!(examples[6].as_f64(), Some(100.0), "{examples:?}");
    assert_eq!(*examples[8], 1, "{examples:?}");
    assert_eq!(*examples[9], "x", "{examples:?}");
    assert_eq!(examples[10]["status"], "express", "{examples:?}");
}

#[test]
fn a_long_chain_of_types_gets_the_constants_and_stays_small() {
    let Some(runner) = runner() else {
        return;
    };
    let chain = |name: &str, held: &str, length: usize| -> String {
        (1..length)
            .map(|k| {
                format!(
                    "inductive {name}{k} where\n  | t (k : Int)\n  | o (a : Option {name}{0}) (b : {1})\n\n",
                    k - 1,
                    held.replace('_', &format!("{name}{}", k - 1))
                )
            })
            .collect::<Vec<_>>()
            .concat()
    };
    let evaluated = evaluated_of(
        &runner,
        &format!(
            "namespace H\n\nstructure C0 where\n  k : Int\n\nstructure D0 where\n  k : Int\n\n{}{}/-- code: m.rs f -/\ndef f (_ : C9) : Int := 0\n\ndef f.inputs : List C9 := []\n\n/-- code: m.rs g -/\ndef g (_ : D5) : Int := 0\n\ndef g.inputs : List D5 := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend H\n",
            chain("C", "_", 10),
            chain("D", "List _", 6)
        ),
        "fn f(n: i64) -> i64 { n + 700 }\nfn g(n: i64) -> i64 { n + 700 }\n",
    );
    for function in &evaluated {
        assert_eq!(function.unseeded, Vec::<String>::new());
        assert!(function.inputs.iter().any(|c| c["t"]["k"] == 700));
        assert!(
            function
                .inputs
                .iter()
                .any(|c| c["o"]["a"]["o"]["a"]["t"]["k"] == 700)
        );
        let size = serde_json::Value::from(function.inputs.clone())
            .to_string()
            .len();
        assert!(size < 60_000_000, "{size}");
    }
}

#[test]
fn a_type_lean_derives_no_json_for_is_refused_by_name() {
    let Some(runner) = runner() else {
        return;
    };
    for field in ["go : Nat → Nat", "n : Nat\n  small : n < 5"] {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let path = dir.path().join("H.lean");
        fs::write(
            &path,
            format!("namespace H\n\nstructure Small where\n  {field}\n\n/-- code: h.rs f -/\ndef f (_ : Small) : Nat := 0\n\ndef f.inputs : List Small := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend H\n"),
        )
        .expect("the spec is written");
        let spec =
            LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
        let result = runner.verify(&spec.evaluation(&["H.f"]), Some(Duration::from_mins(1)));
        let said = format!("{:?}", result.errors);
        assert!(!result.success);
        assert!(
            said.contains("formal cannot compare H.f: Lean derives no JSON for H.Small"),
            "{said}"
        );
    }
}

#[test]
fn code_that_mixes_32_and_64_bit_floats_gets_the_neighbours_of_both() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace X\n\n/-- code: m.rs both -/\ndef both (x : Float) : Bool := x < 0.1\n\ndef both.inputs : List Float := []\n\n/-- code: m.rs big -/\ndef big (x : Float) : Bool := x > 16777216\n\ndef big.inputs : List Float := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend X\n",
        "fn both(x: f64) -> f64 { if x < 0.1 { 1.0 } else { f64::from(2.0f32) } }\nfn big(x: f32) -> bool { x > 16777216 as f32 }\n",
    );
    let [both, big] = &inputs[..] else {
        panic!("two functions are evaluated");
    };
    let floats = |inputs: &[serde_json::Value]| -> Vec<f64> {
        inputs
            .iter()
            .map(|x| x.as_f64().expect("a float"))
            .collect()
    };
    for x in [
        0.1_f64.next_down(),
        0.1,
        0.1_f64.next_up(),
        f64::from(0.1_f32),
    ] {
        assert!(floats(both).contains(&x), "{x}");
    }
    assert!(floats(big).contains(&16_777_216.0));
    assert!(
        floats(big)
            .iter()
            .all(|x| x.to_bits().trailing_zeros() >= 29)
    );
}

#[test]
fn a_function_on_the_types_of_the_spec_gets_inputs() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Own.lean");
    fs::write(
        &path,
        "namespace Own\n\ninductive Shape where\n  | dot\n  | box (w h : Int)\n  | tag : Nat → Shape\n  deriving Repr\n\nstructure Point where\n  x : Int\n  shape : Shape\n\ninductive Tree where\n  | leaf\n  | node (l : Tree) (n : Nat) (r : Tree)\n\nstructure Made where\n  f : Nat → Nat\n\n/-- code: own.py near -/\ndef near (p : Point × List Point) : Int := p.1.x\n\ndef near.valid (p : Point × List Point) : Bool := p.1.x < 2 ^ 40\n\ndef near.inputs : List (Point × List Point) := [(⟨7, .tag 3⟩, [])]\n\n/-- code: own.py grow -/\ndef grow (n : Nat) : Tree := .node .leaf n .leaf\n\ndef grow.inputs : List Nat := [4]\n\n/-- code: own.py size -/\ndef size : Tree → Nat\n  | .leaf => 0\n  | .node l _ r => size l + 1 + size r\n\ndef size.inputs : List Tree := []\n\ndef made (m : Made) : Nat := m.f 0\n\ndef near_zero : Prop := (0 : Nat) = 0\n\nend Own\n",
    )
    .expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let functions = ["Own.near", "Own.grow", "Own.size"];
    let result = runner.verify(&spec.evaluation(&functions), Some(Duration::from_mins(2)));
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let compared: Vec<_> = spec.compared.iter().collect();
    let evaluated = read_evaluation(&compared, &printed).expect("Lean printed the answers");
    let [near, grow, size] = &evaluated[..] else {
        panic!("three functions are evaluated");
    };
    assert_eq!(
        near.inputs[0],
        serde_json::json!([{ "x": 7, "shape": { "tag": 3 } }, []])
    );
    let shapes: Vec<&serde_json::Value> =
        near.inputs.iter().map(|input| &input[0]["shape"]).collect();
    assert!(shapes.contains(&&serde_json::json!("dot")));
    assert!(shapes.contains(&&serde_json::json!({ "box": { "w": 0, "h": 1 } })));
    assert!(near.answers.contains(&serde_json::json!((1_i64 << 40) - 1)));
    assert!(
        near.inputs
            .iter()
            .any(|input| { input[1].as_array().is_some_and(|points| points.len() > 1) })
    );
    assert_eq!(
        grow.answers[0],
        serde_json::json!({ "node": { "l": "leaf", "n": 4, "r": "leaf" } })
    );
    assert!(size.answers.iter().any(|size| size.as_u64() > Some(3)));
    let result = runner.verify(&spec.separation(&functions), Some(Duration::from_secs(30)));
    assert!(result.success, "{:?}", result.errors);
}

#[test]
fn two_models_that_differ_in_the_sign_of_zero_do_not_answer_apart() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let model = |name: &str, body: &str| {
        let path = dir.path().join(format!("{name}.lean"));
        fs::write(
            &path,
            format!(
                "namespace {name}\n\n/-- code: neg.py neg -/\ndef neg (x : Float) : Float := {body}\n\ndef neg.inputs : List Float := [0.0, 1.5]\n\ndef neg_zero : Prop := (0 : Nat) = 0\n\nend {name}\n"
            ),
        )
        .expect("the spec is written");
        LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads")
    };
    let first = model("First", "-x");
    let second = first
        .second(&model("Other", "0.0 - x"))
        .expect("the models pair");
    let result = runner.verify(
        &first.apart(&second, &second.pairs.iter().collect::<Vec<_>>()),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let apart = read_apart("First.neg", &printed).expect("Lean printed the search");
    assert_eq!(apart.apart, []);
    assert!(apart.tried > 0);
}

#[test]
fn the_search_for_a_fair_loop_agrees_with_each_set_of_states_tried_in_turn() {
    let Some(runner) = runner() else { return };
    let loops = include_str!("../../../tests/fixtures/fairness/loops.lean");
    let result = runner.verify(loops, Some(Duration::from_mins(1)));
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed().concat();
    assert!(printed.ends_with(", wrong 0\n"), "{printed}");
    assert!(
        !printed.contains("found 0,") && !printed.contains("none 0,"),
        "{printed}"
    );
}

#[test]
fn the_temporal_library_holds_beside_mathlib() {
    let Some(runner) = runner() else { return };
    let code = concat!(
        "import Mathlib\n",
        include_str!("../../formal-core/lean/Temporal.lean"),
        include_str!("../../formal-core/lean/Table.lean"),
        include_str!("../../formal-core/lean/Ranked.lean"),
        include_str!("../../formal-core/lean/Closed.lean")
    );
    let result = runner.verify(code, Some(Duration::from_mins(1)));
    assert!(result.success, "{:?}", result.errors);
}

#[test]
fn a_table_closes_a_machine_only_when_it_holds_every_step_and_the_invariant() {
    let Some(runner) = runner() else { return };
    let code = concat!(
        include_str!("../../formal-core/lean/Table.lean"),
        include_str!("../../formal-core/lean/Closed.lean"),
        "open Temporal\n",
        "def step (s : Nat) (up : Bool) : Nat := if up && s != 2 then s + 1 else s\n",
        "def table (rows : List (Nat × List Nat)) : Table (Nat × List Nat) :=\n",
        "  match rows with\n",
        "  | [a, b, c] => .node (.node .leaf b .leaf) a (.node .leaf c .leaf)\n",
        "  | [a, b] => .node (.node .leaf b .leaf) a .leaf\n",
        "  | _ => .leaf\n",
        "def closes (p : Nat → Prop) [DecidablePred p] (rows : List (Nat × List Nat)) : Bool :=\n",
        "  Temporal.closed 0 step p [true, false] (table rows)\n",
        "example : closes (· < 3) [(0, [1, 0]), (1, [2, 1]), (2, [2, 2])] = true := by decide\n",
        "example : closes (· < 2) [(0, [1, 0]), (1, [2, 1]), (2, [2, 2])] = false := by decide\n",
        "example : closes (· < 3) [(1, [1, 0]), (1, [2, 1]), (2, [2, 2])] = false := by decide\n",
        "example : closes (· < 2) [(0, [1, 0]), (1, [1, 1])] = false := by decide\n",
        "example : closes (· < 2) [(0, [1, 0]), (1, [2, 1])] = false := by decide\n",
        "example : closes (· < 1) [(0, [0, 0]), (0, [0, 0])] = false := by decide\n",
        "example : closes (· < 2) [(0, [1, 0]), (1, [])] = false := by decide\n",
        "example : closes (· < 3) [] = false := by decide\n",
    );
    let result = runner.verify(code, Some(Duration::from_mins(1)));
    assert!(result.success, "{:?}", result.errors);
}

#[test]
fn each_random_graph_has_a_fair_loop_or_ranks_that_the_checker_accepts() {
    let Some(runner) = runner() else { return };
    let graphs = include_str!("../../../tests/fixtures/fairness/ranks.lean");
    let code = graphs.replacen(
        "import FormalWalk\n",
        concat!(
            "import FormalWalk\n",
            include_str!("../../formal-core/lean/Temporal.lean"),
            include_str!("../../formal-core/lean/Table.lean"),
            include_str!("../../formal-core/lean/Ranked.lean")
        ),
        1,
    );
    let result = runner.verify(&code, Some(Duration::from_mins(1)));
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed().concat();
    assert!(printed.ends_with(", wrong 0\n"), "{printed}");
    for none in ["ranked 0,", "nested 0,", "deeper 0,", "looping 0,"] {
        assert!(!printed.contains(none), "{printed}");
    }
}

#[test]
fn the_learner_lists_the_shapes_of_a_wide_state() {
    let Some(runner) = runner() else { return };
    let code = "import FormalLearn\nopen FormalLearn\n\
        def counts (all : Array Shape) := all.map fun h => (h.counts, h.ordered)\n\
        def listed (list : Array Nat → Array Bool → Nat → Array Shape) (n : Nat) :=\n  \
        counts (list (Array.replicate n 2) (Array.replicate n false) 5)\n\
        #eval [1, 4, 6].map fun n => listed shapes n == listed shapesUpTo n\n\
        #eval [4, 12, 28, 60, 200].map fun n => (listed shapes n).size\n";
    let result = runner.verify(code, Some(Duration::from_secs(30)));
    assert!(result.success, "{:?}", result.errors);
    let expected = ["[true, true, true]", "[66, 91, 29, 61, 201]"];
    assert_eq!(result.printed(), expected);
}

#[test]
fn each_atom_of_the_learner_says_which_fields_it_reads() {
    let Some(runner) = runner() else { return };
    let code = "import FormalLearn\nopen FormalLearn\n\
        def fields (text : String) := (⟨text, fun _ _ => true, \"\", #[], 0⟩ : Atom Nat).fields\n\
        #eval [\"s.on v0 = true\", \"v0 < s.term\", \"s.m v0 < s.c v1\", \"v0 = 1\",\n  \
        \"(∃ w, w ≤ s.top ∧ s.on w v0 = true)\", \"_root_.M.near s v0\"].map fields\n";
    let result = runner.verify(code, Some(Duration::from_secs(30)));
    assert!(result.success, "{:?}", result.errors);
    let expected = [r#"[["on"], ["term"], ["m", "c"], [], ["top", "on"], ["_root_.M.near"]]"#];
    assert_eq!(result.printed(), expected);
}

#[test]
fn a_run_ends_when_its_caller_no_longer_needs_the_answer() {
    let Some(runner) = runner() else {
        return;
    };
    let started = Instant::now();
    let stop = || started.elapsed() > Duration::from_secs(3);
    let endless =
        "import FormalFinite\npartial def loop (n : Nat) : IO Unit := loop (n + 1)\n#eval loop 0\n";
    let result = runner.verify_until(endless, Some(Duration::from_mins(2)), &stop);
    assert!(!result.success, "{result:?}");
    assert!(started.elapsed() < Duration::from_secs(20));
}
