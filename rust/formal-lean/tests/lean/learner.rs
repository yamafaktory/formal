//! The learner of invariants.

use super::*;

fn evaluated(output: &str) -> Vec<String> {
    output
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .filter(|message| message["severity"] == "information")
        .filter_map(|message| Some(message["data"].as_str()?.trim().to_string()))
        .collect()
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
