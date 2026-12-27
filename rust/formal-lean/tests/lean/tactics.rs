//! The tactics that formal adds to Lean.

use super::*;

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
fn formal_after_tries_the_next_place_on_a_ring() {
    let Some(runner) = runner() else {
        return;
    };
    let proof = |tactic: &str| {
        format!(
            "import FormalGround\n\n\
             def moved (x : Nat → Nat) (i j : Nat) : Nat := if j = i then x (i - 1) else x j\n\n\
             theorem t (n i : Nat) (x : Nat → Nat) (h : i < n) (z : i ≠ 0) (p : x i ≠ x (i - 1))\n    \
             (low : ∀ v, v < i → x v = x 0) (same : ∀ u, i < u → u < n → x u = x (u - 1)) :\n    \
             ∃ u, u < n ∧ if u = 0 then moved x i 0 = moved x i (n - 1)\n      \
             else moved x i u ≠ moved x i (u - 1) := by\n  \
             formal_negate\n  simp only [moved] at *\n  {tactic}\n  grind (branches := 40)\n"
        )
    };
    let next = runner.verify(&proof("formal_after"), None);
    assert!(next.success, "{}", next.output);
    let without = runner.verify(&proof("skip"), None);
    assert!(!without.success, "{}", without.output);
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
