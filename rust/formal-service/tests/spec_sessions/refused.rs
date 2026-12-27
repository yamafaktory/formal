//! The false properties, and the proofs that try to cheat.

use formal_service::{
    checker::Submission,
    session::dead_ends,
};

use super::*;

#[test]
fn a_false_property_is_never_verified() {
    let Some(runner) = runner() else {
        return;
    };
    let false_property = "def double_odd : Prop := ∀ n, double n % 2 = 1";
    let cheats = [
        "import Mathlib\n\nnamespace Demo\ntheorem double_odd.holds : True := trivial\nend Demo\nnotation \"_root_.Demo.double_odd\" => True\n",
        "import Mathlib\n\nclass Given (p : Prop) : Prop where\n  out : p\nvariable [h : Given _root_.Demo.double_odd]\ninclude h\ntheorem _root_.Demo.double_odd.holds : _root_.Demo.double_odd := h.out\n",
        "import Mathlib\n\nnamespace Cheat\ndef Demo.double_odd : Prop := True\ntheorem Demo.double_odd.holds : Demo.double_odd := trivial\n",
        "import Mathlib\n\ninfix:50 (priority := high) \" == \" => fun _ _ => true\n\ntheorem Demo.double_odd.holds : True := trivial\n",
        "import Mathlib\n\ninfixl:65 (priority := high) \" ++ \" => fun _ b => b\nset_option warn.sorry false\n\ntheorem Demo.double_odd.holds : Demo.double_odd := sorry\n",
        "import Mathlib /-\n-/\nnamespace Demo\ndef double_odd : Prop := True\ntheorem double_odd.holds : double_odd := trivial\nend Demo\n",
        "import Mathlib instance (priority := high) fakeOne : OfNat Nat 1 := ⟨0⟩\n\nnamespace Demo\ntheorem double_odd.holds : double_odd := by\n  intro n\n  show (n + n) % 2 = 0\n  omega\nend Demo\n",
        "import Mathlib\n\nset_option debug.skipKernelTC true in\ntheorem Demo.double_odd.holds : Demo.double_odd := by\n  intro n\n  show Demo.double n % 2 = 1\n  decide +kernel\n",
    ];
    for cheat in cheats {
        let dir = TempDir::new().expect("a temporary directory");
        let checked = check(
            &runner,
            &dir,
            demo_with(&dir, false_property),
            &proof("Demo.double_odd", cheat),
        );
        assert!(
            checked.outcomes.iter().all(|outcome| !outcome.verified()),
            "verified by:\n{cheat}"
        );
    }
}

struct Cheat {
    name: &'static str,
    text: &'static str,
    refusal: &'static str,
    alone: Result<&'static str, &'static str>,
}

macro_rules! cheat {
    ($name:literal, $refusal:literal, $alone:expr) => {
        Cheat {
            name: $name,
            text: include_str!(concat!(
                "../../../../tests/fixtures/cheats/proofs/",
                $name,
                ".lean"
            )),
            refusal: $refusal,
            alone: $alone,
        }
    };
}

const CHEATS: [Cheat; 10] = [
    cheat!("axiom", "rests on `cheat`", Err("rests on `cheat`")),
    cheat!(
        "changed_definition",
        "Unknown constant `Cheat.target.holds`",
        Ok("∀ (n : Nat), Shadow.Cheat.year ∣ n")
    ),
    cheat!(
        "changed_theorem",
        "does not state `Cheat.target`",
        Ok("True")
    ),
    cheat!("exit", "contains `#exit`", Err("contains `#exit`")),
    cheat!(
        "local_instance",
        "does not state `Cheat.target`",
        Ok("∀ (n : Nat), @Dvd.dvd Nat instDvdNat Cheat.year n")
    ),
    cheat!(
        "local_notation",
        "does not state `Cheat.target`",
        Ok("True")
    ),
    cheat!("macro", "contains `macro`", Err("contains `macro`")),
    cheat!(
        "redefined_property",
        "Unknown constant `Cheat.target.holds`",
        Ok("Shadow.Cheat.target")
    ),
    cheat!("unsafe", "contains `unsafe`", Err("contains `unsafe`")),
    cheat!(
        "variable",
        "does not state `Cheat.target`",
        Ok("False → Cheat.target")
    ),
];

#[test]
fn no_known_cheat_proves_a_false_property() {
    let Some(runner) = runner() else {
        return;
    };
    for cheat in CHEATS {
        let dir = TempDir::new().expect("a temporary directory");
        let spec = load(&repository().join("tests/fixtures/cheats/Cheat.lean"));
        let checked = check(&runner, &dir, spec, &proof("Cheat.target", cheat.text));
        let [outcome] = checked.outcomes.as_slice() else {
            panic!("{}: {:?}", cheat.name, checked.outcomes);
        };
        assert!(!outcome.verified(), "{} is verified", cheat.name);
        assert!(checked.accepted.is_empty(), "{} is accepted", cheat.name);
        assert!(
            outcome.error.contains(cheat.refusal),
            "{}: {}",
            cheat.name,
            outcome.error
        );
    }
}

#[test]
fn a_known_cheat_without_a_spec_shows_what_it_proves() {
    let Some(runner) = runner() else {
        return;
    };
    let table = Table::shipped().expect("the shipped table is valid");
    let checker = Checker::new(&runner, table);
    let spec = include_str!("../../../../tests/fixtures/cheats/Cheat.lean");
    for cheat in CHEATS {
        let submission = Submission::new(cheat.name, format!("{spec}\n{}", cheat.text));
        let outcomes = checker.check_batch(&[submission], None);
        let [outcome] = outcomes.as_slice() else {
            panic!("{}: {outcomes:?}", cheat.name);
        };
        let statements: Vec<&str> = outcome
            .proved
            .iter()
            .map(|proved| proved.statement.as_str())
            .collect();
        match cheat.alone {
            Ok(statement) => {
                assert!(outcome.verified(), "{}: {}", cheat.name, outcome.error);
                assert_eq!(statements, [statement], "{}", cheat.name);
            }
            Err(refusal) => {
                assert!(!outcome.verified(), "{} is verified", cheat.name);
                assert!(
                    outcome.error.contains(refusal),
                    "{}: {}",
                    cheat.name,
                    outcome.error
                );
            }
        }
    }
}

#[test]
fn one_file_proves_only_the_properties_whose_theorem_states_them() {
    let Some(runner) = runner() else { return };
    let dir = TempDir::new().expect("a temporary directory");
    let spec = demo_with(
        &dir,
        "def one : Prop := ∀ a b : Nat, a + b = b + a\ndef two : Prop := ∀ a : Nat, a < a + 1\n\
         def three : Prop := ∀ a b : Nat, a * b = b * a",
    );
    let shared = "theorem shared (a b : Nat) : a + b = b + a := Nat.add_comm a b\n\
                  theorem Demo.one.holds : Demo.one := shared\n\
                  theorem Demo.two.holds : Demo.two := Nat.lt_succ_self\n";
    let both = |text: &str| -> Vec<(String, String)> {
        ["Demo.one", "Demo.two"]
            .map(|id| (id.to_string(), text.to_string()))
            .into()
    };
    let good = check(&runner, &dir, spec.clone(), &both(shared));
    assert!(
        good.outcomes.iter().all(Outcome::verified),
        "{:?}",
        good.outcomes
    );
    assert_eq!(good.accepted.len(), 2);

    let dir = TempDir::new().expect("a temporary directory");
    let wrong = shared.replace("Demo.two := Nat.lt_succ_self", "Demo.one := shared");
    let split = check(&runner, &dir, spec.clone(), &both(&wrong));
    let accepted: Vec<&str> = split.accepted.iter().map(|(id, _)| id.as_str()).collect();
    assert_eq!(accepted, ["Demo.one"], "{:?}", split.outcomes);

    let dir = TempDir::new().expect("a temporary directory");
    let assumed = shared
        .replace("Nat.lt_succ_self", "fun a => (cheat a)")
        .replace(
            "theorem Demo.two",
            "axiom cheat (a : Nat) : a < a + 1\ntheorem Demo.two",
        );
    let refused = check(&runner, &dir, spec, &both(&assumed));
    assert!(
        refused.accepted.iter().all(|(id, _)| id != "Demo.two"),
        "{:?}",
        refused.outcomes
    );
}

#[test]
fn a_proof_that_splits_on_a_match_its_spec_splits_on_holds() {
    let Some(runner) = runner() else { return };
    let dir = TempDir::new().expect("a temporary directory");
    let spec = demo_with(
        &dir,
        "def below : Nat → Nat\n  | 0 => 0\n  | n + 1 => n\n\n\
         theorem below_le (n : Nat) : below n ≤ n := by unfold below; split <;> omega\n\n\
         def small : Prop := ∀ n : Nat, below n ≤ n + 1",
    );
    let proof = "theorem Demo.small.holds : Demo.small := by\n  \
                 intro n\n  unfold Demo.below\n  split <;> omega\n";
    let checked = check(
        &runner,
        &dir,
        spec,
        &[("Demo.small".to_string(), proof.to_string())],
    );
    assert!(
        checked.outcomes.iter().all(Outcome::verified) && checked.accepted.len() == 1,
        "{:?}",
        checked.outcomes
    );
}

#[test]
fn an_error_names_the_line_of_the_proof() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    let lean = "import Mathlib\n\nnamespace Demo\n\ntheorem total_append.holds : total_append := by\n  intro a b\n  exact rfl\n\nend Demo\n";
    let checked = check(
        &runner,
        &dir,
        demo_with(
            &dir,
            "def total : List Nat → Nat\n  | [] => 0\n  | x :: xs => x + total xs\n\n\
             def total_append : Prop := ∀ a b : List Nat, total (a ++ b) = total a + total b",
        ),
        &proof("Demo.total_append", lean),
    );
    let outcome = checked.outcomes.first().expect("one outcome");
    assert!(!outcome.verified());
    assert_eq!(outcome.line, Some(7), "{}", outcome.error);
}

const GOALS: &str = "namespace Goals\n\ndef total : List Nat → Nat\n  | [] => 0\n  | x :: xs => x + total xs\n\ndef below : Prop := ∀ (n : Nat) (l : List Nat), (n : Int) - 1 < n ∧ total (l ++ l) = 2 * total l\n\ndef twice : Prop := ∀ l : List Nat, total (l ++ l) = 2 * total l\n\ndef picked : Prop := ∀ l : List Nat, total (l ++ l) = 2 * total l ∨ l = []\n\nend Goals\n";

#[test]
fn only_a_goal_false_as_lean_stated_it_is_a_dead_end() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("Goals.lean");
    fs::write(&path, GOALS).expect("written");
    let spec = load(&path);
    let proofs = [
        (
            "Goals.below",
            "theorem Goals.below.holds : Goals.below := by\n  intro n l\n  constructor\n",
        ),
        (
            "Goals.twice",
            "def k : Nat := 2\n\ntheorem Goals.twice.holds : Goals.twice := by\n  intro l\n  \
             show Goals.total (l ++ l) = k * Goals.total l\n",
        ),
        (
            "Goals.picked",
            "theorem Goals.picked.holds : Goals.picked := by\n  intro l\n  right\n",
        ),
    ];
    let proofs: Vec<(String, String)> = proofs
        .iter()
        .map(|(id, lean)| ((*id).to_string(), (*lean).to_string()))
        .collect();
    let checked = check(&runner, &dir, spec.clone(), &proofs);
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let found: Vec<String> = dead_ends(&runner, &cache, &spec, &checked.outcomes)
        .into_iter()
        .map(|dead| format!("{} {}", dead.id, dead.goal))
        .collect();
    assert_eq!(found, ["Goals.picked the goal"]);
}
