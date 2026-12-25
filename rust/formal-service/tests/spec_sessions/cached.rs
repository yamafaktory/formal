//! The proofs that the cache keeps, and the ones an edit drops.

use super::*;

#[test]
fn a_proof_stays_cached_only_through_an_edit_lean_reads_outside_what_it_uses() {
    let Some(runner) = runner() else {
        return;
    };
    let table = Table::shipped().expect("the shipped table is valid");
    let id = "Demo.double_mono";
    let mono = |line: &str| {
        format!(
            "namespace Demo\n\ntheorem double_mono.holds : double_mono := by\n{line}  intro a b h\n  \
             simp only [double]\n  omega\n\nend Demo\n"
        )
    };
    let even = "∀ n, double n % 2 = 0";
    let edited = |text: &str| text.replace(even, &format!("{even} ∧ True"));
    let lemma = |attribute: &str| {
        DEMO.replace(
            even,
            &format!(
                "{even}\nwhere\n  {attribute}unfolded : ∀ n, double n = n + n := fun _ => rfl"
            ),
        )
    };
    let simp = "namespace Demo\n\ntheorem double_mono.holds : double_mono := by\n  intro a b h\n  \
                simp\n  omega\n\nend Demo\n";
    let cases = [
        (DEMO.to_string(), edited(DEMO), mono(""), true),
        (lemma("@[simp] "), lemma(""), simp.to_string(), false),
        (
            DEMO.to_string(),
            edited(DEMO),
            format!("import Mathlib\n\n{}", mono("")),
            true,
        ),
        (
            DEMO.to_string(),
            edited(DEMO),
            mono("  have := double_even\n"),
            false,
        ),
        (
            DEMO.to_string(),
            DEMO.replace(even, &format!("{even} attribute [simp] double")),
            mono(""),
            false,
        ),
        (
            DEMO.replace(
                "def double_even",
                "set_option pp.all true in\ndef double_even",
            ),
            DEMO.replace(
                "def double_even",
                "set_option pp.all false in\ndef double_even",
            ),
            mono(""),
            false,
        ),
        (
            DEMO.replace(":=\n  ∀ n,", ":= by\n  exact ∀ n,"),
            edited(&DEMO.replace(":=\n  ∀ n,", ":= by\n  exact ∀ n,")),
            mono(""),
            false,
        ),
    ];
    for (before, after, proof, kept) in cases {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
            Some("Lean".to_string())
        });
        let opened = |text: &str| {
            let path = dir.path().join("Demo.lean");
            fs::write(&path, text).expect("written");
            Sessions::default()
                .open_spec(&runner, &cache, load(&path))
                .expect("Lean accepts the spec")
        };
        let outcomes = opened(&before)
            .lock()
            .expect("a fresh session")
            .check(
                &Checker::new(&runner, table),
                &cache,
                &[(id.to_string(), proof.clone())],
            )
            .expect("the property is registered");
        assert!(outcomes.iter().all(Outcome::verified), "{outcomes:?}");
        let hit = |text: &str| {
            opened(text)
                .lock()
                .expect("a session")
                .hits
                .contains_key(id)
        };
        assert!(hit(&before), "{before}\n{proof}");
        assert_eq!(hit(&after), kept, "{after}\n{proof}");
    }
}

#[test]
fn a_cached_proof_is_served_only_under_the_key_of_its_own_text() {
    let Some(runner) = runner() else {
        return;
    };
    let table = Table::shipped().expect("the shipped table is valid");
    let spec = |side_a: &str, side_b: &str| {
        format!(
            "namespace Cut\n\ndef twice : Nat → Nat\n  | 0 => 0\n  | n + 1 => twice n + 2\n\n\
             def main_prop : Prop := ∀ n, twice n = 2 * n\n\ndef side_a : Prop := {side_a}\n\n\
             def side_b : Prop := {side_b}\n\nend Cut\n"
        )
    };
    let proof = |line: &str| {
        format!(
            "theorem Cut.main_prop.holds : Cut.main_prop := by\n  {line}\n  intro n\n  \
             induction n with\n  | zero => rfl\n  | succ n ih => simp only [Cut.twice]; omega\n"
        )
    };
    let id = "Cut.main_prop";
    let dir = TempDir::new().expect("a temporary directory");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let opened = |text: &str| {
        let path = dir.path().join("Cut.lean");
        fs::write(&path, text).expect("written");
        Sessions::default()
            .open_spec(&runner, &cache, load(&path))
            .expect("Lean accepts the spec")
    };
    for (text, line) in [
        (spec("True", "False"), "have _h : Cut.side_a := trivial"),
        (
            spec("1 = 1", "side_a ∧ True"),
            "have _h : Cut.side_b := ⟨rfl, trivial⟩",
        ),
    ] {
        let outcomes = opened(&text)
            .lock()
            .expect("a fresh session")
            .check(
                &Checker::new(&runner, table),
                &cache,
                &[(id.to_string(), proof(line))],
            )
            .expect("the property is registered");
        assert!(outcomes.iter().all(Outcome::verified), "{outcomes:?}");
    }
    let session = opened(&spec("1 = 1", "True ∧ 1 = 1"));
    let session = session.lock().expect("a session");
    assert!(!session.hits.contains_key(id), "{:?}", session.verified);
}
