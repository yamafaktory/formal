//! The specs that import another one, and the namespaces they leave open.

use formal_service::session::{
    CompareError,
    rejection,
};

use super::*;

#[test]
fn a_spec_that_imports_another_spec_proves_against_its_definitions() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    fs::copy(
        repository().join("spec/Pystr.lean"),
        dir.path().join("Pystr.lean"),
    )
    .expect("copied");
    let path = dir.path().join("Uses.lean");
    fs::write(
        &path,
        "import Spec.Pystr\n\nnamespace Uses\n\ndef rstrip_drops_a_trailing_tab : Prop := Pystr.rstrip ['a', '\\t'] = ['a']\n\nend Uses\n",
    )
    .expect("written");
    let lean = "namespace Uses\n\ntheorem rstrip_drops_a_trailing_tab.holds : rstrip_drops_a_trailing_tab := by\n  decide\n\nend Uses\n";
    let checked = check(
        &runner,
        &dir,
        load(&path),
        &proof("Uses.rstrip_drops_a_trailing_tab", lean),
    );
    let [outcome] = checked.outcomes.as_slice() else {
        panic!("one outcome, got {}", checked.outcomes.len());
    };
    assert!(outcome.verified(), "{}", outcome.error);
}

#[test]
fn a_spec_lean_rejects_opens_no_session_and_says_where() {
    let Some(runner) = runner() else { return };
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("Rejected.lean");
    let text = "namespace Rejected\n\ndef double (n : Nat) : Nat := n + n\n\n\
                def broken : Prop := ∀ n : Nat, double n = \"two\"\n\nend Rejected\n";
    fs::write(&path, text).expect("writable");
    let spec = load(&path);
    let source = spec.source.clone();
    let cache = ProofCache::new(
        dir.path().join("cache"),
        std::time::Duration::from_hours(1),
        || Some("Lean".to_string()),
    );
    let opened = Sessions::default().open_spec(&runner, &cache, spec);
    let Err(CompareError::Rejected(error)) = opened else {
        panic!("Lean rejected the spec, got {:?}", opened.map(|_| ()));
    };
    let said = rejection(&error, &source, text, Path::new("Rejected.lean"));
    assert!(
        said.starts_with("Lean rejected the spec: Rejected.lean:5:"),
        "{said}"
    );
}

#[test]
fn a_spec_that_leaves_its_namespace_open_holds_a_correct_proof() {
    let Some(runner) = runner() else { return };
    for opened in ["", "section\n", "section Helpers\n"] {
        let dir = TempDir::new().expect("a temporary directory");
        let path = dir.path().join("Unclosed.lean");
        fs::write(
            &path,
            format!(
                "namespace Unclosed\n{opened}\ndef double (n : Nat) : Nat := n + n\n\ndef double_even : Prop := ∀ n : Nat, double n % 2 = 0\n"
            ),
        )
        .expect("written");
        let lean = "theorem Unclosed.double_even.holds : Unclosed.double_even := by\n  intro n\n  unfold Unclosed.double\n  omega\n";
        let checked = check(
            &runner,
            &dir,
            load(&path),
            &proof("Unclosed.double_even", lean),
        );
        let [outcome] = checked.outcomes.as_slice() else {
            panic!("one outcome, got {}", checked.outcomes.len());
        };
        assert!(outcome.verified(), "{opened:?}: {}", outcome.error);
    }
}

#[test]
fn formal_proves_a_property_whose_definitions_come_from_an_imported_spec() {
    let Some(runner) = runner() else { return };
    let dir = TempDir::new().expect("a temporary directory");
    fs::write(
        dir.path().join("Base.lean"),
        "namespace Base\n\ndef double (n : Nat) : Nat := n + n\n\nend Base\n",
    )
    .expect("written");
    let path = dir.path().join("Uses.lean");
    fs::write(
        &path,
        "import Spec.Base\n\nnamespace Uses\n\ndef double_even : Prop := ∀ n : Nat, Base.double n % 2 = 0\n\nend Uses\n",
    )
    .expect("written");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let table = Table::shipped().expect("the shipped table is valid");
    let session = Sessions::default()
        .open_spec(&runner, &cache, load(&path))
        .expect("Lean accepts the spec");
    let mut session = session.lock().expect("a fresh session");
    let proved = session.prove(
        &Checker::new(&runner, table),
        &cache,
        &["Uses.double_even".to_string()],
    );
    assert_eq!(proved.len(), 1, "{proved:?}");
    assert!(proved[0].verified(), "{}", proved[0].error);
}
