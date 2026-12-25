//! The learner of invariants.

use formal_core::lean_spec::{
    Clauses,
    read_learned,
};

use super::*;

#[test]
fn a_native_program_prints_what_the_interpreter_prints() {
    let Some(runner) = runner() else { return };
    let limit = Duration::from_mins(2);
    for (machine, invariant, kind) in [
        ("DecentralizedLockSafety", "mutex", Clauses::Plain),
        ("HoleSecond", "agree", Clauses::Existential),
    ] {
        let spec = load(&repository().join(format!("tests/fixtures/machines/{machine}.lean")));
        let program = spec.program(&[invariant], kind).expect("a machine");
        let native = |stage: &str, size: u32, clauses: &str| {
            let input = format!("{stage} {size}\n{clauses}");
            let printed = runner.compute(&program, &input, limit, &|| false);
            let ran = printed.expect("a native program");
            assert_eq!(ran.code, Some(0), "{ran:?}");
            read_learned(&[&ran.stdout])
        };
        let interpreted = |file: Option<String>| {
            let printed = runner
                .verify(&file.expect("a machine"), Some(limit))
                .printed();
            let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
            read_learned(&printed)
        };
        let found = native("candidates", 3, "");
        assert_eq!(found, interpreted(spec.candidates(&[invariant], 3, kind)));
        let kept = native("surviving", 4, &found[0]);
        assert_eq!(
            kept,
            interpreted(spec.surviving(&[invariant], &found[0], 4, kind))
        );
        let chosen = native("choosing", 2, &kept[0]);
        assert!(!chosen.is_empty(), "{machine}");
        assert_eq!(
            chosen,
            interpreted(spec.choosing(&[invariant], &kept[0], 2, kind))
        );
    }
}

#[test]
fn the_learner_names_a_constant_of_the_spec_and_two_unknowns() {
    let Some(runner) = runner() else { return };
    let table = Table::shipped().expect("the shipped table is valid");
    for (machine, invariant, clause) in [
        ("Simple", "correct", "s.x v0 = 1"),
        (
            "ShardedKvNoLostKeys",
            "safety",
            "(∃ w u, s.transfer_msg w v0 u = true)",
        ),
    ] {
        let spec = load(&repository().join(format!("bench/ic3syn/{machine}.lean")));
        let learned = Checker::new(&runner, table).learned(&spec, &[invariant], Clauses::Constant);
        assert!(
            learned.found.iter().any(|found| found.contains(clause)),
            "{machine}: {:?}",
            learned.found
        );
    }
}

#[test]
fn a_constant_of_the_spec_settles_what_was_open() {
    let Some(runner) = runner() else { return };
    let table = Table::shipped().expect("the shipped table is valid");
    let dir = TempDir::new().expect("a temporary directory");
    for (namespace, invariants, clause, text) in [
        (
            "P",
            &["fine"][..],
            "∀ v0 : Nat, (¬(v0 = 1) ∨ s.on v0 = true)",
            "namespace P\nstructure State where\n  on : Nat → Bool\n  bad : Bool\ninductive Action where\n  | off (i : Nat)\n  | check\ndef init : State := { on := fun _ => true, bad := false }\ndef step (s : State) (a : Action) : State :=\n  match a with\n  | .off i => if i = 0 ∧ s.on 1 = true then { s with on := fun j => j != i && s.on j } else s\n  | .check => if s.on 0 || s.on 1 then s else { s with bad := true }\ndef early (s : State) : Prop := ∀ n, n = 0 → ∃ m, m = n ∧ s.on m = true\ndef fine (s : State) : Prop := s.bad = false\nend P\n",
        ),
        (
            "V",
            &["three", "helper"],
            "¬(s.x = 1)",
            "namespace V\nstructure State where\n  x : Nat\n  y : Nat\nderiving DecidableEq\ninductive Action where\n  | go\ndef init : State := { x := 0, y := 0 }\ndef step (s : State) (_ : Action) : State := { x := s.x + 2 * s.y, y := s.y + 1 }\ndef three (s : State) : Prop := s.x ≠ 3\ndef helper (s : State) : Prop := s.x = 1 → s.y = 0\nend V\n",
        ),
    ] {
        let path = dir.path().join(format!("{namespace}.lean"));
        fs::write(&path, text).expect("writable");
        let learned =
            Checker::new(&runner, table).learned(&load(&path), invariants, Clauses::Constant);
        assert_eq!(learned.found, [clause], "{namespace}");
    }
}

#[test]
fn the_learner_says_which_node_a_number_of_the_state_names() {
    let Some(runner) = runner() else { return };
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("Owner.lean");
    fs::write(
        &path,
        "namespace Owner\nstructure State where\n  owner : Nat\n  marked : Nat → Bool\n  bad : Bool\ninductive Action where\n  | give (i j : Nat)\n  | mark (i : Nat)\n  | check (i : Nat)\ndef init : State := { owner := 0, marked := fun _ => false, bad := false }\ndef step (s : State) (a : Action) : State :=\n  match a with\n  | .give i j => if s.owner = i ∧ s.marked i = false then { s with owner := j } else s\n  | .mark i => if s.owner = i then { s with marked := fun k => if k = i then true else s.marked k } else s\n  | .check i => if s.marked i = true ∧ s.owner ≠ i then { s with bad := true } else s\ndef fine (s : State) : Prop := s.bad = false\nend Owner\n",
    )
    .expect("writable");
    let spec = load(&path);
    let program = spec.program(&["fine"], Clauses::Equal).expect("a machine");
    let stage = |input: String| {
        let ran = runner
            .compute(&program, &input, Duration::from_mins(1), &|| false)
            .expect("a native program");
        assert_eq!(ran.code, Some(0), "{ran:?}");
        read_learned(&[&ran.stdout])
    };
    let found = stage("candidates 3\n".to_string());
    let kept = stage(format!("surviving 4\n{}", found[0]));
    let chosen = stage(format!("choosing 3\n{}", kept[0]));
    assert!(
        chosen.iter().any(|fact| fact.contains("s.owner = v0")),
        "{chosen:?}"
    );
}

#[test]
fn a_long_run_of_a_machine_costs_no_lookup_through_its_steps() {
    let Some(runner) = runner() else { return };
    let spec = load(&repository().join("bench/ic3syn/LearningSwitch.lean"));
    let program = spec
        .program(&["antisymmetric"], Clauses::Plain)
        .expect("a machine");
    let ran = runner
        .compute(&program, "candidates 3\n", Duration::from_mins(1), &|| {
            false
        })
        .expect("a native program");
    assert_eq!((ran.code, ran.timed_out), (Some(0), false), "{ran:?}");
    assert_eq!(read_learned(&[&ran.stdout]).len(), 1, "{ran:?}");
}

#[test]
fn a_spec_that_imports_the_temporal_library_gets_a_native_learner() {
    let Some(runner) = runner() else { return };
    let spec = load(&repository().join("bench/protocols/Ticket.lean"));
    let program = spec
        .program(&["mutual_exclusion"], Clauses::Plain)
        .expect("a machine");
    let ran = runner
        .compute(&program, "candidates 2\n", Duration::from_mins(1), &|| {
            false
        })
        .expect("a native program");
    assert_eq!((ran.code, ran.timed_out), (Some(0), false), "{ran:?}");
}

#[test]
fn a_field_that_the_property_does_not_need_hides_no_proof() {
    let Some(runner) = runner() else { return };
    let table = Table::shipped().expect("the shipped table is valid");
    let spec = load(&repository().join("bench/protocols/TicketNested.lean"));
    let learned =
        Checker::new(&runner, table).learned(&spec, &["mutual_exclusion"], Clauses::Equal);
    assert_ne!(learned.found, Vec::<String>::new());
    assert!(
        learned.found.iter().all(|fact| !fact.contains("s.c ")),
        "{:?}",
        learned.found
    );
}

#[test]
fn the_learner_reads_the_length_of_a_list() {
    let Some(runner) = runner() else { return };
    let table = Table::shipped().expect("the shipped table is valid");
    let spec = load(&repository().join("bench/protocols/BlockingQueue.lean"));
    let learned =
        Checker::new(&runner, table).learned(&spec, &["deadlock_freedom"], Clauses::Equal);
    for part in ["(s.buffer).length < s.capacity", "(∃ w, w < s.consumers"] {
        assert!(
            learned.found.iter().any(|fact| fact.contains(part)),
            "{:?}",
            learned.found
        );
    }
}

#[test]
fn a_stage_without_a_clause_to_try_prints_no_list() {
    let Some(runner) = runner() else { return };
    let spec = load(&repository().join("bench/ic3syn/LearningSwitch.lean"));
    let program = spec
        .program(&["antisymmetric"], Clauses::Constant)
        .expect("a machine");
    let ran = runner
        .compute(&program, "candidates 3\n", Duration::from_mins(1), &|| {
            false
        })
        .expect("a native program");
    assert_eq!((ran.code, ran.stdout.trim()), (Some(0), ""), "{ran:?}");
}
