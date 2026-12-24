//! The specs against the Rust they describe.

use std::{
    path::PathBuf,
    time::Duration,
};

use formal_core::lean_spec::{
    Answer,
    Compared,
    LeanSpec,
    Refutation,
    read_evaluation,
    read_learned,
    read_ranking,
    read_search,
};
use formal_lean::run::Runner;
use serde_json::Value;

#[path = "support/answer.rs"]
mod answer;

use answer::answer;

fn runner() -> Option<Runner> {
    let runner = Runner::from_env();
    let project = &runner.paths().lean_project_dir;
    (project.join("lakefile.toml").is_file() && project.join(".lake").is_dir()).then_some(runner)
}

fn spec_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("../../spec/{name}.lean"))
}

fn spec(name: &str) -> LeanSpec {
    LeanSpec::load(&spec_path(name).to_string_lossy()).expect("the spec loads")
}

fn specs() -> Vec<String> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../spec");
    let mut names: Vec<String> = std::fs::read_dir(dir)
        .expect("the specs are listable")
        .map(|entry| entry.expect("the entry is readable").path())
        .filter(|path| {
            path.extension()
                .is_some_and(|extension| extension == "lean")
        })
        .filter_map(|path| Some(path.file_stem()?.to_string_lossy().to_string()))
        .collect();
    names.sort();
    names
}

fn searched(runner: &Runner, spec: &LeanSpec) -> Vec<Answer> {
    let ids: Vec<&str> = spec.properties.iter().map(String::as_str).collect();
    let search = spec.search(&ids);
    let said = runner
        .verify(&search.lean_code, Some(Duration::from_mins(5)))
        .said();
    read_search(&search, &said)
}

#[test]
fn the_specs_compare_these_functions() {
    let compared: Vec<(String, String)> = specs()
        .iter()
        .flat_map(|name| spec(name).compared)
        .map(|compared| (compared.function, compared.code))
        .collect();
    let expected = [
        (
            "ProofCache.normaliseCode",
            "rust/formal-core/src/proof_cache.rs normalise_code",
        ),
        (
            "ProofCache.isWordChar",
            "rust/formal-core/src/proof_cache.rs is_word_char",
        ),
        (
            "ProofCache.normaliseFormal",
            "rust/formal-core/src/proof_cache.rs normalise_formal",
        ),
        (
            "ProofCache.normaliseKind",
            "rust/formal-core/src/proof_cache.rs normalise_kind",
        ),
        ("Pystr.isSpace", "rust/formal-core/src/pystr.rs is_space"),
        ("Pystr.rstrip", "rust/formal-core/src/pystr.rs rstrip"),
        ("Pystr.strip", "rust/formal-core/src/pystr.rs strip"),
        (
            "Pystr.splitlines",
            "rust/formal-core/src/pystr.rs splitlines",
        ),
        ("Verifier.isWhitespace", "core char::is_whitespace"),
        (
            "Verifier.replaceProofOn",
            "rust/formal-lean/src/verifier/tactics.rs replace_proof",
        ),
    ];

    let expected: Vec<(String, String)> = expected
        .iter()
        .map(|(function, code)| ((*function).to_string(), (*code).to_string()))
        .collect();
    assert_eq!(compared, expected);
}

#[test]
fn the_rust_answers_what_each_spec_answers() {
    let Some(runner) = runner() else {
        return;
    };
    let mut counts = Vec::new();
    let mut differences = Vec::new();
    for name in specs() {
        let spec = spec(&name);
        let functions: Vec<&str> = spec
            .compared
            .iter()
            .map(|compared| compared.function.as_str())
            .collect();
        let result = runner.verify(&spec.evaluation(&functions), Some(Duration::from_mins(5)));
        assert!(result.success, "{name}: {:?}", result.errors);
        let printed = result.printed();
        let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
        let compared: Vec<&Compared> = spec.compared.iter().collect();
        let evaluated = read_evaluation(&compared, &printed).expect("Lean printed every answer");
        for evaluated in evaluated {
            counts.push((evaluated.function.clone(), evaluated.inputs.len()));
            let rust: Vec<Value> = evaluated
                .inputs
                .iter()
                .map(|input| answer(&evaluated.code, input))
                .collect();
            differences.extend(evaluated.first_difference(&rust).map(|difference| {
                format!(
                    "{} {}: the spec says {}, the Rust says {}",
                    difference.function, difference.input, difference.spec, difference.code
                )
            }));
        }
    }
    let counts: Vec<(&str, usize)> = counts
        .iter()
        .map(|(function, count)| (function.as_str(), *count))
        .collect();
    assert_eq!(
        counts,
        [
            ("ProofCache.normaliseCode", 54_337),
            ("ProofCache.isWordChar", 1_112_064),
            ("ProofCache.normaliseFormal", 22_740),
            ("ProofCache.normaliseKind", 4_778),
            ("Pystr.isSpace", 1_112_064),
            ("Pystr.rstrip", 54_337),
            ("Pystr.strip", 54_337),
            ("Pystr.splitlines", 54_337),
            ("Verifier.isWhitespace", 1_112_064),
            ("Verifier.replaceProofOn", 16_244),
        ]
    );
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

#[test]
fn lean_answers_the_search_of_every_property_of_every_spec_and_refutes_none() {
    let Some(runner) = runner() else {
        return;
    };
    for name in specs() {
        let spec = spec(&name);
        let searched = searched(&runner, &spec);
        assert_eq!(searched.len(), spec.properties.len(), "{name}");
        assert!(
            searched.iter().all(|answer| *answer == Answer::Unrefuted),
            "{name}: {searched:?}"
        );
    }
}

#[test]
fn a_false_property_comes_back_with_a_counterexample_drawn_from_the_samples() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::TempDir::new().expect("a temporary directory");
    let path = dir.path().join("Pystr.lean");
    let text = std::fs::read_to_string(spec_path("Pystr")).expect("the spec reads");
    std::fs::write(
        &path,
        text.replace(
            "end Pystr",
            "def space_is_ascii : Prop := ∀ c : Char, isSpace c = true → c.toNat < 128\n\nend Pystr",
        ),
    )
    .expect("written");
    let spec = LeanSpec::load(&path.to_string_lossy()).expect("the spec loads");
    let refuted: Vec<Refutation> = searched(&runner, &spec)
        .into_iter()
        .filter_map(|answer| match answer {
            Answer::Refuted(refutation) => Some(refutation),
            _ => None,
        })
        .collect();
    let [refutation] = refuted.as_slice() else {
        panic!("one refutation, got {refuted:?}");
    };
    assert_eq!(refutation.id, "Pystr.space_is_ascii");
    assert!(
        refutation.issue.ends_with("< 128 does not hold"),
        "{refutation:?}"
    );
    assert_eq!(refutation.counterexample.len(), 1, "{refutation:?}");
}

#[test]
fn a_false_invariant_of_a_machine_comes_back_with_the_trace_that_breaks_it() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::TempDir::new().expect("a temporary directory");
    let path = dir.path().join("Bounded.lean");
    std::fs::write(&path, "namespace Bounded\n\ninductive Action where\n  | inc\n  | reset\n\nstructure State where\n  count : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨min (s.count + 1) 2⟩\n  | .reset => ⟨0⟩\n\ndef count_at_most_two : State → Prop := fun s => s.count ≤ 2\n\ndef count_below_two : State → Prop := fun s => s.count < 2\n\nend Bounded\n").expect("written");
    let spec = LeanSpec::load(&path.to_string_lossy()).expect("the spec loads");
    let answers = searched(&runner, &spec);
    let refuted: Vec<Refutation> = answers
        .iter()
        .filter_map(|answer| match answer {
            Answer::Refuted(refutation) => Some(refutation.clone()),
            _ => None,
        })
        .collect();
    let [refutation] = refuted.as_slice() else {
        panic!("one refutation, got {answers:?}");
    };
    assert_eq!(refutation.id, "Bounded.count_below_two.always");
    assert_eq!(
        refutation.counterexample,
        ["actions := [Bounded.Action.inc, Bounded.Action.inc]"]
    );
}

#[test]
fn the_list_of_all_states_proves_every_invariant_that_holds_in_them_and_no_other() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::TempDir::new().expect("a temporary directory");
    let path = dir.path().join("Bounded.lean");
    std::fs::write(&path, "namespace Bounded\n\ninductive Action where\n  | inc\n  | reset\n\nstructure State where\n  count : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨min (s.count + 1) 2⟩\n  | .reset => ⟨0⟩\n\ndef most (s : State) : Prop := s.count ≤ 2\n\ndef never_three (s : State) : Prop := s.count ≠ 3\n\ndef below_two (s : State) : Prop := s.count < 2\n\nend Bounded\n").expect("written");
    let spec = LeanSpec::load(&path.to_string_lossy()).expect("the spec loads");
    let result = runner.verify(
        &spec
            .closing(&["most", "never_three", "below_two"])
            .expect("a machine"),
        Some(Duration::from_mins(5)),
    );
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let states = read_ranking("Bounded", &printed)
        .unwrap_or_else(|| panic!("the states, not {:?}", result.errors));
    assert_eq!(states.entries.len(), 3);
    assert_eq!(
        states.broken,
        [(
            "below_two".to_string(),
            "[Bounded.Action.inc, Bounded.Action.inc]".to_string()
        )]
    );
    let holds = |invariants: &[&str]| {
        let proof = spec.closed_proof(invariants, &states).expect("a proof");
        let ids: Vec<String> = invariants.iter().map(|name| spec.always(name)).collect();
        let ids: Vec<&str> = ids.iter().map(String::as_str).collect();
        let composed = spec.compose_all(&ids, &proof.lean_code);
        let result = runner.verify(&composed.lean_code, Some(Duration::from_mins(5)));
        assert!(
            result.success
                || result
                    .errors
                    .iter()
                    .all(|error| error.data.contains("decide")),
            "{:?}",
            result.errors
        );
        result.success
    };
    assert!(holds(&["most"]));
    assert!(holds(&["most", "never_three"]));
    assert!(!holds(&["most", "below_two"]));
}

fn history(name: &str, text: &str) -> Option<Vec<String>> {
    let runner = runner()?;
    let dir = tempfile::TempDir::new().expect("a temporary directory");
    let path = dir.path().join(format!("{name}.lean"));
    std::fs::write(&path, text).expect("written");
    let spec = LeanSpec::load(&path.to_string_lossy()).expect("the spec loads");
    let result = runner.verify(
        &spec.history().expect("a machine"),
        Some(Duration::from_mins(5)),
    );
    assert!(result.errors.is_empty(), "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    Some(read_learned(&printed))
}

#[test]
fn the_history_of_a_machine_names_what_held_when_a_step_wrote_a_field() {
    let text = "namespace Grab\n\nstructure State where\n  owner : Nat → Option Nat\n  taken : Nat → Bool\n  count : Nat\n\ninductive Action where\n  | grab (i j : Nat)\n\ndef init : State := ⟨fun _ => none, fun _ => false, 0⟩\n\ndef step (s : State) : Action → State\n  | .grab i j => if s.taken i = false then\n      { s with owner := fun k => if k = i then some j else s.owner k,\n               taken := fun k => if k = i then true else s.taken k,\n               count := s.count + 1 } else s\n\ndef owned (s : State) : Prop := ∀ k j, s.owner k = some j → s.taken k = true\n\nend Grab\n";
    let Some(learned) = history("Grab", text) else {
        return;
    };
    assert_eq!(
        learned,
        [
            "∀ (k0 j : Nat), s.owner k0 = Option.some j → s.taken k0 = Bool.true",
            "∀ (k0 : Nat), s.taken k0 = Bool.true → ∃ (j : Nat), s.owner k0 = Option.some j",
        ]
    );
}

#[test]
fn a_guard_that_finds_no_entry_means_that_the_history_holds_one_write() {
    let text = "namespace Vote\n\nstructure State where\n  voted : Nat → Nat → Bool\n  asked : Nat → Bool\n  won : Nat → Bool\n\ninductive Action where\n  | ask (c : Nat)\n  | vote (n c : Nat)\n  | win (c n : Nat)\n\ndef init : State := ⟨fun _ _ => false, fun _ => false, fun _ => false⟩\n\nopen Classical in\nnoncomputable def step (s : State) : Action → State\n  | .ask c => { s with asked := fun x => if x = c then true else s.asked x }\n  | .vote n c => if ∀ w, s.voted n w = false then\n      { s with voted := fun x y => if x = n ∧ y = c then true else s.voted x y } else s\n  | .win c n => if s.asked c = true ∧ s.voted n c = true then\n      { s with won := fun x => if x = c then true else s.won x } else s\n\ndef once (s : State) : Prop := ∀ n a b, s.voted n a = true → s.voted n b = true → a = b\n\nend Vote\n";
    let Some(learned) = history("Vote", text) else {
        return;
    };
    assert_eq!(
        learned,
        [
            "∀ (k0 a0 b0 : Nat), s.voted k0 a0 = Bool.true → s.voted k0 b0 = Bool.true → a0 = b0",
            "∀ (k0 : Nat), s.won k0 = Bool.true → ∃ (n : Nat), s.asked k0 = Bool.true ∧ s.voted n k0 = Bool.true",
            "∀ (k0 : Nat), s.won k0 = Bool.true → s.asked k0 = Bool.true",
        ]
    );
}
