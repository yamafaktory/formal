//! Sessions on a Lean spec, checked by a real Lean.

use std::{
    fs,
    path::{
        Path,
        PathBuf,
    },
    time::Duration,
};

use formal_core::{
    hints::Table,
    lean_spec::{
        Clauses,
        LeanSpec,
        read_learned,
    },
};
use formal_lean::run::Runner;
use formal_service::{
    cache::ProofCache,
    checker::{
        Checker,
        Outcome,
        Submission,
    },
    session::{
        CompareError,
        Origin,
        Sessions,
        Step,
        check_traces,
        dead_ends,
        rejection,
    },
};
use tempfile::TempDir;

const DEMO: &str = include_str!("../../../tests/fixtures/lean_spec/Demo.lean");

fn runner() -> Option<Runner> {
    let runner = Runner::from_env();
    let project = &runner.paths().lean_project_dir;
    (project.join("lakefile.toml").is_file() && project.join(".lake").is_dir()).then_some(runner)
}

fn repository() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn load(path: &Path) -> LeanSpec {
    LeanSpec::load(&path.to_string_lossy()).expect("the spec loads")
}

fn demo_with(dir: &TempDir, extra: &str) -> LeanSpec {
    let path = dir.path().join("Demo.lean");
    fs::write(
        &path,
        DEMO.replace("end Demo", &format!("{extra}\n\nend Demo")),
    )
    .expect("written");
    load(&path)
}

struct Checked {
    outcomes: Vec<Outcome>,
    accepted: Vec<(String, String)>,
}

fn check(runner: &Runner, dir: &TempDir, spec: LeanSpec, proofs: &[(String, String)]) -> Checked {
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let table = Table::shipped().expect("the shipped table is valid");
    let session = Sessions::default()
        .open_spec(runner, &cache, spec)
        .expect("Lean evaluates the spec");
    let mut session = session.lock().expect("a fresh session");
    let outcomes = session
        .check(&Checker::new(runner, table), &cache, proofs)
        .expect("every property is registered");
    let mut accepted: Vec<(String, String)> = session.verified.clone().into_iter().collect();
    accepted.sort();
    Checked { outcomes, accepted }
}

fn name<'a>(spec: &LeanSpec, id: &'a str) -> &'a str {
    id.strip_prefix(&format!("{}.", spec.namespace))
        .expect("an id is under the spec's namespace")
}

fn proof(id: &str, lean: &str) -> Vec<(String, String)> {
    vec![(id.to_string(), lean.to_string())]
}

fn specs() -> Vec<LeanSpec> {
    let mut paths: Vec<PathBuf> = fs::read_dir(repository().join("spec"))
        .expect("the specs are listable")
        .map(|entry| entry.expect("the entry is readable").path())
        .filter(|path| {
            path.extension()
                .is_some_and(|extension| extension == "lean")
        })
        .collect();
    paths.sort();
    paths.iter().map(|path| load(path)).collect()
}

fn proof_path(spec: &LeanSpec, id: &str) -> PathBuf {
    spec.proof_path(&repository().join("proofs"), id)
}

const UNRUNNABLE: &str = "namespace Part\n\n/-- code: part.py halve -/\npartial def halve (n : Nat) : Nat := if n < 2 then n else halve (n - 2)\n\ndef halve.inputs : List Nat := [0, 1, 2, 3]\n\n/-- code: part.py count -/\ndef count (n : Nat) : Nat := Id.run do\n  let mut i := 0\n  while i < n do\n    i := i + 1\n  return i\n\ndef count.inputs : List Nat := [0, 1, 2, 3]\n\ndef count_zero : Prop := count 0 = 0\n\nend Part\n";

#[test]
fn a_change_formal_cannot_run_leaves_the_comparison_to_the_drawn_inputs() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Part.lean");
    fs::write(&path, UNRUNNABLE).expect("written");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let session = Sessions::default()
        .open_spec(&runner, &cache, load(&path))
        .expect("Lean evaluates the spec");
    let session = session.lock().expect("a fresh session");
    let compared: Vec<(&str, Option<&Vec<u32>>)> = session
        .evaluated
        .iter()
        .map(|evaluated| (evaluated.function.as_str(), evaluated.same.as_ref()))
        .collect();
    assert_eq!(compared, [("Part.halve", None), ("Part.count", None)]);
    let spec = load(&path);
    for evaluated in &session.evaluated {
        let entry: serde_json::Value = cache
            .load(&spec.answers_key(&evaluated.function))
            .expect("the answers are cached");
        assert_eq!(entry["found"]["function"], evaluated.function);
        assert_eq!(
            entry["found"]["answers"],
            serde_json::json!(evaluated.answers)
        );
        assert!(
            entry["until"].is_u64(),
            "a change of count never ends: {entry}"
        );
    }
}

#[test]
fn every_proof_of_every_spec_holds() {
    let Some(runner) = runner() else {
        return;
    };
    let mut failed = Vec::new();
    for spec in specs() {
        let proofs: Vec<(String, String)> = spec
            .properties
            .iter()
            .map(|id| {
                (
                    id.clone(),
                    fs::read_to_string(proof_path(&spec, id)).expect("the proof is readable"),
                )
            })
            .collect();
        let dir = TempDir::new().expect("a temporary directory");
        let checked = check(&runner, &dir, spec, &proofs);
        assert_eq!(checked.outcomes.len(), proofs.len());
        failed.extend(
            checked
                .outcomes
                .iter()
                .filter(|outcome| !outcome.verified())
                .map(|outcome| format!("{}: {}", outcome.id, outcome.error)),
        );
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

#[test]
fn every_proof_answers_a_property_of_its_spec() {
    let mut orphans = Vec::new();
    for spec in specs() {
        let names: Vec<&str> = spec.properties.iter().map(|id| name(&spec, id)).collect();
        orphans.extend(
            fs::read_dir(repository().join("proofs").join(&spec.namespace))
                .expect("the proofs are listable")
                .map(|entry| entry.expect("the entry is readable").path())
                .filter(|path| {
                    path.extension().is_none_or(|extension| extension != "lean")
                        || path
                            .file_stem()
                            .is_none_or(|stem| !names.iter().any(|name| stem == *name))
                })
                .map(|path| path.display().to_string()),
        );
    }
    assert!(
        orphans.is_empty(),
        "these proofs answer no property of their spec: {}",
        orphans.join(", ")
    );
}

const DIES: &str = "namespace Mid\n\ndef deep : Nat → Nat\n  | 0 => 0\n  | n + 1 => deep n + 1\n\ninductive Tree where\n  | leaf\n  | node (l : Tree) (n : Nat) (r : Tree)\n\ndef Tree.size : Tree → Nat\n  | .leaf => 0\n  | .node l _ r => l.size + 1 + r.size\n\ndef before : Prop := ∀ n : Nat, n < 4\n\ndef crash : Prop := ∀ n : Nat, deep (3000000 + n) = 3000000 + n\n\ndef small : Prop := ∀ n : Nat, n < 5\n\ndef tree : Prop := ∀ t : Tree, t.size < 2\n\nend Mid\n";

#[test]
fn a_property_that_kills_lean_costs_no_other_property_its_counterexample() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("Mid.lean");
    fs::write(&path, DIES).expect("written");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let found = formal_service::session::search(&runner, &cache, &load(&path));
    let refuted: Vec<&str> = found.refuted.iter().map(|one| one.id.as_str()).collect();
    assert_eq!(refuted, ["Mid.before", "Mid.small", "Mid.tree"]);
    let lost: Vec<&str> = found.unsearched.iter().map(|one| one.id.as_str()).collect();
    assert_eq!(lost, ["Mid.crash"]);
}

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
                "../../../tests/fixtures/cheats/proofs/",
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
    let spec = include_str!("../../../tests/fixtures/cheats/Cheat.lean");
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

#[test]
fn a_failed_tactic_is_recovered_and_the_proof_is_kept_without_the_spec() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    let lean = "import Mathlib\n\nnamespace Demo\n\ntheorem two.holds : two := by\n  exact Nat.lt_irrefl 0\n\nend Demo\n";
    let checked = check(
        &runner,
        &dir,
        demo_with(&dir, "def two : Prop := 1 + 1 = 2"),
        &proof("Demo.two", lean),
    );
    let outcome = checked.outcomes.first().expect("one outcome");
    assert!(outcome.verified(), "{}", outcome.error);
    assert!(outcome.recovered);
    let (_, accepted) = checked.accepted.first().expect("one accepted proof");
    assert!(!accepted.contains("def double"), "{accepted}");
    assert!(accepted.contains("theorem two.holds"), "{accepted}");
}

#[test]
fn a_property_of_a_core_spec_is_recovered_through_its_definitions() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    let lean = "namespace Demo\n\ntheorem double_even.holds : double_even := by\n  exact Nat.lt_irrefl 0\n\nend Demo\n";
    let checked = check(
        &runner,
        &dir,
        demo_with(&dir, ""),
        &proof("Demo.double_even", lean),
    );
    let outcome = checked.outcomes.first().expect("one outcome");
    assert!(outcome.verified(), "{}", outcome.error);
    assert!(outcome.recovered);
}

#[test]
fn a_property_that_needs_mathlib_is_recovered_through_its_definitions() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    let lean = "import Mathlib\n\nnamespace Demo\n\ntheorem never_negative.holds : never_negative := by\n  exact Nat.lt_irrefl 0\n\nend Demo\n";
    let checked = check(
        &runner,
        &dir,
        demo_with(
            &dir,
            "def discounted (price rate : Int) : Int := price * (1 - rate)\n\n\
             def never_negative : Prop :=\n  \
             ∀ price rate : Int, 0 ≤ price → 0 ≤ rate → rate ≤ 1 → 0 ≤ discounted price rate",
        ),
        &proof("Demo.never_negative", lean),
    );
    let outcome = checked.outcomes.first().expect("one outcome");
    assert!(outcome.verified(), "{}", outcome.error);
    assert!(outcome.recovered);
}

#[test]
fn formal_proves_a_property_without_a_proof_and_leaves_the_rest_as_work() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let table = Table::shipped().expect("the shipped table is valid");
    let spec = demo_with(
        &dir,
        "def wrap (input : Int × Int) : Int := Int.fmod input.1 input.2\n\n\
         def in_range : Prop :=\n  \
         ∀ index size : Int, 0 < size → 0 ≤ wrap (index, size) ∧ wrap (index, size) < size",
    );
    let session = Sessions::default()
        .open_spec(&runner, &cache, spec)
        .expect("Lean evaluates the spec");
    let mut session = session.lock().expect("a fresh session");
    let ids = ["Demo.double_even".to_string(), "Demo.in_range".to_string()];
    let proved = session.prove(&Checker::new(&runner, table), &cache, &ids);
    let proved: Vec<&str> = proved.iter().map(|outcome| outcome.id.as_str()).collect();
    assert_eq!(proved, ["Demo.double_even"]);
    assert!(session.recovered.contains(&"Demo.double_even".to_string()));
    assert!(!session.verified.contains_key("Demo.in_range"));
}

#[test]
fn a_definition_named_after_sorry_does_not_fail_the_tactics() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let table = Table::shipped().expect("the shipped table is valid");
    let spec = demo_with(&dir, "def a_sorry_warning : Nat := 1");
    let session = Sessions::default()
        .open_spec(&runner, &cache, spec.clone())
        .expect("Lean evaluates the spec");
    let mut session = session.lock().expect("a fresh session");
    let proved = session.prove(
        &Checker::new(&runner, table),
        &cache,
        &["Demo.double_even".to_string()],
    );
    assert_eq!(proved.len(), 1, "{proved:?}");
    let again = Sessions::default()
        .open_spec(&runner, &cache, spec)
        .expect("Lean evaluates the spec");
    let again = again.lock().expect("a fresh session");
    assert_eq!(again.origin("Demo.double_even"), Origin::Cache);
}

#[test]
fn a_property_over_any_universe_can_be_proved() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    let lean = "/- A proof with a header, as Mathlib writes them. -/\nimport Mathlib\n\nnamespace Demo\n\ntheorem map_id.holds : map_id := by\n  intro α l\n  simp\n\nend Demo\n";
    let checked = check(
        &runner,
        &dir,
        demo_with(
            &dir,
            "universe u\n\ndef map_id : Prop := ∀ (α : Type u) (l : List α), l.map id = l",
        ),
        &proof("Demo.map_id", lean),
    );
    let outcome = checked.outcomes.first().expect("one outcome");
    assert!(outcome.verified(), "{}", outcome.error);
}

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

const BOUNDED: &str = "namespace Bounded\n\ninductive Action where\n  | inc\n  | reset\n\nstructure State where\n  count : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨min (s.count + 1) 2⟩\n  | .reset => ⟨0⟩\n\ndef count_at_most_two : State → Prop := fun s => s.count ≤ 2\n\ndef count_below_two : State → Prop := fun s => s.count < 2\n\nend Bounded\n";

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
fn the_proofs_an_agent_wrote_for_four_protocols_hold() {
    let Some(runner) = runner() else { return };
    let dir = TempDir::new().expect("a temporary directory");
    for (folder, property) in [
        ("ic3syn", "PaxosEpr.safety.always"),
        ("ic3syn", "MongoLoglessDynamicRaft.safety.always"),
        ("protocols", "AtomicBakery.mutual_exclusion.always"),
        ("protocols", "AlternatingBit.values_from_sender.always"),
    ] {
        let folder = repository().join("bench").join(folder);
        let (machine, name) = property.split_once('.').expect("a namespace");
        let lean = fs::read_to_string(folder.join(format!("proofs/{machine}/{name}.lean")))
            .expect("a proof");
        let checked = check(
            &runner,
            &dir,
            load(&folder.join(format!("{machine}.lean"))),
            &proof(property, &lean),
        );
        let [outcome] = checked.outcomes.as_slice() else {
            panic!("one outcome, got {}", checked.outcomes.len());
        };
        assert!(outcome.verified(), "{machine}: {}", outcome.error);
    }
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

#[test]
fn the_layered_bound_reaches_every_list_of_ten_actions() {
    let Some(runner) = runner() else { return };
    let machine = repository().join("tests/fixtures/machines/RicartAgrawalaSafety.lean");
    let spec = load(&machine);
    let table = Table::shipped().expect("the shipped table is valid");
    let bound = Checker::new(&runner, table).symbolic(&spec, "mutex");
    assert_eq!((bound.found, bound.by_lean), (10, true));
}

#[test]
fn an_invariant_of_a_machine_holds_in_every_reachable_state_and_a_false_one_never_does() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("Bounded.lean");
    fs::write(&path, BOUNDED).expect("written");
    let spec = load(&path);
    assert_eq!(
        spec.properties,
        [
            "Bounded.count_at_most_two.always",
            "Bounded.count_below_two.always"
        ]
    );
    let holds = "namespace Bounded\n\ntheorem count_at_most_two.always.holds : count_at_most_two.always := by\n  unfold count_at_most_two.always run\n  have key : ∀ (actions : List Action) (s : State), count_at_most_two s →\n      count_at_most_two (actions.foldl step s) := by\n    intro actions\n    induction actions with\n    | nil => intro s h; exact h\n    | cons a rest ih =>\n      intro s h\n      apply ih\n      cases a <;> simp [step, count_at_most_two] at * <;> omega\n  intro actions\n  exact key actions init (by simp [count_at_most_two, init])\n\nend Bounded\n";
    let wrong = "namespace Bounded\n\ntheorem count_below_two.always.holds : count_below_two.always := by\n  unfold count_below_two.always run count_below_two\n  intro actions\n  omega\n\nend Bounded\n";
    let checked = check(
        &runner,
        &dir,
        spec,
        &[
            (
                "Bounded.count_at_most_two.always".to_string(),
                holds.to_string(),
            ),
            (
                "Bounded.count_below_two.always".to_string(),
                wrong.to_string(),
            ),
        ],
    );
    let verified: Vec<&str> = checked
        .outcomes
        .iter()
        .filter(|outcome| outcome.verified())
        .map(|outcome| outcome.id.as_str())
        .collect();
    assert_eq!(
        verified,
        ["Bounded.count_at_most_two.always"],
        "{:?}",
        checked
            .outcomes
            .iter()
            .map(|outcome| &outcome.error)
            .collect::<Vec<_>>()
    );
}

fn lock(guard: &str, extra: &str) -> String {
    format!(
        "import Formal.Temporal\n\nnamespace Lock\n\nstructure State where\n  holder : Option Nat\n  waiting : Nat\n\ninductive Action where\n  | request\n  | acquire\n\ndef init : State := ⟨none, 0⟩\n\ndef step (s : State) : Action → State\n  | .request => {{ s with waiting := if s.waiting < 3 then s.waiting + 1 else 3 }}\n  | .acquire => if {guard} ∧ s.holder = none then ⟨some 1, s.waiting - 1⟩ else s\n\ndef held : Prop := Temporal.reachable init step (fun s => s.holder = some 1)\n{extra}\nend Lock\n"
    )
}

fn reach(text: &str, check: impl Fn(&formal_service::session::Session, &[String])) {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("Lock.lean");
    fs::write(&path, text).expect("written");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let table = Table::shipped().expect("the table parses");
    for _ in 0..2 {
        let session = Sessions::default()
            .open_spec(&runner, &cache, load(&path))
            .expect("the spec compares nothing");
        let mut session = session.lock().expect("a fresh session");
        session.prove(
            &Checker::new(&runner, table),
            &cache,
            &["Lock.held".to_string()],
        );
        let verified: Vec<String> = session.verified.keys().cloned().collect();
        check(&session, &verified);
    }
}

#[test]
fn a_state_some_run_reaches_is_proved_by_its_trace() {
    reach(&lock("1 < s.waiting", ""), |session, verified| {
        assert_eq!(
            session.reached[0].trace,
            "[Lock.Action.request, Lock.Action.request, Lock.Action.acquire]"
        );
        assert_eq!(verified, ["Lock.held"]);
        assert_eq!(session.idle, []);
    });
}

#[test]
fn a_state_no_run_reaches_is_refuted_and_its_idle_action_named() {
    reach(&lock("5 < s.waiting", ""), |session, verified| {
        assert_eq!(session.refuted[0].id, "Lock.held");
        assert_eq!(
            session.refuted[0].counterexample,
            ["all 4 reachable states"]
        );
        assert_eq!(session.idle.len(), 1);
        assert_eq!(session.idle[0].action, "Lock.Action.acquire");
        assert_eq!(verified, <[String; 0]>::default());
    });
}

#[test]
fn a_walk_cut_at_its_depth_refutes_no_reachability() {
    reach(
        &lock("2 < s.waiting", "\ndef depth : Nat := 2\n"),
        |session, verified| {
            assert_eq!(session.refuted, []);
            assert_eq!(session.unreached[0].id, "Lock.held");
            assert_eq!(session.unreached[0].depth, 2);
            assert_eq!(session.idle.len(), 1);
            assert_eq!(verified, <[String; 0]>::default());
        },
    );
}

#[test]
fn an_action_that_moves_only_the_last_layer_is_not_idle() {
    reach(
        &lock("1 < s.waiting", "\ndef depth : Nat := 2\n"),
        |session, _| assert_eq!(session.idle, []),
    );
    reach(
        &lock("1 < s.waiting", "\ndef depth : Nat := 0\n"),
        |session, _| assert_eq!(session.idle.len(), 1),
    );
}

#[test]
fn a_goal_that_means_something_else_after_the_spec_gets_no_answer() {
    let shadowed = "import Formal.Temporal\n\ndef big (n : Nat) : Bool := n == 1\n\nnamespace Lock\n\ninductive Action where\n  | up\n\ndef init : Nat := 0\n\ndef step (n : Nat) : Action → Nat\n  | .up => if n < 3 then n + 1 else n\n\ndef held : Prop := Temporal.reachable init step (fun s => big s = true)\n\ndef big (n : Nat) : Bool := n > 100\n\nend Lock\n";
    reach(shadowed, |session, _| {
        assert_eq!(session.refuted, []);
        assert_eq!(session.reached, []);
        assert_eq!(session.unreached, []);
    });
}

#[test]
fn states_that_only_a_custom_equality_merges_refute_nothing() {
    let merged = "import Formal.Temporal\n\nnamespace Lock\n\ndef Mod : Type := Nat\n\ninstance : BEq Mod := ⟨fun a b => Nat.mod a 2 == Nat.mod b 2⟩\n\ninstance : Hashable Mod := ⟨fun a => hash (Nat.mod a 2)⟩\n\ninductive Action where\n  | up\n\nstructure State where\n  m : Mod\n\ndef init : State := ⟨(0 : Nat)⟩\n\ndef step (s : State) : Action → State\n  | .up => if Nat.ble 4 s.m then s else ⟨Nat.succ s.m⟩\n\ndef held : Prop := Temporal.reachable init step (fun s => Nat.beq s.m 3 = true)\n\nend Lock\n";
    reach(merged, |session, _| assert_eq!(session.refuted, []));
}

#[test]
fn a_trace_proves_a_goal_that_quantifies_and_a_spec_left_open() {
    for text in [
        lock("1 < s.waiting", "").replace(
            "s.holder = some 1)",
            "∀ n ∈ [s.waiting], n = 1 → s.holder = some 1)",
        ),
        lock("1 < s.waiting", "").replace("\nend Lock\n", "\n"),
    ] {
        reach(&text, |_, verified| assert_eq!(verified, ["Lock.held"]));
    }
}

#[test]
fn a_walk_over_samples_refutes_no_reachability() {
    let sampled = "import Formal.Temporal\n\nnamespace Lock\n\ninductive Action where\n  | add (n : Nat)\n\ndef Action.samples : List Action := [.add 2]\n\ndef init : Nat := 0\n\ndef step (s : Nat) : Action → Nat\n  | .add n => if s < 4 then s + n else s\n\ndef held : Prop := Temporal.reachable init step (fun s => s = 3)\n\nend Lock\n";
    reach(sampled, |session, _| {
        assert_eq!(session.refuted, []);
        assert_eq!(session.unreached[0].id, "Lock.held");
    });
}

#[test]
fn opening_a_session_on_a_machine_explores_it_to_its_depth() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("Bounded.lean");
    fs::write(&path, BOUNDED).expect("written");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let session = Sessions::default()
        .open_spec(&runner, &cache, load(&path))
        .expect("the spec compares nothing");
    let session = session.lock().expect("a fresh session");
    let bounded: Vec<(&str, u32, u32)> = session
        .bounded
        .iter()
        .map(|bound| (bound.id.as_str(), bound.depth, bound.states))
        .collect();
    assert_eq!(bounded, [("Bounded.count_at_most_two.always", 10, 3)]);
    let refuted: Vec<(&str, &[String])> = session
        .refuted
        .iter()
        .map(|refutation| (refutation.id.as_str(), refutation.counterexample.as_slice()))
        .collect();
    assert_eq!(
        refuted,
        [(
            "Bounded.count_below_two.always",
            &["actions := [Bounded.Action.inc, Bounded.Action.inc]".to_string()][..]
        )]
    );
}

type Bounds = Vec<(String, u32, u32)>;

type Refutations = Vec<(String, Vec<String>)>;

fn explored(runner: &Runner, text: &str) -> (Bounds, Refutations) {
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("Explored.lean");
    fs::write(&path, text).expect("written");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let session = Sessions::default()
        .open_spec(runner, &cache, load(&path))
        .expect("the spec compares nothing");
    let session = session.lock().expect("a fresh session");
    (
        session
            .bounded
            .iter()
            .map(|bound| (bound.id.clone(), bound.depth, bound.states))
            .collect(),
        session
            .refuted
            .iter()
            .map(|refutation| (refutation.id.clone(), refutation.counterexample.clone()))
            .collect(),
    )
}

#[test]
fn the_exploration_answers_every_shape_of_machine_it_reads() {
    let Some(runner) = runner() else {
        return;
    };
    let gap = BOUNDED
        .replace("  | reset\n", "  | reset\n\n  | jump\n")
        .replace("  | .reset => ⟨0⟩", "  | .reset => ⟨0⟩\n  | .jump => ⟨5⟩")
        .replace(
            "def count_below_two : State → Prop := fun s => s.count < 2\n\n",
            "",
        );
    assert_eq!(
        explored(&runner, &gap).1,
        [(
            "Bounded.count_at_most_two.always".to_string(),
            vec!["actions := [Bounded.Action.jump]".to_string()]
        )]
    );

    let sampled = BOUNDED
        .replace("  | inc\n", "  | add (n : Nat)\n")
        .replace("  | .inc => ⟨min (s.count + 1) 2⟩", "  | .add n => ⟨min (s.count + n) 2⟩")
        .replace(
            "end Bounded",
            "def Action.samples : List Action := [.add 1, .add 2, .reset]\n\ndef depth : Nat := 3\n\nend Bounded",
        );
    let (bounded, refuted) = explored(&runner, &sampled);
    assert_eq!(
        bounded,
        [("Bounded.count_at_most_two.always".to_string(), 3, 3)]
    );
    assert_eq!(
        refuted,
        [(
            "Bounded.count_below_two.always".to_string(),
            vec!["actions := [Bounded.Action.add 2]".to_string()]
        )]
    );

    let false_at_init = BOUNDED.replace("def init : State := ⟨0⟩", "def init : State := ⟨3⟩");
    let refuted = explored(&runner, &false_at_init).1;
    assert!(
        refuted.contains(&(
            "Bounded.count_below_two.always".to_string(),
            vec!["actions := []".to_string()]
        )),
        "{refuted:?}"
    );

    let wide = "namespace Wide\n\ninductive Action where\n  | a\n  | b\n  | c\n  | d\n  | e\n  | f\n\nstructure State where\n  history : List Nat\n\ndef init : State := ⟨[]⟩\n\ndef step (s : State) : Action → State\n  | .a => ⟨0 :: s.history⟩\n  | .b => ⟨1 :: s.history⟩\n  | .c => ⟨2 :: s.history⟩\n  | .d => ⟨3 :: s.history⟩\n  | .e => ⟨4 :: s.history⟩\n  | .f => ⟨5 :: s.history⟩\n\ndef short : State → Prop := fun s => s.history.length ≤ 20\n\ndef small : State → Prop := fun s => s.history.all (· < 6)\n\nend Wide\n";
    let (bounded, refuted) = explored(&runner, wide);
    let [(id, depth, states)] = bounded.as_slice() else {
        panic!("one bound, got {bounded:?}");
    };
    assert_eq!(id, "Wide.small.always");
    assert!(*depth < 10 && *states > 100_000, "{bounded:?}");
    let [(id, counterexample)] = refuted.as_slice() else {
        panic!("one refutation, got {refuted:?}");
    };
    assert_eq!(id, "Wide.short.always");
    let actions = counterexample[0].matches("Wide.Action.").count();
    assert_eq!(actions, 21, "{counterexample:?}");
}

#[test]
fn the_code_of_a_machine_replays_one_trace_per_state_and_a_difference_names_it() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("Bounded.lean");
    fs::write(
        &path,
        BOUNDED.replace(
            "def step (s : State) : Action → State",
            "/-- code: src/bounded.rs step -/\ndef step (s : State) : Action → State",
        ),
    )
    .expect("written");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let session = Sessions::default()
        .open_spec(&runner, &cache, load(&path))
        .expect("Lean evaluates the traces");
    let session = session.lock().expect("a fresh session");
    let [replay] = session.evaluated.as_slice() else {
        panic!("one compared function, got {:?}", session.evaluated);
    };
    assert_eq!(replay.function, "Bounded.run");
    assert_eq!(replay.code, "src/bounded.rs step");
    assert_eq!(
        replay.inputs,
        [
            serde_json::json!([]),
            serde_json::json!(["inc"]),
            serde_json::json!(["inc", "inc"])
        ]
    );
    let states = |counts: &[u64]| -> Vec<serde_json::Value> {
        counts
            .iter()
            .map(|count| serde_json::json!({ "count": count }))
            .collect()
    };
    let matched = session
        .compare(&cache, &[("Bounded.run".to_string(), states(&[0, 1, 2]))])
        .expect("the machine is compared");
    assert_eq!(matched.matched, ["Bounded.run"]);
    let differed = session
        .compare(&cache, &[("Bounded.run".to_string(), states(&[0, 1, 3]))])
        .expect("the machine is compared");
    let [difference] = differed.differed.as_slice() else {
        panic!("one difference, got {:?}", differed.differed);
    };
    assert_eq!(difference.input, serde_json::json!(["inc", "inc"]));
    assert_eq!(difference.spec, serde_json::json!({ "count": 2 }));
    assert_eq!(difference.code, serde_json::json!({ "count": 3 }));
}

#[test]
fn a_replayed_machine_with_text_in_its_state_and_an_unrelated_type_still_opens() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("Typed.lean");
    fs::write(
        &path,
        "namespace Typed\n\ninductive Action where\n  | a\n  | clear\n\nstructure State where\n  text : List Char\n\nstructure Config where\n  pick : Nat → Nat\n\ndef init : State := ⟨[]⟩\n\n/-- code: src/typed.rs step -/\ndef step (s : State) : Action → State\n  | .a => ⟨if s.text.length < 2 then 'a' :: s.text else s.text⟩\n  | .clear => ⟨[]⟩\n\ndef short : State → Prop := fun s => s.text.length ≤ 2\n\nend Typed\n",
    )
    .expect("written");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let session = Sessions::default()
        .open_spec(&runner, &cache, load(&path))
        .expect("the unrelated type does not refuse the session");
    let session = session.lock().expect("a fresh session");
    let [replay] = session.evaluated.as_slice() else {
        panic!("one compared function, got {:?}", session.evaluated);
    };
    assert_eq!(
        replay.answers,
        [
            serde_json::json!({ "text": "" }),
            serde_json::json!({ "text": "a" }),
            serde_json::json!({ "text": "aa" })
        ]
    );
}

const CYCLE: &str = "namespace Cycle\n\ninductive Action where\n  | inc\n  | reset\n\nstructure State where\n  count : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨if s.count = 2 then 0 else s.count + 1⟩\n  | .reset => ⟨0⟩\n\ndef count_at_most_two : State → Prop := fun s => s.count ≤ 2\n\ndef count_is_not_five : State → Prop := fun s => s.count ≠ 5\n\nend Cycle\n";

fn departures(
    runner: &Runner,
    cache: &ProofCache,
    spec: &LeanSpec,
    path: &Path,
) -> (usize, Vec<(usize, usize)>) {
    let text = fs::read_to_string(path).expect("readable");
    let traces: Vec<Vec<Step>> = serde_json::from_str(&text).expect("the traces parse");
    let checked = check_traces(runner, cache, spec, &traces).expect("checked");
    assert_eq!(checked.total(), traces.len(), "{checked:?}");
    let departed: Vec<_> = checked
        .departed
        .iter()
        .map(|departure| (departure.trace, departure.step))
        .collect();
    assert_eq!(
        checked.allowed.len() + departed.len(),
        checked.total(),
        "{checked:?}"
    );
    (checked.total(), departed)
}

#[test]
fn the_election_of_etcd_is_proved_and_allows_the_recorded_traces_alone() {
    let Some(runner) = runner() else {
        return;
    };
    let table = Table::shipped().expect("the shipped table is valid");
    let dir = TempDir::new().expect("a temporary directory");
    let fixture = repository().join("tests/fixtures/etcd_raft");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let spec = load(&fixture.join("EtcdElection.lean"));
    let departures = |name| departures(&runner, &cache, &spec, &fixture.join(name));
    assert_eq!(departures("traces.json"), (17, vec![]));
    assert_eq!(
        departures("wrong.json"),
        (6, vec![(0, 10), (1, 9), (2, 4), (3, 9), (4, 11), (5, 10)])
    );

    let session = Sessions::default()
        .open_spec(&runner, &cache, spec)
        .expect("the spec compares nothing");
    let mut session = session.lock().expect("a fresh session");
    let ids: Vec<String> = ["voter", "unique", "backed", "one_leader"]
        .map(|name| format!("EtcdElection.{name}.always"))
        .to_vec();
    session.prove(&Checker::new(&runner, table), &cache, &ids);
    for id in &ids {
        assert!(
            session.verified.contains_key(id.as_str()),
            "{id} is not proved"
        );
    }
}

#[test]
fn the_log_of_etcd_keeps_the_proof_an_agent_wrote_and_allows_the_recorded_traces_alone() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    let fixture = repository().join("tests/fixtures/etcd_raft");
    let spec = load(&fixture.join("EtcdRaft.lean"));
    let id = "EtcdRaft.safe.always";
    let proof = fs::read_to_string(spec.proof_path(&fixture.join("proofs"), id)).expect("readable");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let departures = |name| departures(&runner, &cache, &spec, &fixture.join(name));
    assert_eq!(departures("log_traces.json"), (15, vec![]));
    let steps = [15, 15, 13, 25, 16, 278, 16, 16];
    assert_eq!(
        departures("log_wrong.json"),
        (8, steps.into_iter().enumerate().collect())
    );

    let checked = check(&runner, &dir, spec, &[(id.to_string(), proof)]);
    assert!(checked.outcomes[0].verified(), "{:?}", checked.outcomes[0]);
}

#[test]
fn an_unproved_invariant_comes_with_a_step_that_really_breaks_it() {
    let Some(runner) = runner() else {
        return;
    };
    let table = Table::shipped().expect("the shipped table is valid");
    let dir = TempDir::new().expect("a temporary directory");
    let path = repository().join("tests/fixtures/machines/Election.lean");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let session = Sessions::default()
        .open_spec(&runner, &cache, load(&path))
        .expect("the spec compares nothing");
    let mut session = session.lock().expect("a fresh session");
    let id = "Election.safe.always";
    session.prove(&Checker::new(&runner, table), &cache, &[id.to_string()]);
    assert!(session.verified.is_empty());
    let step = session
        .not_inductive
        .iter()
        .find(|step| step.id == id)
        .expect("a step that breaks the invariant");
    let two_lead = |state: &str| {
        format!(
            "∃ a ∈ List.range 3, ∃ b ∈ List.range 3, a ≠ b ∧ ({state}).role a = .leader ∧ ({state}).role b = .leader ∧ ({state}).term a = ({state}).term b"
        )
    };
    let from = format!("({} : Election.State)", step.state);
    let reached = format!("Election.step {from} ({})", step.action);
    let spec = fs::read_to_string(&path).expect("readable");
    let file = format!(
        "{spec}\nexample : ¬ ({}) := by decide\nexample : {} := by decide\n",
        two_lead(&from),
        two_lead(&reached)
    );
    let fields = ["term", "role", "votedFor"].map(|field| {
        format!(
            "example : ∀ n ∈ List.range 8, ({reached}).{field} n = ({} : Election.State).{field} n := by decide\n",
            step.next
        )
    });
    let file = format!("{file}{}", fields.concat());
    let checked = runner.verify(&file, None);
    assert!(checked.success, "{file}\n{}", checked.output);
}

/// What comes back for the only open invariant of a machine.
enum Broken {
    Nothing,
    Run,
    Step(&'static str),
}

#[test]
fn a_step_comes_back_only_when_it_breaks_the_invariant_of_the_real_machine() {
    let Some(runner) = runner() else {
        return;
    };
    let cases = [
        (
            "C.low",
            Broken::Step("C.step from action 9 = false ∧ C.step from action 0 = true"),
            "namespace C\ndef State := Nat → Bool\ninductive Action where\n  | set (i : Nat)\n  | copy (i j : Nat)\ndef init : State := fun _ => false\ndef step (s : State) (a : Action) : State :=\n  match a with\n  | .set i => if i = 7 then fun j => j == i || s j else s\n  | .copy i j => fun k => if k = j then s i else s k\ndef low (s : State) : Prop := s 0 = true → s 9 = true\nend C\n",
        ),
        (
            "G.room",
            Broken::Nothing,
            "namespace G\nstructure State where\n  free : Nat → Bool\ninductive Action where\n  | use (i : Nat)\ndef init : State := { free := fun _ => true }\ndef step (s : State) (a : Action) : State :=\n  match a with\n  | .use i => { s with free := fun j => j != i && s.free j }\ndef room (s : State) : Prop := ∃ n, ∀ m, n ≤ m → s.free m = true\nend G\n",
        ),
        (
            "P.fine",
            Broken::Step("(P.step from action).bad = true"),
            "namespace P\nstructure State where\n  on : Nat → Bool\n  bad : Bool\ninductive Action where\n  | off (i : Nat)\n  | check\ndef init : State := { on := fun _ => true, bad := false }\ndef step (s : State) (a : Action) : State :=\n  match a with\n  | .off i => if i + i = 0 ∧ s.on (0 + 1) = true then { s with on := fun j => j != i && s.on j } else s\n  | .check => if s.on (0 + 0) || s.on (0 + 1) then s else { s with bad := true }\ndef early (s : State) : Prop := ∀ n, n + n = 0 → ∃ m, m = n ∧ s.on m = true\ndef fine (s : State) : Prop := s.bad = false\nend P\n",
        ),
        (
            "R2.safe",
            Broken::Run,
            "namespace R2\nstructure State where\n  got : Nat → Bool\n  done : Bool\ninductive Action where\n  | get (l : List Nat)\n  | fin\ndef init : State := { got := fun _ => false, done := false }\ndef step (s : State) (a : Action) : State :=\n  match a with\n  | .get l => if l.Nodup ∧ l.length = 2 ∧ l.all (· < 3) then { s with got := fun n => l.contains n || s.got n } else s\n  | .fin => if s.got 0 && s.got 1 && s.got 2 then { s with done := true } else s\ndef safe (s : State) : Prop := s.done = false\nend R2\n",
        ),
        (
            "S.safe",
            Broken::Step("(S.step from action).done = true"),
            "namespace S\nstructure Msg where\n  src : Nat\n  dst : Nat\n  val : Nat\nderiving DecidableEq\nstructure State where\n  got : Nat → Bool\n  done : Bool\ninductive Action where\n  | deliver (ms : List Msg)\n  | fin\ndef init : State := { got := fun _ => false, done := false }\ndef step (s : State) (a : Action) : State :=\n  match a with\n  | .deliver ms => { s with got := fun n => (n != 0 && ms.any (fun m => m.dst == n)) || s.got n }\n  | .fin => if s.got 0 then { s with done := true } else s\ndef safe (s : State) : Prop := s.done = false\nend S\n",
        ),
        (
            "L.fine",
            Broken::Step("¬ L.fine (L.step from action)"),
            "namespace L\ninductive State where\n  | mk (f : Nat → Bool) (n : Nat)\ninductive Action where\n  | off (i : Nat)\n  | check\ndef init : State := .mk (fun _ => true) 0\ndef step (s : State) (a : Action) : State :=\n  match s, a with\n  | .mk f n, .off i => if i = 1 then .mk (fun j => j != i && f j) n else .mk f n\n  | .mk f n, .check => if f 0 then .mk f n else .mk f (n + 1)\ndef fine (s : State) : Prop := match s with | .mk _ n => n = 0\nend L\n",
        ),
        (
            "V.three",
            Broken::Nothing,
            "namespace V\nstructure State where\n  x : Nat\n  y : Nat\nderiving DecidableEq\ninductive Action where\n  | go\ndef init : State := { x := 0, y := 0 }\ndef step (s : State) (_ : Action) : State := { x := s.x + 2 * s.y, y := s.y + 1 }\ndef three (s : State) : Prop := s.x + s.x ≠ 6\ndef helper (s : State) : Prop := s.x + s.x = 2 → s.y = 0\nend V\n",
        ),
        (
            "Fe.clean",
            Broken::Step("(Fe.step from action).bad = true"),
            "namespace Fe\nstructure State where\n  done : Bool\n  bad : Bool\n  x : Nat\n  y : Nat\nderiving DecidableEq, Repr\ninductive Action where\n  | fin (l : List Nat)\n  | go\n  | spoil\nderiving Repr\ndef Action.samples : List Action := [.fin [], .fin [1], .go, .spoil]\ndef init : State := { done := false, bad := false, x := 0, y := 0 }\ndef step (s : State) (a : Action) : State :=\n  match a with\n  | .fin l => if l = [0, 1, 2] then { s with done := true } else s\n  | .go => { s with x := s.x + 2 * s.y, y := s.y + 1 }\n  | .spoil => if s.done && s.x = 3 then { s with bad := true } else s\ndef safe (s : State) : Prop := s.done = false\ndef clean (s : State) : Prop := s.bad = false\nend Fe\n",
        ),
        (
            "Fg.clean",
            Broken::Run,
            "namespace Fg\nstructure State where\n  done : Bool\n  bad : Bool\nderiving DecidableEq, Repr\ninductive Action where\n  | fin (l : List Nat)\n  | spoil\nderiving Repr\ndef Action.samples : List Action := [.fin [], .fin [1], .spoil]\ndef init : State := { done := false, bad := false }\ndef step (s : State) (a : Action) : State :=\n  match a with\n  | .fin l => if l = [0, 1, 2] then { s with done := true } else s\n  | .spoil => if s.done then { s with bad := true } else s\ndef clean (s : State) : Prop := s.bad = false\nend Fg\n",
        ),
        (
            "Art.free",
            Broken::Step("(Art.step from action).bad = true"),
            "namespace Art\nstructure State where\n  used : Nat → Bool\n  on : Bool\n  bad : Bool\ninductive Action where\n  | take (n : Nat)\n  | off (n : Nat)\n  | go\ndef init : State := { used := fun _ => false, on := true, bad := false }\ndef step (s : State) (a : Action) : State :=\n  match a with\n  | .take n => { s with used := fun m => m = n || s.used m }\n  | .off n => if n * n = 3 then { s with on := false } else s\n  | .go => if s.on then s else { s with bad := true }\ndef free (s : State) : Prop := ∃ n, s.used n = false ∧ s.bad = false\nend Art\n",
        ),
        (
            "TInt.fine",
            Broken::Step("(TInt.step from action).bad = true"),
            "namespace TInt\nstructure State where\n  b : Int → Bool\n  x : Nat\n  y : Nat\n  bad : Bool\ninductive Action where\n  | off\n  | tick\n  | go\ndef init : State := { b := fun _ => true, x := 0, y := 0, bad := false }\ndef step (s : State) (a : Action) : State :=\n  match a with\n  | .off => if s.x = 3 then { s with b := fun e => e != 0 && s.b e } else s\n  | .tick => { s with x := s.x + 2 * s.y, y := s.y + 1 }\n  | .go => if s.b 0 then s else { s with bad := true }\ndef fine (s : State) : Prop := s.bad = false\nend TInt\n",
        ),
        (
            "EnumK.fine",
            Broken::Step("(EnumK.step from action).bad = true"),
            "namespace EnumK\ninductive Color where\n  | red\n  | green\nderiving DecidableEq\nstructure State where\n  b : Color → Bool\n  bad : Bool\ninductive Action where\n  | off (c : Color)\n  | go\ndef init : State := { b := fun _ => true, bad := false }\ndef step (s : State) (x : Action) : State :=\n  match x with\n  | .off c => if c = .green ∧ s.b .red = true then { s with b := fun e => e != c && s.b e } else s\n  | .go => if s.b .red then s else { s with bad := true }\ndef early (s : State) : Prop := ∀ c, c = Color.red → ∃ d, d = c ∧ (s.b d = true ∨ s.b d = false)\ndef fine (s : State) : Prop := s.bad = false\nend EnumK\n",
        ),
        (
            "FinS.fine",
            Broken::Step("(FinS.step from action).bad = true"),
            "namespace FinS\nstructure State where\n  g : Nat → Bool\n  p : Fin 3\n  x : Nat\n  y : Nat\n  bad : Bool\ninductive Action where\n  | tick\n  | off\n  | go\ndef init : State := { g := fun _ => true, p := 0, x := 0, y := 0, bad := false }\ndef step (s : State) (a : Action) : State :=\n  match a with\n  | .off => if s.x = 3 then { s with p := 1 } else s\n  | .tick => { s with x := s.x + 2 * s.y, y := s.y + 1 }\n  | .go => if s.p = 1 then { s with bad := true } else s\ndef fine (s : State) : Prop := s.bad = false\nend FinS\n",
        ),
        (
            "Mem.safe",
            Broken::Step("(Mem.step from action).done = true"),
            "namespace Mem\nstructure Msg where\n  src : Nat\n  dst : Nat\n  val : Nat\nderiving DecidableEq\nstructure State where\n  got : Nat → Bool\n  done : Bool\ninductive Action where\n  | deliver (a b c d : List Msg)\n  | fin\ndef init : State := { got := fun _ => false, done := false }\ndef step (s : State) (a : Action) : State :=\n  match a with\n  | .deliver a b c d => { s with got := fun n => (n != 0 && (a ++ b ++ c ++ d).any (fun m => m.dst == n)) || s.got n }\n  | .fin => if s.got 0 then { s with done := true } else s\ndef safe (s : State) : Prop := s.done = false\nend Mem\n",
        ),
    ];
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some((name, expected, text)) =
                    cases.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                {
                    breaks_as_expected(&runner, name, expected, text);
                }
            });
        }
    });
}

fn breaks_as_expected(runner: &Runner, name: &str, expected: &Broken, text: &str) {
    let table = Table::shipped().expect("the shipped table is valid");
    let dir = TempDir::new().expect("a temporary directory");
    let namespace = name.split('.').next().expect("a namespace");
    let path = dir.path().join(format!("{namespace}.lean"));
    fs::write(&path, text).expect("writable");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let spec = load(&path);
    let ids = spec.properties.clone();
    let session = Sessions::default()
        .open_spec(runner, &cache, spec)
        .expect("the spec compares nothing");
    let mut session = session.lock().expect("a fresh session");
    let id = format!("{name}.always");
    session.prove(&Checker::new(runner, table), &cache, &ids);
    let step = session.not_inductive.iter().find(|step| step.id == id);
    let refuted = session.refuted.iter().any(|refuted| refuted.id == id);
    for refuted in &session.refuted {
        assert!(!session.inductive_together.contains(&refuted.id), "{name}");
    }
    match expected {
        Broken::Nothing => assert!(!refuted && step.is_none(), "{name}: {step:?}"),
        Broken::Run => assert!(refuted && step.is_none(), "{name}: {step:?}"),
        Broken::Step(claim) => {
            let step = step.unwrap_or_else(|| panic!("{name} comes without a step"));
            let claim = claim
                .replace("from", &format!("({})", step.state))
                .replace("action", &format!("({})", step.action));
            let file = format!("{text}\nexample : {claim} := by simp [L]\n")
                .replace("[L]", &format!("[{namespace}.step, {name}]"));
            let checked = runner.verify(&file, None);
            assert!(!refuted && checked.success, "{file}\n{}", checked.output);
        }
    }
}

#[test]
fn an_invariant_a_step_breaks_from_an_unreachable_state_comes_back_with_that_state() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("Cycle.lean");
    fs::write(&path, CYCLE).expect("written");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let session = Sessions::default()
        .open_spec(&runner, &cache, load(&path))
        .expect("the spec compares nothing");
    let session = session.lock().expect("a fresh session");
    assert_eq!(session.refuted, []);
    let found: Vec<(&str, &str, &str, &str)> = session
        .not_inductive
        .iter()
        .map(|found| {
            (
                found.id.as_str(),
                found.state.as_str(),
                found.action.as_str(),
                found.next.as_str(),
            )
        })
        .collect();
    assert_eq!(
        found,
        [(
            "Cycle.count_is_not_five.always",
            "{ count := 4 }",
            "Cycle.Action.inc",
            "{ count := 5 }"
        )]
    );
    assert_eq!(
        session.inductive_together,
        [
            "Cycle.count_at_most_two.always",
            "Cycle.count_is_not_five.always"
        ]
    );
}

fn failing(runner: &Runner, name: &str, spec: &str, proofs: &[(&str, &str)]) -> Vec<String> {
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join(format!("{name}.lean"));
    fs::write(&path, spec).expect("written");
    let proofs: Vec<(String, String)> = proofs
        .iter()
        .map(|(id, proof)| (format!("{name}.{id}"), (*proof).to_string()))
        .collect();
    let checked = check(runner, &dir, load(&path), &proofs);
    assert_eq!(checked.outcomes.len(), proofs.len());
    checked
        .outcomes
        .iter()
        .filter(|outcome| !outcome.verified())
        .map(|outcome| outcome.id.clone())
        .collect()
}

#[test]
fn a_spec_proves_safety_and_liveness_with_formal_s_temporal_library() {
    let Some(runner) = runner() else {
        return;
    };
    let live = "import Formal.Temporal\n\nnamespace Live\n\ninductive Action where\n  | inc\n  | reset\n\nstructure State where\n  count : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨min (s.count + 1) 2⟩\n  | .reset => ⟨0⟩\n\ndef count_stays_small : Prop := Temporal.always init step (fun s => s.count ≤ 2)\n\ndef a_fair_reset_empties_the_count : Prop :=\n  Temporal.leadsTo init step (Temporal.fair Action.reset) (fun s => 0 < s.count) (fun s => s.count = 0)\n\ndef a_reset_empties_the_count_without_fairness : Prop :=\n  Temporal.leadsTo init step (fun _ => True) (fun s => 0 < s.count) (fun s => s.count = 0)\n\ndef unfairness_breaks_it : Prop := ¬ a_reset_empties_the_count_without_fairness\n\nend Live\n";
    let always = "namespace Live\n\ntheorem count_stays_small.holds : count_stays_small :=\n  Temporal.always_of_inductive (by simp [init]) (by\n    intro s a h\n    cases a <;> simp [step] <;> omega)\n\nend Live\n";
    let leads = "namespace Live\n\ntheorem a_fair_reset_empties_the_count.holds : a_fair_reset_empties_the_count :=\n  Temporal.leadsTo_of_fair_step Action.reset (fun _ fair => fair) ⟨_, Temporal.fair_constant Action.reset⟩\n    Temporal.always_true\n    (by\n      intro s b _ _ _\n      cases b <;> simp [step] <;> omega)\n    (by\n      intro s _ _ _\n      simp [step])\n\nend Live\n";
    let broken = "namespace Live\n\ntheorem unfairness_breaks_it.holds : unfairness_breaks_it := by\n  unfold unfairness_breaks_it a_reset_empties_the_count_without_fairness Temporal.leadsTo\n  intro ⟨_, leads⟩\n  have positive : ∀ m, 0 < (Temporal.states init step (fun _ => Action.inc) (m + 1)).count := by\n    intro m\n    simp only [Temporal.states, step]\n    omega\n  obtain ⟨m, hm, empty⟩ := leads (fun _ => Action.inc) trivial 1 (by simp [Temporal.states, step, init])\n  have := positive (m - 1)\n  rw [show m - 1 + 1 = m by omega] at this\n  omega\n\nend Live\n";
    let unfair = leads.replace(
        "a_fair_reset_empties_the_count",
        "a_reset_empties_the_count_without_fairness",
    );
    assert_eq!(
        failing(
            &runner,
            "Live",
            live,
            &[
                ("count_stays_small", always),
                ("a_fair_reset_empties_the_count", leads),
                ("a_reset_empties_the_count_without_fairness", &unfair),
                ("unfairness_breaks_it", broken),
            ],
        ),
        ["Live.a_reset_empties_the_count_without_fairness"]
    );
}

#[test]
fn a_decreasing_measure_proves_that_a_fair_drain_empties_the_tank() {
    let Some(runner) = runner() else {
        return;
    };
    let drain = "import Formal.Temporal\n\nnamespace Drain\n\ninductive Action where\n  | drain\n  | wait\n\nstructure State where\n  level : Nat\n\ndef init : State := ⟨3⟩\n\ndef step (s : State) : Action → State\n  | .drain => ⟨s.level - 1⟩\n  | .wait => s\n\ndef a_full_tank_empties : Prop :=\n  Temporal.leadsTo init step (Temporal.fair Action.drain) (fun s => 0 < s.level) (fun s => s.level = 0)\n\ndef the_tank_empties : Prop :=\n  Temporal.eventually init step (Temporal.fair Action.drain) (fun s => s.level = 0)\n\ndef draining_while_waiting_empties_it : Prop :=\n  Temporal.leadsTo init step (fun run => Temporal.fair Action.drain run ∧ Temporal.fair Action.wait run)\n    (fun s => 0 < s.level) (fun s => s.level = 0)\n\nend Drain\n";
    let leads = "namespace Drain\n\ntheorem a_full_tank_empties.holds : a_full_tank_empties :=\n  Temporal.leadsTo_of_measure Action.drain (fun _ fair => fair) ⟨_, Temporal.fair_constant Action.drain⟩\n    Temporal.always_true\n    (fun s => s.level)\n    (by\n      intro s b _ _ _\n      cases b <;> simp [step] <;> omega)\n    (by\n      intro s _ _ _\n      simp [step]\n      omega)\n\nend Drain\n";
    let eventually = "namespace Drain\n\ntheorem the_tank_empties.holds : the_tank_empties :=\n  Temporal.eventually_of_leadsTo (p := fun (s : State) => 0 < s.level) (by simp [init]) a_full_tank_empties.holds\n\nend Drain\n";
    let both = format!("{leads}\n{eventually}");
    let two = leads
        .replace("a_full_tank_empties", "draining_while_waiting_empties_it")
        .replace(
            "(fun _ fair => fair) ⟨_, Temporal.fair_constant Action.drain⟩",
            "(fun _ fair => fair.1)\n    ⟨_, Temporal.fair_cycle Action.drain [Action.wait] Action.drain (by simp),\n      Temporal.fair_cycle Action.drain [Action.wait] Action.wait (by simp)⟩",
        );
    assert_eq!(
        failing(
            &runner,
            "Drain",
            drain,
            &[
                ("a_full_tank_empties", leads),
                ("the_tank_empties", &both),
                ("draining_while_waiting_empties_it", &two),
            ],
        ),
        Vec::<String>::new()
    );
}

#[test]
fn no_temporal_property_holds_for_want_of_a_run() {
    let Some(runner) = runner() else {
        return;
    };
    let empty = "import Formal.Temporal\n\nnamespace Empty\n\ninductive Action where\n\ndef init_breaks_it : Prop :=\n  Temporal.always (1 : Nat) (fun n (_ : Action) => n) (fun n => n = 0)\n\ndef seven_comes_with_no_run : Prop :=\n  Temporal.eventually (1 : Nat) (fun n (_ : Bool) => n) (fun _ => False) (fun n => n = 7)\n\nend Empty\n";
    let no_action = "namespace Empty\n\ntheorem init_breaks_it.holds : init_breaks_it := fun run _ => nomatch run 0\n\nend Empty\n";
    let no_run = "namespace Empty\n\ntheorem seven_comes_with_no_run.holds : seven_comes_with_no_run :=\n  ⟨by simp, fun _ impossible => impossible.elim⟩\n\nend Empty\n";
    assert_eq!(
        failing(
            &runner,
            "Empty",
            empty,
            &[
                ("init_breaks_it", no_action),
                ("seven_comes_with_no_run", no_run),
            ],
        ),
        ["Empty.init_breaks_it", "Empty.seven_comes_with_no_run"]
    );
}

fn liveness_answers(
    runner: &Runner,
    name: &str,
    spec: &str,
) -> (Vec<(String, Vec<String>)>, Vec<String>) {
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join(format!("{name}.lean"));
    fs::write(&path, spec).expect("written");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let session = Sessions::default()
        .open_spec(runner, &cache, load(&path))
        .expect("the spec compares nothing");
    let session = session.lock().expect("a fresh session");
    (
        session
            .refuted
            .iter()
            .map(|refutation| (refutation.id.clone(), refutation.counterexample.clone()))
            .collect(),
        session
            .bounded
            .iter()
            .map(|bound| bound.id.clone())
            .collect(),
    )
}

#[test]
fn a_false_liveness_property_comes_back_with_a_fair_run_that_never_reaches_its_goal() {
    let Some(runner) = runner() else {
        return;
    };
    let live = "import Formal.Temporal\n\nnamespace Live\n\ninductive Action where\n  | inc\n  | reset\n\nstructure State where\n  count : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨min (s.count + 1) 2⟩\n  | .reset => ⟨0⟩\n\ndef a_fair_reset_empties_the_count : Prop :=\n  Temporal.leadsTo init step (Temporal.fair Action.reset) (fun s => 0 < s.count) (fun s => s.count = 0)\n\ndef a_reset_empties_the_count_without_fairness : Prop :=\n  Temporal.leadsTo init step (fun _ => True) (fun s => 0 < s.count) (fun s => s.count = 0)\n\nend Live\n";
    let (refuted, bounded) = liveness_answers(&runner, "Live", live);
    assert_eq!(
        refuted,
        [(
            "Live.a_reset_empties_the_count_without_fairness".to_string(),
            vec![
                "actions := [Live.Action.inc, Live.Action.inc]".to_string(),
                "then forever := [Live.Action.inc]".to_string()
            ]
        )]
    );
    assert_eq!(bounded, ["Live.a_fair_reset_empties_the_count"]);
}

#[test]
fn a_walk_that_stops_inside_a_state_refutes_no_fair_property() {
    let Some(runner) = runner() else {
        return;
    };
    let cut = include_str!("../../../tests/fixtures/fairness/Cut.lean");
    let (refuted, bounded) = liveness_answers(&runner, "Cut", cut);
    assert_eq!((refuted, bounded), (Vec::new(), Vec::new()));
}

#[test]
fn a_group_over_incomplete_samples_leaves_the_other_properties_their_native_walk() {
    let Some(runner) = runner() else {
        return;
    };
    let wide = include_str!("../../../tests/fixtures/fairness/Wide.lean");
    let (refuted, bounded) = liveness_answers(&runner, "Wide", wide);
    let steps = refuted
        .iter()
        .map(|(id, trace)| (id.as_str(), trace.join(" ").matches("Action.").count()));
    assert_eq!(steps.collect::<Vec<_>>(), [("Wide.small.always", 500)]);
    assert_eq!(bounded, Vec::<String>::new());
}

#[test]
fn weak_fairness_leaves_a_door_that_strong_fairness_enters() {
    let Some(runner) = runner() else {
        return;
    };
    let door = include_str!("../../../tests/fixtures/fairness/Door.lean");
    let (refuted, bounded) = liveness_answers(&runner, "Door", door);
    let answer = |name: &str, forever: &str| {
        let forever = format!("then forever := [{forever}]");
        (name.to_string(), vec!["actions := []".to_string(), forever])
    };
    let turning = "Door.Action.turn, Door.Action.turn";
    assert_eq!(
        refuted,
        [
            answer("Door.weak_is_enough", turning),
            answer("Door.turning_is_needed", "Door.Action.enter"),
        ]
    );
    assert_eq!(bounded, ["Door.strong_is_enough"]);
    let proof = include_str!("../../../tests/fixtures/fairness/strong_is_enough.lean");
    let proofs = [
        ("strong_is_enough", proof.to_string()),
        (
            "weak_is_enough",
            proof.replace("strong_is_enough", "weak_is_enough"),
        ),
    ];
    let proofs = proofs
        .each_ref()
        .map(|(name, proof)| (*name, proof.as_str()));
    let left = failing(&runner, "Door", door, &proofs);
    assert_eq!(left, ["Door.weak_is_enough"]);
}

#[test]
fn a_liveness_property_on_a_walk_cut_at_its_depth_gets_no_answer() {
    let Some(runner) = runner() else {
        return;
    };
    let climb = "import Formal.Temporal\n\nnamespace Climb\n\ninductive Action where\n  | up\n\nstructure State where\n  height : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .up => ⟨s.height + 1⟩\n\ndef the_top_comes : Prop :=\n  Temporal.leadsTo init step (Temporal.fair Action.up) (fun s => s.height < 1000) (fun s => s.height = 1000)\n\nend Climb\n";
    let (refuted, bounded) = liveness_answers(&runner, "Climb", climb);
    assert_eq!(refuted, Vec::<(String, Vec<String>)>::new());
    assert_eq!(bounded, Vec::<String>::new());
}

#[test]
fn a_liveness_property_over_thousands_of_states_naming_the_spec_s_own_max_is_bounded() {
    let Some(runner) = runner() else {
        return;
    };
    let climb = "import Formal.Temporal\n\nnamespace Climb\n\ninductive Action where\n  | up\n\nstructure State where\n  height : Nat\n\ndef max : Nat := 5000\n\ndef depth : Nat := 5100\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .up => ⟨min (s.height + 1) max⟩\n\ndef the_top_comes : Prop :=\n  Temporal.leadsTo init step (Temporal.fair Action.up) (fun s => s.height < max) (fun s => s.height = max)\n\nend Climb\n";
    let (refuted, bounded) = liveness_answers(&runner, "Climb", climb);
    assert_eq!(refuted, Vec::<(String, Vec<String>)>::new());
    assert_eq!(bounded, ["Climb.the_top_comes"]);
}

#[test]
fn a_liveness_property_whose_fair_action_the_samples_leave_out_is_not_bounded() {
    let Some(runner) = runner() else {
        return;
    };
    let add = "import Formal.Temporal\n\nnamespace Add\n\ninductive Action where\n  | add (n : Nat)\n  | reset\n\nstructure State where\n  count : Nat\n\ndef Action.samples : List Action := [Action.reset]\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .add n => ⟨min (s.count + n) 3⟩\n  | .reset => ⟨0⟩\n\ndef two_comes : Prop :=\n  Temporal.eventually init step (Temporal.fair (Action.add 1)) (fun s => s.count = 2)\n\nend Add\n";
    let (_, bounded) = liveness_answers(&runner, "Add", add);
    assert_eq!(bounded, Vec::<String>::new());
}

#[test]
fn a_lasso_is_reached_through_other_states_and_takes_every_fair_action_beside_an_invariant() {
    let Some(runner) = runner() else {
        return;
    };
    let mix = "import Formal.Temporal\n\nnamespace Mix\n\ninductive Action where\n  | down\n  | bounce\n\nstructure State where\n  n : Nat\n\ndef init : State := ⟨5⟩\n\ndef step (s : State) : Action → State\n  | .down => ⟨s.n - 1⟩\n  | .bounce => ⟨if s.n = 2 then 3 else s.n - 1⟩\n\ndef at_most_five (s : State) : Prop := s.n ≤ 5\n\ndef a_fair_bounce_empties_it : Prop :=\n  Temporal.leadsTo init step (Temporal.fair Action.bounce) (fun s => s.n = 5) (fun s => s.n = 0)\n\ndef fair_down_and_bounce_empty_it : Prop :=\n  Temporal.eventually init step (fun run => Temporal.fair Action.down run ∧ Temporal.fair Action.bounce run)\n    (fun s => s.n = 0)\n\nend Mix\n";
    let (refuted, bounded) = liveness_answers(&runner, "Mix", mix);
    assert_eq!(
        refuted,
        [
            (
                "Mix.a_fair_bounce_empties_it".to_string(),
                vec![
                    "actions := [Mix.Action.down, Mix.Action.down]".to_string(),
                    "then forever := [Mix.Action.bounce, Mix.Action.bounce]".to_string()
                ]
            ),
            (
                "Mix.fair_down_and_bounce_empty_it".to_string(),
                vec![
                    "actions := [Mix.Action.down, Mix.Action.down]".to_string(),
                    "then forever := [Mix.Action.down, Mix.Action.bounce]".to_string()
                ]
            ),
        ]
    );
    assert_eq!(bounded, ["Mix.at_most_five.always"]);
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
