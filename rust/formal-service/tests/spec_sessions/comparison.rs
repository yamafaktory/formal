//! The comparison of a spec with its code, and the counterexamples of its properties.

use super::*;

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
fn the_code_of_a_machine_replays_each_action_in_each_state_and_a_difference_names_it() {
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
            serde_json::json!(["reset"]),
            serde_json::json!(["inc", "inc"]),
            serde_json::json!(["inc", "reset"]),
            serde_json::json!(["inc", "inc", "inc"]),
            serde_json::json!(["inc", "inc", "reset"])
        ]
    );
    let states = |counts: &[u64]| -> Vec<serde_json::Value> {
        counts
            .iter()
            .map(|count| serde_json::json!({ "count": count }))
            .collect()
    };
    let matched = session
        .compare(
            &cache,
            &[("Bounded.run".to_string(), states(&[0, 1, 0, 2, 0, 2, 0]))],
        )
        .expect("the machine is compared");
    assert_eq!(matched.matched, ["Bounded.run"]);
    let differed = session
        .compare(
            &cache,
            &[("Bounded.run".to_string(), states(&[0, 1, 0, 3, 0, 2, 0]))],
        )
        .expect("the machine is compared");
    let [difference] = differed.differed.as_slice() else {
        panic!("one difference, got {:?}", differed.differed);
    };
    assert_eq!(difference.input, serde_json::json!(["inc", "inc"]));
    assert_eq!(difference.spec, serde_json::json!({ "count": 2 }));
    assert_eq!(difference.code, serde_json::json!({ "count": 3 }));
}

const OUTBOX: &str = "namespace Outbox\n\ninductive Action where\n  | send\n  | wait\n  | restart\n\nstructure State where\n  waiting : Bool\n  attempt : Nat\n\ndef init : State := ⟨false, 0⟩\n\n/-- code: src/outbox.rs step -/\ndef step (s : State) : Action → State\n  | .send => ⟨true, 0⟩\n  | .wait | .restart => if s.waiting then ⟨false, 1⟩ else s\n\ndef first_attempt : State → Prop := fun s => s.attempt ≤ 1\n\nend Outbox\n";

#[test]
fn a_restart_that_the_model_treats_as_a_wait_still_reaches_the_code() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("Outbox.lean");
    fs::write(&path, OUTBOX).expect("written");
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
    let answers = |lost_by_restart: u64| -> Vec<serde_json::Value> {
        replay
            .inputs
            .iter()
            .map(|run| {
                let (mut waiting, mut attempt) = (false, 0);
                for action in run.as_array().expect("a run of actions") {
                    if action == "send" {
                        (waiting, attempt) = (true, 0);
                    } else if waiting {
                        let lost = if action == "restart" {
                            lost_by_restart
                        } else {
                            0
                        };
                        (waiting, attempt) = (false, 1 + lost);
                    }
                }
                serde_json::json!({ "waiting": waiting, "attempt": attempt })
            })
            .collect()
    };
    let compare = |answers| {
        session
            .compare(&cache, &[("Outbox.run".to_string(), answers)])
            .expect("the machine is compared")
    };
    assert_eq!(compare(answers(0)).matched, ["Outbox.run"]);
    let differed = compare(answers(1)).differed;
    let first = differed.first().map(|difference| &difference.input);
    assert_eq!(first, Some(&serde_json::json!(["send", "restart"])));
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
            serde_json::json!({ "text": "" }),
            serde_json::json!({ "text": "aa" }),
            serde_json::json!({ "text": "" }),
            serde_json::json!({ "text": "aa" }),
            serde_json::json!({ "text": "" })
        ]
    );
}
