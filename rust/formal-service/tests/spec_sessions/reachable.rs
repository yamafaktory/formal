//! The states that some run reaches.

use super::*;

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
