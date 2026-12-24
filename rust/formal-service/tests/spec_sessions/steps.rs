//! The step that breaks an invariant.

use super::*;

const CYCLE: &str = "namespace Cycle\n\ninductive Action where\n  | inc\n  | reset\n\nstructure State where\n  count : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨if s.count = 2 then 0 else s.count + 1⟩\n  | .reset => ⟨0⟩\n\ndef count_at_most_two : State → Prop := fun s => s.count ≤ 2\n\ndef count_is_not_five : State → Prop := fun s => s.count ≠ 5\n\nend Cycle\n";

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
