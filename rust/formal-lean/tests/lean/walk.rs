//! The walk through the states of a machine.

use formal_core::lean_spec::{
    Explored,
    read_exploration,
};

use super::*;

const EVERY: &str = "import Formal.Temporal\n\nnamespace Every\n\nabbrev State := Fin 3\n\ninductive Action where\n  | inc\n\ndef init : State := ⟨0, by decide⟩\n\ndef step (s : State) : Action → State\n  | .inc => if h : s.val + 1 < 3 then ⟨s.val + 1, h⟩ else s\n\ndef small (s : State) : Prop := s.val < 3\n\ndef top : Prop := Temporal.reachable init step (fun s => s.val = 2)\n\ndef comes : Prop :=\n  Temporal.eventually init step (Temporal.fair Action.inc) (fun s => s.val = 2)\n\ndef settles : Prop := Temporal.stable (fun _ => True) step (fun s => s.val = 2)\n\nend Every\n";

#[test]
fn a_native_walk_answers_every_kind_of_property() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Every.lean");
    fs::write(&path, EVERY).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let mut ids = spec.explorable();
    ids.extend(spec.stepped());
    let ids: Vec<&str> = ids.iter().map(String::as_str).collect();
    assert_eq!(
        ids,
        [
            "Every.small.always",
            "Every.comes",
            "Every.top",
            "Every.settles",
            "Every.step"
        ]
    );
    let program = spec.exploration_program(&ids).expect("a program");
    let ran = runner
        .compute(&program.lean_code, "", Duration::from_mins(2), &|| false)
        .expect("the program builds");
    assert_eq!(ran.code, Some(0), "{}", ran.stderr);
    let records: Vec<&str> = ran.stdout.split('\u{1e}').collect();
    let read = read_exploration(&program, &records);
    let answered: Vec<&str> = read.iter().map(|(id, _)| id.as_str()).collect();
    assert_eq!(answered, ids, "{}", ran.stdout);
    let progress: Vec<&str> = ran.stderr.lines().rev().collect();
    let last = read_exploration(&program, &progress);
    assert_eq!(last, read[..1], "{}", ran.stderr);
}

const COVER: &str = r"namespace Cover

structure State where
  last : Nat
  low : Int
  place : Nat

inductive Action where
  | grow
  | sink
  | move

def init : State := ⟨1, 0, 1⟩

def step (s : State) : Action → State
  | .grow => if s.last < 6 then { s with last := s.last + 1 } else s
  | .sink => if s.low > -3 then { s with low := s.low - 1 } else s
  | .move => { s with place := (s.place + 1) % 5 }

def covered (s : State) : Prop := ∃ l, 1 ≤ l ∧ l ≤ s.last ∧ l = s.place

def above (s : State) : Prop := ∀ i : Int, s.low ≤ i → i < 0 → i ≠ -3

def ordered (s : State) : Prop := ∃ l, l ≤ s.last ∧ ∀ j, l ≤ j → j < s.last → j < 6

def depth : Nat := 20

end Cover
";

#[test]
fn a_walk_decides_an_invariant_over_a_range() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Cover.lean");
    fs::write(&path, COVER).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let ids = spec.explorable();
    let ids: Vec<&str> = ids.iter().map(String::as_str).collect();
    let program = spec.exploration_program(&ids).expect("a program");
    let ran = runner
        .compute(&program.lean_code, "", Duration::from_mins(2), &|| false)
        .expect("the program builds");
    assert_eq!(ran.code, Some(0), "{}", ran.stderr);
    let records: Vec<&str> = ran.stdout.split('\u{1e}').collect();
    let read = read_exploration(&program, &records);
    let [(_, covered), (_, above), (_, ordered)] = read.as_slice() else {
        panic!("three answers: {}", ran.stdout);
    };
    assert_eq!(
        *covered,
        Explored::Falsified("[Cover.Action.move]".to_string())
    );
    assert_eq!(
        *above,
        Explored::Falsified(
            "[Cover.Action.sink, Cover.Action.sink, Cover.Action.sink]".to_string()
        )
    );
    assert!(
        matches!(ordered, Explored::Bounded { states: 120, .. }),
        "{ordered:?}"
    );
}

const DEEP: &str = "namespace Deep\n\nstructure State where\n  count : Nat\n\ninductive Action where\n  | inc\n  | stay\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨s.count + 1⟩\n  | .stay => s\n\ndef below_forty (s : State) : Prop := s.count < 40\n\ndef below_a_million (s : State) : Prop := s.count < 1000000\n\nend Deep\n";

#[test]
fn a_native_walk_runs_past_its_depth_and_finds_a_bug_there_without_loops() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Deep.lean");
    fs::write(&path, DEEP).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let ids = spec.explorable();
    let ids: Vec<&str> = ids.iter().map(String::as_str).collect();
    assert_eq!(
        ids,
        ["Deep.below_forty.always", "Deep.below_a_million.always"]
    );
    let program = spec.exploration_program(&ids).expect("a program");
    let ran = runner
        .compute(&program.lean_code, "", Duration::from_mins(2), &|| false)
        .expect("the program builds");
    assert_eq!(ran.code, Some(0), "{}", ran.stderr);
    let records: Vec<&str> = ran.stdout.split('\u{1e}').collect();
    let read = read_exploration(&program, &records);
    let [(_, broken), (_, held)] = read.as_slice() else {
        panic!("two answers: {}", ran.stdout);
    };
    let Explored::Falsified(trace) = broken else {
        panic!("a trace: {broken:?}");
    };
    let actions: Vec<&str> = trace
        .trim_matches(['[', ']'])
        .split(',')
        .map(str::trim)
        .collect();
    assert_eq!(actions, ["Deep.Action.inc"; 40], "{trace}");
    assert_eq!(
        *held,
        Explored::Bounded {
            depth: 10,
            states: 11,
            runs: 1000,
            steps: 1000
        }
    );

    let deeper = DEEP.replace("end Deep", "def depth : Nat := 200\n\nend Deep");
    fs::write(&path, deeper).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let program = spec
        .exploration_program(&["Deep.below_a_million.always"])
        .expect("a program");
    let ran = runner
        .compute(&program.lean_code, "", Duration::from_mins(2), &|| false)
        .expect("the program builds");
    let records: Vec<&str> = ran.stdout.split('\u{1e}').collect();
    assert_eq!(
        read_exploration(&program, &records),
        [(
            "Deep.below_a_million.always".to_string(),
            Explored::Bounded {
                depth: 200,
                states: 201,
                runs: 50,
                steps: 20000
            }
        )],
        "{}",
        ran.stderr
    );
}

const MERGED: &str = "namespace Merged\n\nstructure State where\n  x : Nat\n  y : Nat\n  deriving BEq, Hashable, DecidableEq, Repr\n\ninstance : BEq State := ⟨fun a b => a.x == b.x⟩\n\ninstance : Hashable State := ⟨fun s => hash s.x⟩\n\ninductive Action where\n  | incX\n  | incY\n\ndef init : State := ⟨0, 0⟩\n\ndef step (s : State) : Action → State\n  | .incX => { s with x := s.x + 1 }\n  | .incY => { s with y := s.y + 1 }\n\ndef small (s : State) : Prop := s.y < 3\n\nend Merged\n";

#[test]
fn a_random_run_goes_on_from_the_state_its_trace_reaches() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Merged.lean");
    fs::write(&path, MERGED).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let program = spec
        .exploration_program(&["Merged.small.always"])
        .expect("a program");
    let ran = runner
        .compute(&program.lean_code, "", Duration::from_mins(2), &|| false)
        .expect("the program builds");
    assert_eq!(ran.code, Some(0), "{}", ran.stderr);
    let records: Vec<&str> = ran.stdout.split('\u{1e}').collect();
    let read = read_exploration(&program, &records);
    let [(_, explored)] = read.as_slice() else {
        panic!("one answer: {}", ran.stdout);
    };
    assert!(
        matches!(explored, Explored::Bounded { runs, .. } if *runs > 0),
        "{explored:?}"
    );
}

#[test]
fn a_replay_takes_each_action_in_each_state_before_the_depth_and_the_limit() {
    let Some(runner) = runner() else {
        return;
    };
    let code = "import FormalWalk\n\ndef move (s : Nat × Nat) : Nat → Nat × Nat\n  | 0 => (s.1 + 1, s.2)\n  | 1 => (s.1, s.2 + 1)\n  | _ => s\n\n#eval FormalBounded.traces (0, 0) move [0, 1, 2] 0 100\n#eval FormalBounded.traces (0, 0) move [0, 1, 2] 2 100\n#eval FormalBounded.traces (0, 0) move [0, 1, 2] 40 10\n";
    let result = runner.verify(code, Some(Duration::from_mins(1)));
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed().concat();
    let runs: Vec<String> = printed
        .split_inclusive("]]")
        .map(|runs| runs.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect();
    let near = "[], [0], [1], [2], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2]";
    assert_eq!(
        runs[..3],
        [
            "[[]]".to_string(),
            format!("[{near}]"),
            format!("[{near}, [0, 0, 0], [0, 0, 1]]")
        ],
        "{printed}"
    );
}
