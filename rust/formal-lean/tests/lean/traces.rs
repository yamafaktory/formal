//! The traces of a real system, run through the machine.

use formal_core::lean_spec::{
    Recorded,
    Traced,
    cover,
    read_traces,
    unmarked,
};

use super::*;

const HIDDEN: &str = "?";

fn recorded(actions: &str, states: &str) -> Recorded {
    let parse = |text: &str| -> Vec<serde_json::Value> {
        serde_json::from_str(text).expect("the trace is JSON")
    };
    let actions = parse(actions);
    let states = parse(states);
    Recorded::new(
        actions
            .iter()
            .map(|action| Some(action).filter(|action| **action != HIDDEN))
            .zip(states.iter().map(|state| state.get(0))),
    )
}

const COUNTER: &str = "namespace Counter\n\nstructure State where\n  count : Nat\n  name : List Char\n\ninductive Action where\n  | inc\n  | add (n : Nat)\n  | rename (s : List Char)\n\ndef init : State := ⟨0, []⟩\n\ndef step (s : State) : Action → State\n  | .inc => { s with count := s.count + 1 }\n  | .add n => { s with count := s.count + n }\n  | .rename t => { s with name := t }\n\ndef small (s : State) : Prop := s.count < 100\n\nend Counter\n";

const NODES: &str = "namespace Nodes\n\nstructure Clock where\n  hand : Fin 3 → Nat\n  ticks : Nat\n\nstructure State where\n  term : Nat → Nat\n  voted : Nat → Nat → Bool\n  leader : Option Nat\n  clock : Clock\n\ninductive Action where\n  | bump (n : Nat)\n  | vote (n m : Nat)\n  | tick (i : Fin 3)\n\ndef init : State := ⟨fun _ => 0, fun _ _ => false, none, ⟨fun _ => 0, 0⟩⟩\n\ndef step (s : State) : Action → State\n  | .bump n => { s with term := fun m => if m = n then s.term m + 1 else s.term m, leader := some n }\n  | .vote n m => { s with voted := fun a b => (a == n && b == m) || s.voted a b }\n  | .tick i => { s with clock := ⟨fun j => if j = i then 1 else s.clock.hand j, s.clock.ticks + 1⟩ }\n\ndef fine (s : State) : Prop := s.clock.ticks < 100\n\nend Nodes\n";

fn traced(name: &str, text: &str, traces: &[(&str, &str)]) -> Option<Vec<Traced>> {
    let runner = runner()?;
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join(format!("{name}.lean"));
    fs::write(&path, text).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let recorded: Vec<Recorded> = traces
        .iter()
        .map(|(actions, states)| recorded(actions, states))
        .collect();
    let file = spec.trace_check(&recorded.iter().collect::<Vec<_>>());
    let result = runner.verify(&file, Some(Duration::from_mins(1)));
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    Some(read_traces(traces.len(), &printed).unwrap_or_else(|e| panic!("{e}: {}", result.output)))
}

fn last_state(traced: &Traced) -> &serde_json::Value {
    let Traced::States { states, .. } = traced else {
        panic!("states, got {traced:?}");
    };
    states.last().expect("a state")
}

fn states_of(traced: &Traced) -> Vec<serde_json::Value> {
    let Traced::States { states, .. } = traced else {
        panic!("states, got {traced:?}");
    };
    states.iter().map(unmarked).collect()
}

fn holds_to(spec: &serde_json::Value, recorded: &str) -> (bool, String) {
    let coverage = cover(
        spec,
        &serde_json::from_str(recorded).expect("the recorded state is JSON"),
    );
    let left_out: Vec<String> = coverage.left_out.into_iter().collect();
    (coverage.same, left_out.join(" "))
}

#[test]
fn a_trace_of_a_state_with_functions_prints_them_at_the_recorded_arguments() {
    let Some(read) = traced(
        "Nodes",
        NODES,
        &[
            (
                r#"[{"bump":{"n":2}},{"vote":{"n":1,"m":2}},{"tick":{"i":1}}]"#,
                r#"[[],[],[{"term":[[2,1],[0,0]],"voted":[[1,[[2,true],[1,false]]]],"clock":{"hand":[[1,1]],"ticks":1}}]]"#,
            ),
            (r#"[{"tick":{"i":1}}]"#, r#"[[{"clock":{"hand":[[3,1]]}}]]"#),
            (r#"[{"bump":{"n":2}}]"#, r#"[[{"term":{"2":1}}]]"#),
        ],
    ) else {
        return;
    };
    assert_eq!(
        unmarked(last_state(&read[0])),
        serde_json::json!({
            "term": [[2, 1], [0, 0]],
            "voted": [[1, [[2, true], [1, false]]]],
            "leader": 2,
            "clock": { "hand": [[1, 1]], "ticks": 1 },
        })
    );
    assert_eq!(
        read[1],
        Traced::Misread("clock.hand: expected a number below 3, got 3".to_string())
    );
    assert_eq!(
        read[2],
        Traced::Misread(
            "term: expected a list of [argument, value] pairs, got {\"2\":1}".to_string()
        )
    );
}

const SHAPES: &str = "import Std.Data.TreeMap\n\nabbrev Expr := Nat\n\nnamespace Shapes\n\nabbrev Name := Nat\nabbrev Json := Nat\n\ninductive Mode where\n  | idle\n  | busy (id : Nat) (since : Nat)\n\nstructure Inner where\n  a : Nat\n  b : Nat\n\nstructure State where\n  locks : List (Name × Nat)\n  leader? : Option Expr\n  mode : Mode\n  inner : Inner\n  count : Json\n\ninductive Action where\n  | go (n : Nat)\n\ndef init : State := ⟨[], none, .idle, ⟨0, 0⟩, 0⟩\n\ndef step (s : State) : Action → State\n  | .go n => ⟨[(n, 1)], if n = 0 then none else some n, .busy n 3, ⟨n, n⟩, s.count + 1⟩\n\ndef fine (s : State) : Prop := s.count < 100\n";

#[test]
fn only_a_field_of_a_structure_can_be_left_out() {
    let Some(read) = traced(
        "Shapes",
        SHAPES,
        &[
            (r#"[{"go":{"n":1}}]"#, "[[]]"),
            (r#"[{"go":{"n":0}}]"#, "[[]]"),
        ],
    ) else {
        return;
    };
    let (one, zero) = (last_state(&read[0]), last_state(&read[1]));
    for (state, recorded, want) in [
        (
            one,
            r#"{"leader":1,"inner":{"a":1}}"#,
            (true, "count inner.b locks mode"),
        ),
        (
            one,
            r#"{"leader":1,"mode":{"busy":{"id":1}}}"#,
            (false, "count inner locks"),
        ),
        (one, r#"{"count":1}"#, (false, "inner locks mode")),
        (zero, r#"{"count":1}"#, (true, "inner locks mode")),
        (
            one,
            r#"{"leader":1,"inner":{"a":2}}"#,
            (false, "count inner.b locks mode"),
        ),
        (
            one,
            r#"{"locks":[[1,1]],"leader":1,"mode":{"busy":{"id":1,"since":3}},"inner":{"a":1,"b":1},"count":1}"#,
            (true, ""),
        ),
    ] {
        assert_eq!(
            holds_to(state, recorded),
            (want.0, want.1.to_string()),
            "{recorded}"
        );
    }
}

const KEYED: &str = "namespace Keyed\n\nstructure Key where\n  id : Nat\n  tag : Option Nat\nderiving DecidableEq\n\nstructure State where\n  val : Key → Nat\n  pair : Nat × (Nat → Nat)\n  leader? : Option Nat\n\ninductive Action where\n  | put (k : Key) (n : Nat)\n\ndef init : State := ⟨fun _ => 0, (0, id), none⟩\n\ndef step (s : State) : Action → State\n  | .put k n => ⟨fun j => if j = k then n else s.val j, (n, s.pair.2), some n⟩\n\ndef fine (s : State) : Prop := s.pair.1 < 100\n\nend Keyed\n";

#[test]
fn a_function_is_read_at_exactly_the_recorded_argument() {
    let put = r#"[{"put":{"k":{"id":1,"tag":5},"n":7}}]"#;
    let Some(read) = traced(
        "Keyed",
        KEYED,
        &[
            (
                put,
                r#"[[{"val":[[{"id":1,"tag":5},7]],"pair":[7,[[3,3]]],"leader":7}]]"#,
            ),
            (put, r#"[[{"val":[[{"id":1},0]]}]]"#),
            (put, r#"[[{"val":[[{"id":1,"tga":5},0]]}]]"#),
        ],
    ) else {
        return;
    };
    let state = last_state(&read[0]);
    assert_eq!(
        unmarked(state),
        serde_json::json!({ "val": [[{ "id": 1, "tag": 5 }, 7]], "pair": [7, [[3, 3]]], "leader": 7 })
    );
    assert_eq!(
        holds_to(
            state,
            r#"{"val":[[{"id":1,"tag":5},7]],"pair":[7,[[3,3]]],"leader":7}"#
        ),
        (true, String::new())
    );
    for misread in &read[1..] {
        assert!(
            matches!(misread, Traced::Misread(reason) if reason.starts_with("val: the argument")),
            "{misread:?}"
        );
    }
}

const DOORS: &str = "namespace Doors\n\nstructure State where\n  count : Nat\n  heat : Float\n  open_ : Nat → Bool\n\ninductive Action where\n  | add (n : Nat)\n  | toggle (n : Nat)\n\ndef Action.samples : List Action := [.add 1, .add 5, .toggle 0, .toggle 1]\n\ndef init : State := ⟨0, 0.1, fun _ => false⟩\n\ndef step (s : State) : Action → State\n  | .add n => { s with count := s.count + n, heat := s.heat + 0.1 }\n  | .toggle n => { s with open_ := fun m => if m = n then !s.open_ m else s.open_ m }\n\ndef fine (s : State) : Prop := s.count < 1000\n\nend Doors\n";

#[test]
fn a_step_without_an_action_gets_one_that_explains_the_log() {
    let hidden = vec![HIDDEN; 30];
    let blind = vec![serde_json::json!([]); 30];
    let (hidden, blind) = (
        serde_json::json!(hidden).to_string(),
        serde_json::json!(blind).to_string(),
    );
    let Some(read) = traced(
        "Doors",
        DOORS,
        &[
            (
                r#"["?","?"]"#,
                r#"[[],[{"count":5,"heat":0.2,"open_":[[1,true]]}]]"#,
            ),
            (r#"["?",{"add":{"n":1}},"?"]"#, r#"[[],[{"count":3}],[]]"#),
            (&hidden, &blind),
        ],
    ) else {
        return;
    };
    let Traced::States { states, taken } = &read[0] else {
        panic!("states, got {:?}", read[0]);
    };
    assert_eq!(states.len(), 2);
    assert!(
        taken.contains(&serde_json::json!({ "add": { "n": 5 } })),
        "{taken:?}"
    );
    assert!(
        taken.contains(&serde_json::json!({ "toggle": { "n": 1 } })),
        "{taken:?}"
    );
    let Traced::States { states, .. } = &read[1] else {
        panic!("states, got {:?}", read[1]);
    };
    assert_eq!(
        states.len(),
        2,
        "the states end where no action explains the log"
    );
    assert!(matches!(read[2], Traced::TooMany(_)), "{:?}", read[2]);
}

const VOTES: &str = "namespace Votes\n\nstructure State where\n  vote : Option (Option Nat)\n  won : Bool\n  count : Nat\n\ninductive Action where\n  | wait\n  | abstain\n  | close\n\ndef init : State := ⟨none, false, 0⟩\n\ndef step (s : State) : Action → State\n  | .wait => s\n  | .abstain => { s with vote := some none }\n  | .close => { s with won := s.vote == some none }\n\ndef fine (s : State) : Prop := s.count = 0\n\nend Votes\n";

#[test]
fn states_that_print_the_same_are_not_merged_and_the_named_steps_are_compared_first() {
    let hidden = serde_json::json!(
        std::iter::once("wait")
            .chain(std::iter::repeat_n(HIDDEN, 30))
            .collect::<Vec<_>>()
    )
    .to_string();
    let mut states = vec![serde_json::json!([]); 31];
    states[0] = serde_json::json!([{ "count": 9 }]);
    let states = serde_json::Value::from(states).to_string();
    let Some(read) = traced(
        "Votes",
        VOTES,
        &[
            (r#"["?","close"]"#, r#"[[],[{"won":true}]]"#),
            (&hidden, &states),
        ],
    ) else {
        return;
    };
    assert!(
        matches!(&read[0], Traced::States { states, taken } if states.len() == 2 && taken[0] == "abstain"),
        "{:?}",
        read[0]
    );
    assert!(
        matches!(&read[1], Traced::States { states, .. } if states.len() == 1),
        "{:?}",
        read[1]
    );
}

const RICH: &str = "namespace Rich\n\nstructure Inner where\n  a : Nat\n  b? : Option Nat\n\nstructure State where\n  x : Float\n  pair : Inner × Int\n  list : List Inner\n  maybe : Option Nat\n  f : Nat → Inner\n\ninductive Action where\n  | go\n\ndef init : State := ⟨0, (⟨0, none⟩, 0), [], none, fun _ => ⟨0, none⟩⟩\n\ndef step (s : State) : Action → State\n  | .go => ⟨0.1, (⟨1, some 2⟩, -3), [⟨4, none⟩], none, fun n => ⟨n, some n⟩⟩\n\ndef fine (s : State) : Prop := s.maybe = none\n\nend Rich\n";

#[test]
fn lean_and_rust_agree_on_what_fits_a_recorded_state() {
    let cases = [
        (r#"{"x":0.1}"#, true),
        (r#"{"x":0.2}"#, false),
        (r#"{"x":"0.1"}"#, false),
        (r#"{"pair":[{"a":1,"b":2},-3]}"#, true),
        (r#"{"pair":[{"b":2},-3]}"#, true),
        (r#"{"pair":[{"a":1},-3]}"#, false),
        (r#"{"pair":[{"a":1,"b":2}]}"#, false),
        (r#"{"list":[{"a":4}]}"#, true),
        (r#"{"list":[{"a":4,"b":null}]}"#, false),
        (r#"{"list":[{}]}"#, false),
        (r#"{"maybe":null}"#, true),
        (r#"{"maybe":0}"#, false),
        (r#"{"f":[[3,{"a":3,"b":3}],[4,{"b":4}]]}"#, true),
        (r#"{"f":[[3,{"a":3,"b":4}]]}"#, false),
        (r#"{"f":[[3,{"a":3}]]}"#, false),
        (r#"{"other":1}"#, false),
        ("null", false),
        ("[]", false),
    ];
    let states: Vec<String> = cases
        .iter()
        .map(|(state, _)| format!("[[{state}],[]]"))
        .collect();
    let traces: Vec<(&str, &str)> = states
        .iter()
        .map(|states| (r#"["?","go"]"#, states.as_str()))
        .collect();
    let Some(read) = traced("Rich", RICH, &traces) else {
        return;
    };
    for ((recorded, fits), read) in cases.iter().zip(&read) {
        let Traced::States { states, .. } = read else {
            panic!("states, got {read:?}");
        };
        assert_eq!(states.len() == 2, *fits, "Lean on {recorded}");
        assert_eq!(
            holds_to(&states[0], recorded).0,
            *fits,
            "Rust on {recorded}"
        );
    }
}

const CLOCKS: &str = "namespace Clocks\n\nstructure State where\n  clock : Nat → Nat\n\ninductive Action where\n  | send (a b : Nat)\n\ndef init : State := ⟨fun _ => 0⟩\n\ndef step (s : State) : Action → State\n  | .send a b => { s with clock := fun m => if m = b then max (s.clock a) (s.clock b) + 1 else s.clock m }\n\ndef fine (s : State) : Prop := s.clock 0 = s.clock 0\n\nend Clocks\n";

const UNCLOSED: &str = "namespace Unclosed\n\nstructure Name where\n  «my-c» : Char\n  seat : Fin 3\n\nstructure State where\n  last : Name × Nat\n  log : Nat → List Char\n\ninductive Action where\n  | put (c : Char) (s : List Char)\n\ndef init : State := ⟨(⟨'z', 0⟩, 0), fun _ => []⟩\n\ndef step (s : State) : Action → State\n  | .put c t => ⟨(⟨c, 2⟩, 1), fun n => if n = 0 then t else s.log n⟩\n\ndef fine (s : State) : Prop := s.last.2 < 100\n";

#[test]
fn a_spec_with_an_unclosed_namespace_reads_characters_and_escaped_names() {
    let Some(read) = traced(
        "Unclosed",
        UNCLOSED,
        &[(
            r#"[{"put":{"c":"a","s":"hi"}}]"#,
            r#"[[{"last":[{"my-c":"a"},1],"log":[[0,"hi"]]}]]"#,
        )],
    ) else {
        return;
    };
    let state = last_state(&read[0]);
    assert_eq!(
        holds_to(state, r#"{"last":[{"my-c":"a"},1],"log":[[0,"hi"]]}"#),
        (true, "last.seat".to_string())
    );
    assert!(!holds_to(state, r#"{"last":[{"my-c":"b"},1]}"#).0);
}

const MATRIX: &str = "namespace Matrix\n\ninductive Node where\n  | a\n  | b\n  deriving BEq\n\nstructure State where\n  seen : Nat → Nat → Nat\n  clock : Node → Nat\n\ninductive Action where\n  | go\n\ndef init : State := ⟨fun _ _ => 0, fun _ => 0⟩\n\ndef step (s : State) : Action → State\n  | .go => ⟨fun i j => max (s.seen i j) (s.seen j i) + 1, fun n => max (s.clock n) (s.clock .a) + 1⟩\n\ndef fine (s : State) : Prop := s.seen 0 0 = s.seen 0 0\n\nend Matrix\n";

#[test]
fn a_long_trace_of_a_function_of_two_arguments_or_without_decidable_equality_ends() {
    let steps = 200;
    let actions = serde_json::json!(vec!["go"; steps]).to_string();
    let mut states = vec![serde_json::json!([]); steps];
    let last = serde_json::json!({ "seen": [[1, [[2, steps]]]], "clock": [["b", steps]] });
    states[steps - 1] = serde_json::json!([last]);
    let states = serde_json::Value::from(states).to_string();
    let Some(read) = traced("Matrix", MATRIX, &[(&actions, &states)]) else {
        return;
    };
    assert_eq!(unmarked(last_state(&read[0])), last);
}

#[test]
fn a_long_trace_of_a_function_that_reads_itself_twice_ends() {
    let steps = 2_000;
    let actions: Vec<serde_json::Value> = (0..steps)
        .map(|at| serde_json::json!({ "send": { "a": at % 2, "b": (at + 1) % 2 } }))
        .collect();
    let mut states = vec![serde_json::json!([]); steps];
    states[steps - 1] = serde_json::json!([{ "clock": [[0, steps], [1, steps - 1], [2, 0]] }]);
    let actions = serde_json::Value::from(actions).to_string();
    let states = serde_json::Value::from(states).to_string();
    let Some(read) = traced("Clocks", CLOCKS, &[(&actions, &states)]) else {
        return;
    };
    assert_eq!(
        unmarked(last_state(&read[0])),
        serde_json::json!({ "clock": [[0, steps], [1, steps - 1], [2, 0]] })
    );
}

#[test]
fn a_trace_runs_the_spec_along_its_actions() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Counter.lean");
    fs::write(&path, COUNTER).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let file = spec.trace_check(&[
        &recorded(
            r#"["inc",{"add":{"n":3}},{"rename":{"s":"a\"b"}}]"#,
            "[[],[],[]]",
        ),
        &recorded(r#"["jump"]"#, "[[]]"),
    ]);
    let result = runner.verify(&file, Some(Duration::from_mins(2)));
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let read = read_traces(2, &printed).expect("an answer for each trace");
    assert_eq!(
        states_of(&read[0]),
        [
            serde_json::json!({ "count": 1, "name": "" }),
            serde_json::json!({ "count": 4, "name": "" }),
            serde_json::json!({ "count": 4, "name": "a\"b" }),
        ],
        "{}",
        result.output
    );
    assert!(matches!(read[1], Traced::Unread(_)), "{:?}", read[1]);
}

const TYPED: &str = "namespace Typed\n\nstructure State where\n  seen : List Char\n\ndef init : State := ⟨[]⟩\n\ndef step (s : State) (c : Char) : State := ⟨c :: s.seen⟩\n\ndef short (s : State) : Prop := s.seen.length < 100\n\nend Typed\n";

#[test]
fn a_trace_of_an_action_type_the_spec_does_not_declare_runs() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Typed.lean");
    fs::write(&path, TYPED).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let file = spec.trace_check(&[&recorded(r#"["a","b"]"#, "[[],[]]")]);
    let result = runner.verify(&file, Some(Duration::from_mins(2)));
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let read = read_traces(1, &printed).expect("an answer for the trace");
    assert_eq!(
        states_of(&read[0]),
        [
            serde_json::json!({ "seen": "a" }),
            serde_json::json!({ "seen": "ba" }),
        ],
        "{}",
        result.output
    );
}
