//! The traces of a real system, held to the machine.

use std::{
    collections::{
        BTreeMap,
        BTreeSet,
    },
    fs,
};

use formal_service::session::{
    Partial,
    Step,
    TraceCheck,
    TraceError,
    check_traces,
};
use serde_json::json;

use super::*;

const SPEC: &str = "namespace Counter\n\nstructure State where\n  count : Nat\n\ninductive Action where\n  | inc\n  | add (n : Nat)\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨s.count + 1⟩\n  | .add n => ⟨s.count + n⟩\n\ndef small (s : State) : Prop := s.count < 100\n\nend Counter\n";

fn lean_spec(dir: &TempDir, text: &str) -> LeanSpec {
    let path = dir.path().join("Counter.lean");
    fs::write(&path, text).expect("the spec is written");
    LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads")
}

fn step(action: serde_json::Value, count: u32) -> Step {
    Step {
        action: Some(action),
        state: Some(json!({ "count": count })),
    }
}

fn traces() -> Vec<Vec<Step>> {
    vec![
        vec![step(json!("inc"), 1), step(json!({ "add": { "n": 2 } }), 3)],
        vec![step(json!("inc"), 1), step(json!("inc"), 3)],
    ]
}

#[test]
fn a_trace_that_departs_past_64_bits_is_not_allowed() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = printing(&["formal-trace {\"states\":[{\"count\":100000000000000000000001}]}\n"]);
    let recorded = |state: &str| {
        vec![vec![Step {
            action: Some(json!("inc")),
            state: Some(serde_json::from_str(state).expect("it is JSON")),
        }]]
    };
    let check = |state: &str| {
        check_traces(
            &fake,
            &cache(&dir),
            &lean_spec(&dir, SPEC),
            &recorded(state),
        )
        .expect("Lean read the trace")
    };
    assert_eq!(
        check("{\"count\":100000000000000000000007}").departed.len(),
        1
    );
    assert_eq!(check("{\"count\":100000000000000000000001}").allowed, [0]);
}

#[test]
fn a_float_of_the_spec_allows_an_integer_the_trace_records_and_not_the_reverse() {
    for (spec, recorded, allowed) in [
        ("\"formal-float:4611686018427387904\"", "2", true),
        ("2", "2.0", false),
    ] {
        let dir = TempDir::new().expect("a temporary directory");
        let line = format!("formal-trace {{\"states\":[{{\"count\":{spec}}}]}}\n");
        let trace = vec![vec![Step {
            action: Some(json!("inc")),
            state: Some(
                serde_json::from_str(&format!("{{\"count\":{recorded}}}")).expect("it is JSON"),
            ),
        }]];
        let check = check_traces(
            &printing(&[line.as_str()]),
            &cache(&dir),
            &lean_spec(&dir, SPEC),
            &trace,
        )
        .expect("Lean read the trace");
        assert_eq!(check.allowed.len() == 1, allowed, "{spec} {recorded}");
    }
}

const PRINTED: [&str; 2] = [
    "formal-trace {\"states\":[{\"count\":1},{\"count\":3}]}\n",
    "formal-trace {\"states\":[{\"count\":1},{\"count\":2}]}\n",
];

#[test]
fn a_trace_the_spec_allows_passes_and_one_that_departs_names_its_step() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = printing(&PRINTED);
    let check = check_traces(&fake, &cache(&dir), &lean_spec(&dir, SPEC), &traces())
        .expect("Lean read both traces");
    assert_eq!(check.allowed, [0]);
    let [departure] = check.departed.as_slice() else {
        panic!("one departure, got {:?}", check.departed);
    };
    assert_eq!(
        (departure.trace, departure.step, &departure.action),
        (1, 1, &json!("inc"))
    );
    assert_eq!(
        (&departure.spec, &departure.recorded),
        (&json!({ "count": 2 }), &json!({ "count": 3 }))
    );
    let file = fake.seen.lock()[0].clone();
    assert!(
        file.contains("#formal_try deriving instance Lean.FromJson for Counter.Action"),
        "{file}"
    );
    assert!(
        file.contains("[[\\\"inc\\\"],[{\\\"add\\\":{\\\"n\\\":2}}]]"),
        "{file}"
    );
}

fn checked(printed: &str, trace: &serde_json::Value) -> Result<TraceCheck, TraceError> {
    let dir = TempDir::new().expect("a temporary directory");
    let line = format!("formal-trace {printed}\n");
    let trace = serde_json::from_value(trace.clone()).expect("it is a trace");
    check_traces(
        &printing(&[line.as_str()]),
        &cache(&dir),
        &lean_spec(&dir, SPEC),
        &[trace],
    )
}

const HIDDEN: &str = r#"{"states":[{"formal-structure":{"count":1,"hidden":7},"optional":[]},{"formal-structure":{"count":2,"hidden":8},"optional":[]}]}"#;

#[test]
fn a_trace_that_leaves_out_a_field_or_a_state_says_what_was_not_compared() {
    let check = checked(
        HIDDEN,
        &json!([{ "action": "inc" }, { "action": "inc", "state": { "count": 2 } }]),
    )
    .expect("Lean read the trace");
    assert_eq!(check.allowed, [0]);
    assert_eq!(
        check.partial,
        [Partial {
            trace: 0,
            steps: 2,
            stateless: 1,
            left_out: BTreeMap::from([("hidden".to_string(), 1)]),
            functions: BTreeSet::new(),
            chosen: BTreeMap::new(),
        }]
    );
}

#[test]
fn a_partial_trace_departs_on_a_wrong_value_and_on_an_unknown_field() {
    for state in [json!({ "count": 3 }), json!({ "count": 2, "other": 1 })] {
        let check = checked(
            HIDDEN,
            &json!([{ "action": "inc" }, { "action": "inc", "state": state }]),
        )
        .expect("Lean read the trace");
        assert!(check.allowed.is_empty(), "{state}");
        assert!(check.partial.is_empty(), "{state}");
        assert_eq!(check.departed[0].step, 1, "{state}");
    }
}

#[test]
fn a_trace_that_records_no_value_is_not_allowed() {
    for state in [
        json!([{ "action": "inc" }, { "action": "inc" }]),
        json!([{ "action": "inc", "state": {} }, { "action": "inc" }]),
    ] {
        let check = checked(HIDDEN, &state).expect("Lean read the trace");
        assert!(check.allowed.is_empty(), "{state}");
        assert_eq!(check.unrecorded, [0], "{state}");
    }
}

#[test]
fn an_object_that_is_no_structure_is_compared_whole() {
    let trace = json!([{ "action": "inc", "state": { "a": 1 } }]);
    let check = checked(r#"{"states":[{"a":1,"b":1}]}"#, &trace).expect("Lean read the trace");
    assert_eq!(check.departed.len(), 1);
}

#[test]
fn an_optional_field_the_trace_leaves_out_is_none() {
    let trace = json!([{ "action": "inc", "state": { "count": 0 } }]);
    let check = |leader: &str| {
        let printed = format!(
            r#"{{"states":[{{"formal-structure":{{"count":0,"leader":{leader}}},"optional":["leader"]}}]}}"#
        );
        checked(&printed, &trace).expect("Lean read the trace")
    };
    assert_eq!(check("null").allowed, [0]);
    assert_eq!(check("1").departed.len(), 1);
}

#[test]
fn an_empty_state_records_something_only_when_it_is_complete() {
    let trace = json!([{ "action": "inc", "state": {} }]);
    let check = |fields: &str| {
        let printed =
            format!(r#"{{"states":[{{"formal-structure":{{{fields}}},"optional":["leader"]}}]}}"#);
        checked(&printed, &trace).expect("Lean read the trace")
    };
    assert_eq!(check(r#""leader":null"#).allowed, [0]);
    assert_eq!(check(r#""leader":null,"count":0"#).unrecorded, [0]);
}

const SAMPLED: &str = "namespace Counter\n\nstructure State where\n  count : Nat\n\ninductive Action where\n  | inc\n  | add (n : Nat)\n\ndef Action.samples : List Action := [.inc, .add 2]\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨s.count + 1⟩\n  | .add n => ⟨s.count + n⟩\n\ndef small (s : State) : Prop := s.count < 100\n\nend Counter\n";

fn searched(
    text: &str,
    printed: &str,
    trace: &serde_json::Value,
) -> Result<TraceCheck, TraceError> {
    let dir = TempDir::new().expect("a temporary directory");
    let line = format!("formal-trace {printed}\n");
    check_traces(
        &printing(&[line.as_str()]),
        &cache(&dir),
        &lean_spec(&dir, text),
        &[serde_json::from_value(trace.clone()).expect("it is a trace")],
    )
}

#[test]
fn a_step_without_an_action_shows_the_one_that_explains_it() {
    let trace = json!([{}, { "action": "inc", "state": { "count": 3 } }]);
    let printed = r#"{"states":[{"count":2},{"count":3}],"taken":[{"add":{"n":2}},"inc"]}"#;
    let check = searched(SAMPLED, printed, &trace).expect("Lean read the trace");
    assert_eq!(check.allowed, [0]);
    assert_eq!(
        check.partial[0].chosen,
        BTreeMap::from([(0, json!({ "add": { "n": 2 } }))])
    );
}

#[test]
fn a_trace_that_no_action_explains_departs_where_the_states_end() {
    let trace = json!([{ "state": { "count": 1 } }, { "action": "inc" }]);
    let check = searched(
        SAMPLED,
        r#"{"states":[{"count":1}],"taken":["inc"]}"#,
        &trace,
    )
    .expect("Lean read the trace");
    assert_eq!(check.allowed, [0_usize; 0]);
    assert_eq!(
        (check.departed[0].step, check.departed[0].searched),
        (0, true)
    );
}

#[test]
fn a_trace_with_too_many_explanations_is_not_allowed() {
    let trace = json!([{}, { "action": "inc", "state": { "count": 3 } }]);
    let check = searched(SAMPLED, r#"{"too_many":1}"#, &trace).expect("Lean read the trace");
    assert_eq!(
        (check.allowed.len(), check.unsettled.as_slice()),
        (0, &[(0, 1)][..])
    );
}

#[test]
fn a_step_without_an_action_that_holds_another_key_is_refused() {
    for (step, reads) in [
        (json!({ "Action": "inc", "state": { "count": 1 } }), false),
        (json!({ "state": { "count": 1 } }), true),
        (json!({ "action": "inc", "at": 1.5, "state": null }), true),
    ] {
        let read = serde_json::from_value::<Step>(step.clone());
        assert_eq!(read.is_ok(), reads, "{step} {read:?}");
    }
}

#[test]
fn a_trace_with_too_many_explanations_runs_lean_once() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let spec = lean_spec(&dir, SAMPLED);
    let fake = printing(&["formal-trace {\"too_many\":1}\n"]);
    let trace = vec![serde_json::from_value(json!([{}, {}])).expect("it is a trace")];
    for _ in 0..2 {
        let check = check_traces(&fake, &cache, &spec, &trace).expect("Lean read the trace");
        assert_eq!(check.unsettled, [(0, 1)]);
    }
    assert_eq!(*fake.calls.lock(), 1);
}

#[test]
fn a_step_without_an_action_needs_a_list_of_actions() {
    let trace = json!([{ "action": "inc" }, { "state": { "count": 3 } }]);
    let refused = searched(SPEC, "{}", &trace);
    assert!(
        matches!(refused, Err(TraceError::NoCandidates { trace: 0, step: 1 })),
        "{refused:?}"
    );
}

#[test]
fn a_state_of_null_is_compared() {
    let trace = json!([{ "action": "inc", "state": null }]);
    let check = |state: &str| {
        checked(&format!("{{\"states\":[{state}]}}"), &trace).expect("Lean read the trace")
    };
    assert_eq!(check("null").allowed, [0]);
    assert_eq!(check("3").departed.len(), 1);
}

#[test]
fn a_function_is_compared_at_the_recorded_arguments() {
    let printed = r#"{"states":[{"formal-structure":{"term":{"formal-function":[[0,4],[2,0]]},"log":{"formal-function":[]}},"optional":[]}]}"#;
    let trace = |last: u32| json!([{ "action": "inc", "state": { "term": [[0, 4], [2, last]] } }]);
    let check = checked(printed, &trace(0)).expect("Lean read the trace");
    assert_eq!(check.allowed, [0]);
    assert_eq!(
        check.partial[0].functions,
        BTreeSet::from(["term".to_string()])
    );
    assert_eq!(
        check.partial[0].left_out,
        BTreeMap::from([("log".to_string(), 1)])
    );
    let check = checked(printed, &trace(5)).expect("Lean read the trace");
    assert_eq!(check.departed[0].spec, json!({ "term": [[0, 4], [2, 0]] }));
}

#[test]
fn a_checked_trace_runs_lean_once() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let spec = lean_spec(&dir, SPEC);
    let fake = printing(&PRINTED);
    let first = check_traces(&fake, &cache, &spec, &traces()).expect("Lean read both");
    let again = check_traces(&fake, &cache, &spec, &traces()).expect("the cache answers");
    assert_eq!(first, again);
    assert_eq!(*fake.calls.lock(), 1);
}

#[test]
fn an_action_lean_cannot_read_names_its_trace() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = printing(&[
        PRINTED[0],
        "formal-trace {\"unread\":\"no inductive constructor matched\"}\n",
    ]);
    let refused = check_traces(&fake, &cache(&dir), &lean_spec(&dir, SPEC), &traces());
    let Err(TraceError::Unread { trace, reason }) = refused else {
        panic!("an unread trace, got {refused:?}");
    };
    assert_eq!(
        (trace, reason.as_str()),
        (1, "no inductive constructor matched")
    );
}

#[test]
fn a_spec_without_init_has_no_machine_to_check() {
    let dir = TempDir::new().expect("a temporary directory");
    let fake = printing(&[]);
    let spec = lean_spec(
        &dir,
        &SPEC.replace(
            "def init : State := ⟨0⟩\n\n",
            "def fixed : Prop := ∀ n : Nat, n = n\n\n",
        ),
    );
    let refused = check_traces(&fake, &cache(&dir), &spec, &traces());
    assert!(matches!(refused, Err(TraceError::NoMachine)), "{refused:?}");
    assert_eq!(*fake.calls.lock(), 0);
}
