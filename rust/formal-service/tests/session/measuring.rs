//! What a session says about the measure that a spec states.

use formal_core::lean_spec::read_helped;
use formal_lean::{
    run::TIMED_OUT,
    verifier::Pos,
};
use formal_service::session::{
    MeasureStop,
    Seen,
};

use super::*;

const WORK: &str = include_str!("../../../../tests/fixtures/machines/WorkOnce.lean");

const FOUND: &str = r#"{"found":[{"held":[],"helper":[],"node":null,"measure":[{"text":"(WorkOnce.finishes.measure t s)","own":false}]}],"facts":[],"stuck":null,"breaks":null,"waits":null,"fixed":["s.n"],"functions":["pc"],"labels":["pc"],"whole":true,"actions":[["WorkOnce.Action.start",["Nat"]],["WorkOnce.Action.begin",["Nat"]],["WorkOnce.Action.finish",["Nat"]]],"numbers":["s.n"],"phases":[["s.pc t = WorkOnce.Phase.ready","s.pc t = WorkOnce.Phase.working","s.pc t = WorkOnce.Phase.done"]],"terms":{"sums":[["fun u => WorkOnce.left (s.pc u)","s.n"]],"uses":["WorkOnce.left"]}}"#;

fn told(id: &str, answer: &str) -> LeanResult {
    let data = format!("formal-helped {id} {answer}");
    LeanResult {
        success: true,
        output: json!({ "severity": "information", "data": data }).to_string(),
        ..LeanResult::default()
    }
}

fn failed(data: &str, line: Option<u32>) -> LeanResult {
    LeanResult {
        errors: vec![LeanError {
            severity: "error".to_string(),
            data: data.to_string(),
            pos: Some(Pos { line, column: None }),
            ..LeanError::default()
        }],
        ..LeanResult::default()
    }
}

/// Why the measure of `WorkOnce` proves nothing when Lean answers `stated` to the search with it and
/// `unstated` to the search without it, and the properties that the session refutes. Lean accepts
/// the proof of a refutation when `accepts` says so.
fn prove(stated: LeanResult, unstated: Option<&str>, accepts: bool) -> (MeasureStop, Vec<String>) {
    let id = "WorkOnce.finishes".to_string();
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("WorkOnce.lean");
    std::fs::write(&path, WORK).expect("written");
    let spec = LeanSpec::load(&path.to_string_lossy()).expect("it loads");
    let mut answers = vec![(spec.helping(&id).expect("a file for the search"), stated)];
    if let Some(answer) = unstated {
        let file = spec.helping_unstated(&id).expect("a file for the search");
        answers.push((file, told(&id, answer)));
        let line = format!("formal-helped {id} {answer}");
        let stuck = read_helped(&id, &[&line]).and_then(|helped| helped.stuck);
        let run = stuck.and_then(|stuck| spec.unserved(&id, &stuck));
        let accepted = LeanResult {
            success: accepts,
            ..LeanResult::default()
        };
        answers.push((run.expect("a file for the run"), accepted));
    }
    let fake = Fake {
        answers,
        ..Fake::rejecting()
    };
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let session = Sessions::default()
        .open_spec(&Fake::accepting(), &cache, spec)
        .expect("Lean accepts the spec");
    let mut session = session.lock().expect("a fresh session");
    let checker = Checker::new(&fake, table());
    let ids = std::slice::from_ref(&id);
    assert_eq!(session.prove(&checker, &cache, ids), []);
    let first = session.measures.clone();
    let refuted: Vec<String> = session
        .refuted
        .iter()
        .map(|found| found.id.clone())
        .collect();
    session.prove(&checker, &cache, ids);
    assert_eq!(session.measures, first, "the cache keeps the reason");
    let [measure] = first.as_slice() else {
        panic!("one measure: {first:?}")
    };
    assert_eq!(measure.id, id);
    (measure.stop.clone(), refuted)
}

fn stop(answer: &str) -> MeasureStop {
    prove(told("WorkOnce.finishes", answer), None, false).0
}

const RUN: &str = r#""stuck":{"thread":0,"lead":["WorkOnce.Action.start 3"],"before":[],"loop":["WorkOnce.Action.begin 1"],"turns":[[0,true]]}"#;

#[test]
fn each_reason_why_a_stated_measure_proves_nothing_is_kept() {
    assert_eq!(stop(FOUND), MeasureStop::Unproved(Seen::Whole));
    let cut = FOUND.replace(r#""whole":true"#, r#""whole":false"#);
    assert_eq!(stop(&cut), MeasureStop::Unproved(Seen::Part));
    let flat = FOUND
        .replace(r#""labels":["pc"]"#, r#""labels":[]"#)
        .replace(r#""phases":[["#, r#""phases":[],"unused":[["#);
    assert_eq!(stop(&flat), MeasureStop::Unwritten(Seen::Whole));
    let waits = FOUND.replace(r#""stuck":null"#, RUN);
    assert_eq!(stop(&waits), MeasureStop::Unproved(Seen::Whole));
    let nothing = FOUND.replace(r#""found":[{"#, r#""found":[],"unused":[{"#);
    assert_eq!(stop(&nothing), MeasureStop::Unused);
    let step = r#""breaks":{"condition":"the measure stays","thread":0,"state":"s","action":"a","next":"t","before":[1],"after":[1]}"#;
    let broken = FOUND.replace(r#""breaks":null"#, step);
    let MeasureStop::Breaks(breaks) = stop(&broken) else {
        panic!("a step")
    };
    assert_eq!(breaks.condition, "the measure stays");
}

#[test]
fn a_search_that_fails_with_the_measure_runs_again_without_it() {
    let waits = FOUND.replace(r#""stuck":null"#, RUN);
    let malformed = || failed("failed to synthesize", Some(3));
    let refuted = vec!["WorkOnce.finishes".to_string()];
    assert_eq!(
        prove(malformed(), Some(&waits), true),
        (MeasureStop::Unanswered, refuted.clone())
    );
    assert_eq!(
        prove(malformed(), Some(&waits), false),
        (MeasureStop::Unanswered, Vec::new())
    );
    assert_eq!(
        prove(failed(TIMED_OUT, None), Some(&waits), true),
        (MeasureStop::Unfinished, refuted)
    );
}
