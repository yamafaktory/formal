//! What a session says about the measure that a spec states.

use formal_service::session::MeasureStop;

use super::*;

const WORK: &str = include_str!("../../../../tests/fixtures/machines/WorkOnce.lean");

const FOUND: &str = r#"{"found":[{"held":[],"helper":[],"node":null,"measure":[{"text":"(WorkOnce.finishes.measure t s)","own":false}]}],"facts":[],"stuck":null,"breaks":null,"waits":null,"fixed":["s.n"],"functions":["pc"],"labels":["pc"],"starters":["WorkOnce.Action.start"],"actions":[["WorkOnce.Action.start",["Nat"]],["WorkOnce.Action.begin",["Nat"]],["WorkOnce.Action.finish",["Nat"]]],"numbers":["s.n"],"phases":[["s.pc t = WorkOnce.Phase.ready","s.pc t = WorkOnce.Phase.working","s.pc t = WorkOnce.Phase.done"]],"terms":{"sums":[["fun u => WorkOnce.left (s.pc u)","s.n"]],"uses":["WorkOnce.left"]}}"#;

fn stop(answer: Option<&str>) -> MeasureStop {
    let id = "WorkOnce.finishes".to_string();
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("WorkOnce.lean");
    std::fs::write(&path, WORK).expect("written");
    let spec = LeanSpec::load(&path.to_string_lossy()).expect("it loads");
    let searched = spec.helping(&id).expect("a file for the search");
    let printed = answer.map(|answer| LeanResult {
        success: true,
        output:
            json!({ "severity": "information", "data": format!("formal-helped {id} {answer}") })
                .to_string(),
        ..LeanResult::default()
    });
    let answers = printed
        .map(|printed| (searched, printed))
        .into_iter()
        .collect();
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
    assert_eq!(
        session.prove(&checker, &cache, std::slice::from_ref(&id)),
        []
    );
    let [measure] = session.measures.as_slice() else {
        panic!("one measure: {:?}", session.measures)
    };
    assert_eq!(measure.id, id);
    measure.stop.clone()
}

#[test]
fn each_reason_why_a_stated_measure_proves_nothing_is_kept() {
    assert_eq!(stop(None), MeasureStop::Unanswered);
    assert_eq!(stop(Some(FOUND)), MeasureStop::Unproved);
    let flat = FOUND
        .replace(r#""labels":["pc"]"#, r#""labels":[]"#)
        .replace(r#""phases":[["#, r#""phases":[],"unused":[["#);
    assert_eq!(stop(Some(&flat)), MeasureStop::Unwritten);
    let run = r#""stuck":{"thread":0,"lead":["WorkOnce.Action.start 3"],"before":[],"loop":["WorkOnce.Action.begin 1"],"turns":[[0,true]]}"#;
    let waits = FOUND.replace(r#""stuck":null"#, run);
    assert_eq!(stop(Some(&waits)), MeasureStop::Rejected);
    let step = r#""breaks":{"condition":"the measure stays","thread":0,"state":"s","action":"a","next":"t","before":[1],"after":[1]}"#;
    let broken = FOUND.replace(r#""breaks":null"#, step);
    let MeasureStop::Breaks(breaks) = stop(Some(&broken)) else {
        panic!("a step")
    };
    assert_eq!(breaks.condition, "the measure stays");
}
