//! The recorded traces of a real system.

use formal_service::session::check_traces;

use super::*;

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
