//! A proof accepted once, found again in the cache by the next session.

use formal_core::property::PropertyResult;

use super::*;

#[test]
fn a_proof_accepted_now_is_a_cache_hit_next_time() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = Fake::accepting();
    let sessions = Sessions::default();

    let first = sessions.open(&cache, specs(), Vec::new());
    first
        .lock()
        .expect("a fresh session")
        .check(&Checker::new(&fake, table()), &cache, &proofs(&["p1"]))
        .expect("p1 is registered");

    let second = sessions.open(&cache, specs(), Vec::new());
    let second = second.lock().expect("a fresh session");
    assert_eq!(second.cached_ids(), ["p1"]);
    assert_eq!(second.work_ids(), ["p2"]);
    assert_eq!(second.origin("p1"), Origin::Cache);
}

#[test]
fn a_proof_cached_before_the_second_check_is_work_again() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = Fake::accepting();
    let sessions = Sessions::default();

    let first = sessions.open(&cache, specs(), Vec::new());
    first
        .lock()
        .expect("a fresh session")
        .check(&Checker::new(&fake, table()), &cache, &proofs(&["p1"]))
        .expect("p1 is registered");
    for entry in std::fs::read_dir(dir.path().join("cache")).expect("the cache was written") {
        let path = entry.expect("readable").path();
        let mut saved: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&path).expect("readable"))
                .expect("an entry is JSON");
        saved
            .as_object_mut()
            .expect("an entry is an object")
            .remove("trusted");
        std::fs::write(&path, saved.to_string()).expect("writable");
    }

    let second = sessions.open(&cache, specs(), Vec::new());
    let second = second.lock().expect("a fresh session");
    assert_eq!(second.cached_ids(), Vec::<&str>::new());
    assert_eq!(second.work_ids(), ["p1", "p2"]);
}

#[test]
fn a_cached_proof_that_formal_refuses_now_is_work_again() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = Fake::accepting();
    let sessions = Sessions::default();

    let first = sessions.open(&cache, specs(), Vec::new());
    first
        .lock()
        .expect("a fresh session")
        .check(&Checker::new(&fake, table()), &cache, &proofs(&["p1"]))
        .expect("p1 is registered");
    for entry in std::fs::read_dir(dir.path().join("cache")).expect("the cache was written") {
        let path = entry.expect("readable").path();
        let mut saved: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&path).expect("readable"))
                .expect("an entry is JSON");
        saved["lean_code"] = serde_json::json!(
            "import FormalLearn\ndef x := 3formal_maybe example : (1 : Nat) = 2 := by decide\ntheorem ok : True := trivial"
        );
        std::fs::write(&path, saved.to_string()).expect("writable");
    }

    let second = sessions.open(&cache, specs(), Vec::new());
    let second = second.lock().expect("a fresh session");
    assert_eq!(second.cached_ids(), Vec::<&str>::new());
    assert_eq!(second.work_ids(), ["p1", "p2"]);
}

#[test]
fn a_hit_carries_the_modelling_the_proof_was_accepted_under() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let fake = Fake::accepting();
    let sessions = Sessions::default();

    let first = sessions.open(&cache, specs(), Vec::new());
    first
        .lock()
        .expect("a fresh session")
        .check(&Checker::new(&fake, table()), &cache, &proofs(&["p1"]))
        .expect("p1 is registered");

    let second = sessions.open(&cache, specs(), Vec::new());
    let hit = second.lock().expect("a fresh session").hits["p1"].clone();
    assert_eq!(hit.kind, "bound");
    assert_eq!(hit.description, "the result is never empty");
    assert_eq!(hit.assumptions, ["strings modelled as List Char"]);
}

#[test]
fn a_failure_is_never_cached() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let sessions = Sessions::default();

    let rejecting = Fake::rejecting();
    let first = sessions.open(&cache, specs(), Vec::new());
    first
        .lock()
        .expect("a fresh session")
        .check(&Checker::new(&rejecting, table()), &cache, &proofs(&["p1"]))
        .expect("p1 is registered");

    let second = sessions.open(&cache, specs(), Vec::new());
    assert_eq!(
        second.lock().expect("a fresh session").cached_ids(),
        Vec::<&str>::new()
    );
}

#[test]
fn retries_are_recorded_on_the_cached_result() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let sessions = Sessions::default();
    let session = sessions.open(&cache, specs(), Vec::new());
    let key = session.lock().expect("a fresh session").keys["p1"].clone();

    let rejecting = Fake::rejecting();
    let accepting = Fake::accepting();
    {
        let mut held = session.lock().expect("a fresh session");
        held.check(&Checker::new(&rejecting, table()), &cache, &proofs(&["p1"]))
            .expect("p1 is registered");
        held.check(&Checker::new(&rejecting, table()), &cache, &proofs(&["p1"]))
            .expect("p1 is registered");
        held.check(&Checker::new(&accepting, table()), &cache, &proofs(&["p1"]))
            .expect("p1 is registered");
    }

    let entry = cache
        .load::<PropertyResult>(&key)
        .expect("the third attempt was cached");
    assert_eq!(entry.retries, 2);
    assert_eq!(entry.status, "verified");
    assert_eq!(entry.preconditions, ["n > 0"]);
}

#[test]
fn a_verdict_lean_never_produced_is_not_cached() {
    let dir = TempDir::new().expect("a temporary directory");
    let cache = cache(&dir);
    let sessions = Sessions::default();

    // A proof with a sorry in it: accepted by this verifier, but never cacheable.
    let fake = Fake::accepting();
    let session = sessions.open(&cache, specs(), Vec::new());
    let key = session.lock().expect("a fresh session").keys["p1"].clone();
    let holed = vec![("p1".to_string(), "theorem t : True := by sorry".to_string())];
    let outcomes = session
        .lock()
        .expect("a fresh session")
        .check(&Checker::new(&fake, table()), &cache, &holed)
        .expect("p1 is registered");

    assert!(
        outcomes[0].verified(),
        "the session still reports what it was told"
    );
    assert_eq!(
        cache.load::<PropertyResult>(&key),
        None,
        "but nothing durable was written"
    );
}
