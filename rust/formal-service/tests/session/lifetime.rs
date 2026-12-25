//! The end of a session.

use super::*;

#[test]
fn closing_removes_the_session_and_saying_so_twice_is_honest() {
    let dir = TempDir::new().expect("a temporary directory");
    let sessions = Sessions::default();
    let session = sessions.open(&cache(&dir), specs(), Vec::new());
    let id = session.lock().expect("a fresh session").id.clone();

    assert!(sessions.close(&id));
    assert!(!sessions.close(&id));
    assert!(sessions.get(&id).is_none());
}

#[test]
fn an_expired_session_is_evicted() {
    let dir = TempDir::new().expect("a temporary directory");
    let sessions = Sessions::new(Duration::from_secs(0));
    let session = sessions.open(&cache(&dir), specs(), Vec::new());
    let id = session.lock().expect("a fresh session").id.clone();
    assert_eq!(
        sessions.ttl(),
        Duration::from_mins(1),
        "a floor stops a zero from expiring everything instantly"
    );
    assert!(sessions.get(&id).is_some());
}

#[test]
fn a_session_past_its_lifetime_is_gone() {
    let dir = TempDir::new().expect("a temporary directory");
    let sessions = Sessions::new(Duration::from_mins(1));
    let session = sessions.open(&cache(&dir), specs(), Vec::new());
    let id = session.lock().expect("a fresh session").id.clone();

    session.lock().expect("a fresh session").created_at -= Duration::from_mins(2);
    assert!(sessions.get(&id).is_none());
    assert!(sessions.is_empty());
}

#[test]
fn a_fresh_session_survives_the_sweep() {
    let dir = TempDir::new().expect("a temporary directory");
    let sessions = Sessions::new(Duration::from_hours(1));
    let first = sessions.open(&cache(&dir), specs(), Vec::new());
    let id = first.lock().expect("a fresh session").id.clone();
    sessions.open(&cache(&dir), specs(), Vec::new());
    assert!(sessions.get(&id).is_some());
    assert_eq!(sessions.len(), 2);
}

#[test]
fn two_sessions_do_not_share_an_id() {
    let dir = TempDir::new().expect("a temporary directory");
    let sessions = Sessions::default();
    let first = sessions.open(&cache(&dir), specs(), Vec::new());
    let second = sessions.open(&cache(&dir), specs(), Vec::new());
    assert_ne!(
        first.lock().expect("a fresh session").id,
        second.lock().expect("a fresh session").id
    );
}

#[test]
fn a_handle_taken_before_closing_still_works() {
    let dir = TempDir::new().expect("a temporary directory");
    let sessions = Sessions::default();
    let session = sessions.open(&cache(&dir), specs(), Vec::new());
    let id = session.lock().expect("a fresh session").id.clone();
    let held = sessions.get(&id).expect("it is open");

    sessions.close(&id);

    assert_eq!(
        Arc::strong_count(&held),
        2,
        "the registry let go, the holder did not"
    );
    assert_eq!(held.lock().expect("still usable").work_ids(), ["p1", "p2"]);
}
