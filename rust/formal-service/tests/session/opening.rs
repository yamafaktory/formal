//! What a session has to prove when it opens.

use super::*;

#[test]
fn everything_is_work_when_the_cache_is_empty() {
    let dir = TempDir::new().expect("a temporary directory");
    let sessions = Sessions::default();
    let session = sessions.open(&cache(&dir), specs(), Vec::new());
    let session = session.lock().expect("a fresh session");
    assert_eq!(session.work_ids(), ["p1", "p2"]);
    assert_eq!(session.cached_ids(), Vec::<&str>::new());
    assert!(!session.complete());
}

#[test]
fn distinct_properties_get_distinct_keys() {
    let dir = TempDir::new().expect("a temporary directory");
    let session = Sessions::default().open(&cache(&dir), specs(), Vec::new());
    let session = session.lock().expect("a fresh session");
    assert_ne!(session.keys["p1"], session.keys["p2"]);
}

#[test]
fn a_stale_property_is_reported_and_never_registered() {
    let dir = TempDir::new().expect("a temporary directory");
    let session = Sessions::default().open(&cache(&dir), specs(), vec!["p3".to_string()]);
    let session = session.lock().expect("a fresh session");
    assert_eq!(session.stale, ["p3"]);
    assert!(
        !session.complete(),
        "a stale property is unfinished business"
    );
    assert!(!session.work_ids().contains(&"p3"));
}

#[test]
fn the_session_is_retrievable_and_an_unknown_one_is_not() {
    let dir = TempDir::new().expect("a temporary directory");
    let sessions = Sessions::default();
    let opened = sessions.open(&cache(&dir), specs(), Vec::new());
    let id = opened.lock().expect("a fresh session").id.clone();
    assert!(sessions.get(&id).is_some());
    assert!(sessions.get("nothing").is_none());
}
