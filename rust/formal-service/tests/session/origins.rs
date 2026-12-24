//! The words that say where a verdict comes from.

use super::*;

#[test]
fn the_wire_spelling_is_what_the_guide_promises() {
    assert_eq!(Origin::Cache.as_str(), "cache");
    assert_eq!(Origin::Recovered.as_str(), "recovered");
    assert_eq!(Origin::Submitted.as_str(), "submitted");
}

#[test]
fn an_unproved_property_reads_as_submitted() {
    let dir = TempDir::new().expect("a temporary directory");
    let session = Sessions::default().open(&cache(&dir), specs(), Vec::new());
    assert_eq!(
        session.lock().expect("a fresh session").origin("p1"),
        Origin::Submitted
    );
}
