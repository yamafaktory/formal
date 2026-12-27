//! What the tests of the command share.

use std::{
    collections::HashMap,
    time::Instant,
};

use formal_core::{
    lean_spec::Evaluated,
    property::PropertySpec,
};
use formal_service::{
    checker::Outcome,
    session::Session,
};
use serde_json::json;

pub(super) fn session(ids: &[&str]) -> Session {
    Session {
        id: "s".to_string(),
        created_at: Instant::now(),
        specs: ids
            .iter()
            .map(|id| PropertySpec {
                id: (*id).to_string(),
                ..PropertySpec::default()
            })
            .collect(),
        keys: HashMap::new(),
        verified: HashMap::new(),
        attempts: HashMap::new(),
        hits: HashMap::new(),
        stale: Vec::new(),
        recovered: Vec::new(),
        lean_spec: None,
        evaluated: Vec::new(),
        refuted: Vec::new(),
        vacuous: Vec::new(),
        unsearched: Vec::new(),
        bounded: Vec::new(),
        not_inductive: Vec::new(),
        measures: Vec::new(),
        inductive_together: Vec::new(),
        idle: Vec::new(),
        reached: Vec::new(),
        unreached: Vec::new(),
        stopped: Vec::new(),
        dead_ends: Vec::new(),
        symbolic: Vec::new(),
        learned: Vec::new(),
        too_few: Vec::new(),
        too_weak: Vec::new(),
        lints: Vec::new(),
        paired: Vec::new(),
    }
}

pub(super) fn failure(id: &str, hint: &str) -> Outcome {
    Outcome {
        line: Some(4),
        col: Some(2),
        ..Outcome::rejected(id, "", "omega could not prove the goal\nb ≤ -1", hint)
    }
}

pub(super) fn wrap() -> Evaluated {
    Evaluated {
        function: "R.wrap".to_string(),
        code: "ring.py wrap".to_string(),
        inputs: vec![json!([7, -3])],
        answers: vec![json!(1)],
        same: None,
        left_out: 0,
        unseeded: Vec::new(),
        refused: None,
    }
}
