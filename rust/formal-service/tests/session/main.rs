//! Tests for sessions — registration, the cache round trip, and the lifetime.
//!
//! The property worth guarding hardest is the round trip: a proof accepted in one
//! session must be a cache hit in the next, and a proof Lean never actually saw
//! must never become one.

mod cache_round_trip;
mod checking;
mod comparing;
mod configuration;
mod exploring;
mod inducting;
mod lasso;
mod lifetime;
mod measuring;
mod on_a_lean_spec;
mod opening;
mod origins;
mod searching;
#[path = "../support/mod.rs"]
mod support;
mod the_spec_alone;
mod tracing;

use std::{
    sync::{
        Arc,
        Barrier,
    },
    time::Duration,
};

use formal_core::{
    hints::Table,
    lean_spec::LeanSpec,
    property::PropertySpec,
};
use formal_lean::{
    audit::UNAUDITED,
    run::Captured,
    verifier::{
        BatchEntry,
        LeanError,
        LeanResult,
    },
};
use formal_service::{
    cache::ProofCache,
    checker::{
        Checker,
        Verifier,
    },
    session::{
        Origin,
        Session,
        Sessions,
        search,
    },
};
use serde_json::json;
use support::Shared;
use tempfile::TempDir;

const PROOF: &str = "import Mathlib\ntheorem t : True := by trivial";

fn table() -> &'static Table {
    Table::shipped().expect("the shipped table is valid")
}

fn spec(id: &str, formal: &str) -> PropertySpec {
    PropertySpec {
        id: id.to_string(),
        description: "the result is never empty".to_string(),
        kind: "bound".to_string(),
        function: "f".to_string(),
        function_code: "def f(x): return x".to_string(),
        formal: formal.to_string(),
        preconditions: vec!["n > 0".to_string()],
        assumptions: vec!["strings modelled as List Char".to_string()],
    }
}

fn specs() -> Vec<PropertySpec> {
    vec![
        spec("p1", "forall x, f x = x"),
        spec("p2", "forall x, f x >= 0"),
    ]
}

fn proofs(ids: &[&str]) -> Vec<(String, String)> {
    ids.iter()
        .map(|id| ((*id).to_string(), PROOF.to_string()))
        .collect()
}

/// Answers as told, and remembers how often it was asked.
#[derive(Default)]
struct Fake {
    result: Option<LeanResult>,
    answers: Vec<(String, LeanResult)>,
    without_mathlib: bool,
    computed: Option<Captured>,
    programs: Shared<Vec<String>>,
    told: Shared<Vec<(String, Duration)>>,
    calls: Shared<usize>,
    seen: Shared<Vec<String>>,
    pause: Option<Duration>,
    meet: Option<Arc<Barrier>>,
    running: Shared<usize>,
    entered: Shared<Vec<usize>>,
    bounding: Shared<(usize, usize)>,
    lanes: usize,
    limit: Duration,
    takes_its_time: bool,
}

impl Fake {
    fn accepting() -> Self {
        Self {
            result: Some(LeanResult {
                success: true,
                output: "ok".to_string(),
                errors: Vec::new(),
                ..LeanResult::default()
            }),
            ..Self::default()
        }
    }

    fn wait(&self) {
        let Some(pause) = self.pause else {
            return;
        };
        let first = {
            let mut running = self.running.lock();
            *running += 1;
            let mut entered = self.entered.lock();
            entered.push(*running);
            entered.len() <= 2
        };
        if first && let Some(meet) = &self.meet {
            meet.wait();
        }
        std::thread::sleep(pause);
        *self.running.lock() -= 1;
    }

    fn rejecting() -> Self {
        Self {
            result: Some(LeanResult {
                success: false,
                output: "noise".to_string(),
                errors: vec![LeanError {
                    severity: "error".to_string(),
                    data: "unsolved goals".to_string(),
                    ..LeanError::default()
                }],
                ..LeanResult::default()
            }),
            ..Self::default()
        }
    }
}

impl Verifier for Fake {
    fn recheck(
        &self,
        result: LeanResult,
        _lean_code: &str,
        _spec: Option<(&str, &[&str])>,
        _timeout: Option<Duration>,
    ) -> LeanResult {
        result
    }

    fn recheck_batch(
        &self,
        results: Vec<(String, LeanResult)>,
        _timeout: Option<Duration>,
    ) -> Vec<(String, LeanResult)> {
        results
    }

    fn verify(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        self.wait();
        *self.calls.lock() += 1;
        self.seen.lock().push(lean_code.to_string());
        if lean_code.contains(".formal_symbolic") {
            {
                let mut bounding = self.bounding.lock();
                bounding.0 += 1;
                bounding.1 = bounding.1.max(bounding.0);
            }
            std::thread::sleep(Duration::from_millis(100));
            self.bounding.lock().0 -= 1;
        }
        let answered = self.answers.iter().find(|(code, _)| code == lean_code);
        if self.takes_its_time && answered.is_none() {
            std::thread::sleep(timeout.unwrap_or(self.limit));
        }
        answered.map_or_else(
            || self.result.clone().unwrap_or_default(),
            |(_, result)| result.clone(),
        )
    }

    fn compute(
        &self,
        program: &str,
        input: &str,
        timeout: Duration,
        _stop: &dyn Fn() -> bool,
    ) -> Option<Captured> {
        self.programs.lock().push(program.to_string());
        self.told.lock().push((input.to_string(), timeout));
        self.computed.clone()
    }

    fn limit(&self) -> Duration {
        self.limit
    }

    fn lanes(&self) -> usize {
        self.lanes
    }

    fn missing_import(&self, lean_code: &str) -> Option<String> {
        let imports = lean_code
            .lines()
            .any(|line| line.trim() == "import Mathlib");
        (self.without_mathlib && imports).then(|| "Mathlib".to_string())
    }

    fn verify_batch(
        &self,
        entries: &mut [BatchEntry],
        _timeout: Option<Duration>,
    ) -> Option<Vec<(String, LeanResult)>> {
        *self.calls.lock() += 1;
        self.seen
            .lock()
            .extend(entries.iter().map(|entry| entry.lean_code.clone()));
        let result = self.result.clone().unwrap_or_default();
        Some(
            entries
                .iter()
                .map(|entry| (entry.key.clone(), result.clone()))
                .collect(),
        )
    }
}

fn cache(dir: &TempDir) -> ProofCache {
    ProofCache::new(
        dir.path().join("cache"),
        Duration::from_hours(24 * 7),
        || Some("Lean".to_string()),
    )
}

fn printing(data: &[&str]) -> Fake {
    let output: Vec<String> = data
        .iter()
        .map(|data| json!({ "severity": "information", "data": data }).to_string())
        .collect();
    Fake {
        result: Some(LeanResult {
            success: true,
            output: output.join("\n"),
            errors: Vec::new(),
            ..LeanResult::default()
        }),
        ..Fake::default()
    }
}
