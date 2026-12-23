//! Tests for sessions — registration, the cache round trip, and the lifetime.
//!
//! The property worth guarding hardest is the round trip: a proof accepted in one
//! session must be a cache hit in the next, and a proof Lean never actually saw
//! must never become one.

mod support;

use std::{
    sync::{
        Arc,
        Barrier,
    },
    time::Duration,
};

use formal_core::{
    hints::Table,
    lean_spec::{
        Advice,
        LeanSpec,
    },
    property::{
        PropertyResult,
        PropertySpec,
    },
};
use formal_lean::{
    audit::UNAUDITED,
    run::Captured,
    verifier::{
        BatchEntry,
        LeanError,
        LeanResult,
        Pos,
    },
};
use formal_service::{
    cache::ProofCache,
    checker::{
        Checker,
        Outcome,
        Verifier,
    },
    session::{
        CompareError,
        NoAnswer,
        Origin,
        Session,
        Sessions,
        Unsearched,
        accepted_key,
        dead_ends,
        search,
    },
};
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

mod opening {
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
}

mod checking {
    use super::*;

    #[test]
    fn a_verified_proof_settles_the_property() {
        let dir = TempDir::new().expect("a temporary directory");
        let fake = Fake::accepting();
        let sessions = Sessions::default();
        let session = sessions.open(&cache(&dir), specs(), Vec::new());
        let mut session = session.lock().expect("a fresh session");
        let outcomes = session
            .check(
                &Checker::new(&fake, table()),
                &cache(&dir),
                &proofs(&["p1"]),
            )
            .expect("p1 is registered");
        assert_eq!(outcomes.len(), 1);
        assert!(outcomes[0].verified());
        assert_eq!(session.work_ids(), ["p2"]);
        assert_eq!(session.origin("p1"), Origin::Submitted);
    }

    #[test]
    fn a_failed_proof_stays_outstanding() {
        let dir = TempDir::new().expect("a temporary directory");
        let fake = Fake::rejecting();
        let session = Sessions::default().open(&cache(&dir), specs(), Vec::new());
        let mut session = session.lock().expect("a fresh session");
        session
            .check(
                &Checker::new(&fake, table()),
                &cache(&dir),
                &proofs(&["p1"]),
            )
            .expect("p1 is registered");
        assert_eq!(session.work_ids(), ["p1", "p2"]);
    }

    #[test]
    fn an_unregistered_id_is_rejected_before_lean_is_paid_for() {
        let dir = TempDir::new().expect("a temporary directory");
        let fake = Fake::accepting();
        let session = Sessions::default().open(&cache(&dir), specs(), Vec::new());
        let mut session = session.lock().expect("a fresh session");
        let error = session
            .check(
                &Checker::new(&fake, table()),
                &cache(&dir),
                &proofs(&["nope", "also"]),
            )
            .expect_err("neither is registered");
        assert_eq!(
            error.to_string(),
            "Not registered in this session: also, nope"
        );
        assert_eq!(*fake.calls.lock(), 0);
    }

    #[test]
    fn a_settled_property_is_not_rechecked() {
        let dir = TempDir::new().expect("a temporary directory");
        let fake = Fake::accepting();
        let checker = Checker::new(&fake, table());
        let cache = cache(&dir);
        let session = Sessions::default().open(&cache, specs(), Vec::new());
        let mut session = session.lock().expect("a fresh session");

        session
            .check(&checker, &cache, &proofs(&["p1"]))
            .expect("p1 is registered");
        let after_first = *fake.calls.lock();
        let again = session
            .check(&checker, &cache, &proofs(&["p1"]))
            .expect("p1 is registered");

        assert!(again.is_empty(), "nothing was left to check");
        assert_eq!(
            *fake.calls.lock(),
            after_first,
            "and so Lean was not asked again"
        );
    }

    #[test]
    fn nothing_to_check_runs_no_lean() {
        let dir = TempDir::new().expect("a temporary directory");
        let fake = Fake::accepting();
        let cache = cache(&dir);
        let session = Sessions::default().open(&cache, specs(), Vec::new());
        let mut session = session.lock().expect("a fresh session");
        let outcomes = session
            .check(&Checker::new(&fake, table()), &cache, &[])
            .expect("nothing is unregistered");
        assert_eq!(outcomes, []);
        assert_eq!(*fake.calls.lock(), 0);
    }

    #[test]
    fn attempts_are_counted_per_property() {
        let dir = TempDir::new().expect("a temporary directory");
        let fake = Fake::rejecting();
        let checker = Checker::new(&fake, table());
        let cache = cache(&dir);
        let session = Sessions::default().open(&cache, specs(), Vec::new());
        let mut session = session.lock().expect("a fresh session");

        for _ in 0..3 {
            session
                .check(&checker, &cache, &proofs(&["p1"]))
                .expect("p1 is registered");
        }
        session
            .check(&checker, &cache, &proofs(&["p2"]))
            .expect("p2 is registered");

        assert_eq!(session.attempts["p1"], 3);
        assert_eq!(session.attempts["p2"], 1);
    }
}

mod cache_round_trip {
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
}

mod lifetime {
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
}

mod configuration {
    use formal_lean::env::Env;

    use super::*;

    #[test]
    fn a_stated_lifetime_is_what_a_session_gets() {
        let sessions = Sessions::resolve(&Env::from_pairs([("SESSION_TTL_MINUTES", "5")]));
        assert_eq!(sessions.ttl(), Duration::from_mins(5));
    }

    #[test]
    fn a_lifetime_below_the_floor_is_raised_to_it() {
        let sessions = Sessions::resolve(&Env::from_pairs([("SESSION_TTL_MINUTES", "0")]));
        assert_eq!(sessions.ttl(), Duration::from_mins(1));
    }

    #[test]
    fn a_lifetime_that_is_not_a_number_leaves_the_default() {
        let sessions = Sessions::resolve(&Env::from_pairs([("SESSION_TTL_MINUTES", "soon")]));
        assert_eq!(sessions.ttl(), Duration::from_hours(1));
    }
}

mod origins {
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
}

mod on_a_lean_spec {
    use std::fs;

    use super::*;

    const SPEC: &str = include_str!("../../../tests/fixtures/lean_spec/Demo.lean");

    const PROOF: &str = "import Mathlib\n\nnamespace Demo\n\ntheorem double_even.holds : double_even := by\n  intro n\n  omega\n\nend Demo\n";

    fn lean_spec(dir: &TempDir, text: &str) -> LeanSpec {
        let path = dir.path().join("Demo.lean");
        fs::write(&path, text).expect("the spec is written");
        LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads")
    }

    fn proof() -> Vec<(String, String)> {
        vec![("Demo.double_even".to_string(), PROOF.to_string())]
    }

    #[test]
    fn a_failed_reading_of_the_spec_leaves_out_no_declaration() {
        let dir = TempDir::new().expect("a temporary directory");
        let spec = lean_spec(&dir, SPEC);
        let printed = [
            r#"formal-range {"name":"Demo.double_even","text":"def double_even : Prop :=\n  ∀ n, double n % 2 = 0"}"#,
            r#"formal-range {"name":"Demo.double_mono","text":"def double_mono : Prop := ∀ a b, a ≤ b → double a ≤ double b"}"#,
        ]
        .join("\n");
        let failed = LeanResult {
            success: false,
            output: serde_json::json!({ "severity": "information", "data": printed }).to_string(),
            ..LeanResult::default()
        };
        let fake = Fake {
            answers: vec![(spec.ranges(""), failed)],
            ..Fake::accepting()
        };
        let session = Sessions::default()
            .open_spec(&fake, &cache(&dir), spec.clone())
            .expect("Lean accepts the spec");
        let keys = session.lock().expect("a fresh session").keys.clone();
        assert_eq!(keys["Demo.double_mono"], spec.key("Demo.double_mono"));
    }

    fn rejecting_at(line: u32) -> Fake {
        Fake {
            result: Some(LeanResult {
                success: false,
                output: String::new(),
                errors: vec![LeanError {
                    severity: "error".to_string(),
                    data: "omega could not prove the goal".to_string(),
                    pos: Some(Pos {
                        line: Some(line),
                        column: Some(2),
                    }),
                    ..LeanError::default()
                }],
                ..LeanResult::default()
            }),
            ..Fake::default()
        }
    }

    #[test]
    fn the_proofs_of_a_spec_are_checked_at_once() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let session = Sessions::default()
            .open_spec(&Fake::accepting(), &cache, lean_spec(&dir, SPEC))
            .expect("Lean accepts the spec");
        let pausing = Fake {
            pause: Some(Duration::from_millis(50)),
            meet: Some(Arc::new(Barrier::new(2))),
            lanes: 2,
            ..Fake::accepting()
        };
        let mono = PROOF
            .replace(
                "double_even.holds : double_even",
                "double_mono.holds : double_mono",
            )
            .replace("intro n", "intro a b h");
        let proofs = vec![
            ("Demo.double_even".to_string(), PROOF.to_string()),
            ("Demo.double_mono".to_string(), mono),
        ];
        let outcomes = session
            .lock()
            .expect("a fresh session")
            .check(&Checker::new(&pausing, table()), &cache, &proofs)
            .expect("both ids are registered");
        let ids: Vec<&str> = outcomes.iter().map(|outcome| outcome.id.as_str()).collect();
        assert_eq!(ids, ["Demo.double_even", "Demo.double_mono"]);
        assert_eq!(pausing.entered.lock().iter().max(), Some(&2));
    }

    #[test]
    fn a_failed_proof_recovers_alone_once_the_first_runs_are_done() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let session = Sessions::default()
            .open_spec(&Fake::accepting(), &cache, lean_spec(&dir, SPEC))
            .expect("Lean accepts the spec");
        let failing = Fake {
            pause: Some(Duration::from_millis(20)),
            meet: Some(Arc::new(Barrier::new(2))),
            lanes: 2,
            ..Fake::rejecting()
        };
        let mono = PROOF
            .replace(
                "double_even.holds : double_even",
                "double_mono.holds : double_mono",
            )
            .replace("intro n", "intro a b h");
        let proofs = vec![
            ("Demo.double_even".to_string(), PROOF.to_string()),
            ("Demo.double_mono".to_string(), mono),
        ];
        let outcomes = session
            .lock()
            .expect("a fresh session")
            .check(&Checker::new(&failing, table()), &cache, &proofs)
            .expect("both ids are registered");
        assert!(outcomes.iter().all(|outcome| !outcome.verified()));
        let entered = failing.entered.lock().clone();
        assert!(entered.len() > 2, "the recovery chain ran: {entered:?}");
        assert_eq!(entered[..2].iter().max(), Some(&2), "{entered:?}");
        assert!(
            entered[2..].iter().all(|at_once| *at_once == 1),
            "{entered:?}"
        );
    }

    #[test]
    fn a_spec_lean_rejects_opens_no_session() {
        let dir = TempDir::new().expect("a temporary directory");
        let opened =
            Sessions::default().open_spec(&Fake::rejecting(), &cache(&dir), lean_spec(&dir, SPEC));
        assert!(
            matches!(opened, Err(CompareError::Rejected(_))),
            "{:?}",
            opened.err()
        );
    }

    fn unknown(what: &str) -> LeanResult {
        LeanResult {
            success: false,
            errors: vec![LeanError {
                severity: "error".to_string(),
                data: format!("unknown identifier '{what}'"),
                ..LeanError::default()
            }],
            ..LeanResult::default()
        }
    }

    fn needing_mathlib(dir: &TempDir, with_mathlib: LeanResult) -> Fake {
        let source = lean_spec(dir, SPEC).source;
        Fake {
            answers: vec![
                (source.clone(), unknown("ℝ")),
                (format!("import Mathlib\n{source}"), with_mathlib),
            ],
            ..Fake::accepting()
        }
    }

    #[test]
    fn a_spec_that_compiles_once_a_proof_imports_mathlib_opens_and_is_remembered() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = needing_mathlib(&dir, Fake::accepting().result.expect("an answer"));
        for _ in 0..2 {
            Sessions::default()
                .open_spec(&fake, &cache, lean_spec(&dir, SPEC))
                .expect("a proof can import Mathlib");
        }
        let source = lean_spec(&dir, SPEC).source;
        let alone = fake
            .seen
            .lock()
            .iter()
            .filter(|code| **code == source)
            .count();
        assert_eq!(alone, 1);
    }

    #[test]
    fn a_spec_whose_run_with_mathlib_gives_no_verdict_opens() {
        let dir = TempDir::new().expect("a temporary directory");
        let fake = needing_mathlib(&dir, LeanResult::default());
        let opened = Sessions::default().open_spec(&fake, &cache(&dir), lean_spec(&dir, SPEC));
        assert!(opened.is_ok(), "{:?}", opened.err());
    }

    #[test]
    fn without_mathlib_a_spec_lean_rejects_is_refused_at_once() {
        let dir = TempDir::new().expect("a temporary directory");
        let fake = Fake {
            without_mathlib: true,
            ..needing_mathlib(&dir, Fake::accepting().result.expect("an answer"))
        };
        let opened = Sessions::default().open_spec(&fake, &cache(&dir), lean_spec(&dir, SPEC));
        assert!(
            matches!(opened, Err(CompareError::Rejected(_))),
            "{:?}",
            opened.err()
        );
        let tried = fake
            .seen
            .lock()
            .iter()
            .any(|code| code.starts_with("import Mathlib\n"));
        assert!(!tried);
    }

    #[test]
    fn a_spec_lean_accepted_once_is_not_checked_alone_again() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = Fake::accepting();
        let source = lean_spec(&dir, SPEC).source;
        for _ in 0..2 {
            Sessions::default()
                .open_spec(&fake, &cache, lean_spec(&dir, SPEC))
                .expect("Lean accepts the spec");
        }
        let alone = fake
            .seen
            .lock()
            .iter()
            .filter(|code| **code == source)
            .count();
        assert_eq!(alone, 1);
    }

    #[test]
    fn every_property_of_the_spec_is_work() {
        let dir = TempDir::new().expect("a temporary directory");
        let session = Sessions::default()
            .open_spec(&Fake::default(), &cache(&dir), lean_spec(&dir, SPEC))
            .expect("Lean evaluates the spec");
        let session = session.lock().expect("a fresh session");
        assert_eq!(session.work_ids(), ["Demo.double_even", "Demo.double_mono"]);
    }

    #[test]
    fn lean_sees_the_proof_after_the_spec_and_held_to_its_statement() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = Fake::accepting();
        let session = Sessions::default()
            .open_spec(&Fake::default(), &cache, lean_spec(&dir, SPEC))
            .expect("Lean evaluates the spec");
        session
            .lock()
            .expect("a fresh session")
            .check(&Checker::new(&fake, table()), &cache, &proof())
            .expect("the property is registered");

        let seen = fake.seen.lock();
        let code = seen.first().expect("Lean was asked");
        assert!(
            code.starts_with("import Mathlib\nnamespace Demo\n"),
            "{code}"
        );
        assert!(
            code.ends_with("\n#formal_holds \"Demo.double_even\"\n"),
            "{code}"
        );
    }

    fn proving(dir: &TempDir, cache: &ProofCache, fake: &Fake) -> Vec<String> {
        let session = Sessions::default()
            .open_spec(&Fake::default(), cache, lean_spec(dir, SPEC))
            .expect("Lean evaluates the spec");
        let mut session = session.lock().expect("a fresh session");
        session
            .prove(
                &Checker::new(fake, table()),
                cache,
                &["Demo.double_even".to_string()],
            )
            .into_iter()
            .map(|outcome| outcome.id)
            .collect()
    }

    #[test]
    fn the_bounds_of_open_invariants_share_the_lanes_and_leave_one_free() {
        let machine = "namespace M\n\nstructure State where\n  n : Nat\n\ninductive Action where\n  | up\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .up => ⟨s.n + 1⟩\n\ndef a (s : State) : Prop := s.n < 7\ndef b (s : State) : Prop := s.n < 8\ndef c (s : State) : Prop := s.n < 9\n\nend M\n";
        for (lanes, together) in [(1, 1), (2, 1), (4, 3)] {
            let dir = TempDir::new().expect("a temporary directory");
            let cache = cache(&dir);
            let session = Sessions::default()
                .open_spec(&Fake::default(), &cache, lean_spec(&dir, machine))
                .expect("Lean evaluates the spec");
            let mut session = session.lock().expect("a fresh session");
            let fake = Fake {
                lanes,
                ..Fake::rejecting()
            };
            let ids: Vec<String> = session.work_ids().iter().map(ToString::to_string).collect();
            session.prove(&Checker::new(&fake, table()), &cache, &ids);
            assert_eq!(*fake.bounding.lock(), (0, together), "{lanes} lanes");
        }
    }

    #[test]
    fn a_property_the_tactics_prove_is_recovered() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = Fake::accepting();
        assert_eq!(proving(&dir, &cache, &fake), ["Demo.double_even"]);
        let session = Sessions::default()
            .open_spec(&Fake::default(), &cache, lean_spec(&dir, SPEC))
            .expect("Lean evaluates the spec");
        let session = session.lock().expect("a fresh session");
        assert_eq!(session.origin("Demo.double_even"), Origin::Cache);
    }

    #[test]
    fn the_attempt_on_a_core_spec_opens_with_its_definitions_and_holds_no_mathlib_tactic() {
        let dir = TempDir::new().expect("a temporary directory");
        let fake = rejecting_at(5);
        proving(&dir, &cache(&dir), &fake);
        let seen = fake.seen.lock();
        let code = seen.first().expect("Lean was asked");
        assert!(code.contains("simp only [Demo.double,"), "{code}");
        assert!(!code.contains("linarith"), "{code}");
    }

    fn attempt_line(dir: &TempDir) -> u32 {
        let index = lean_spec(dir, SPEC)
            .compose(
                "Demo.double_even",
                "theorem Demo.double_even.holds : Demo.double_even := by\n  sorry\n",
            )
            .lean_code
            .split('\n')
            .position(|line| line.starts_with("theorem Demo.double_even.holds"))
            .expect("the attempt is in the file");
        u32::try_from(index + 1).expect("a small file")
    }

    #[test]
    fn a_property_lean_answered_no_to_is_not_tried_again() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = rejecting_at(attempt_line(&dir));
        assert_eq!(proving(&dir, &cache, &fake), Vec::<String>::new());
        assert_eq!(proving(&dir, &cache, &fake), Vec::<String>::new());
        assert_eq!(*fake.calls.lock(), 1);
    }

    #[test]
    fn an_error_outside_the_attempt_is_tried_again() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = rejecting_at(1);
        proving(&dir, &cache, &fake);
        proving(&dir, &cache, &fake);
        assert_eq!(*fake.calls.lock(), 2);
    }

    #[test]
    fn a_property_lean_gave_no_answer_on_is_tried_again() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = Fake::default();
        proving(&dir, &cache, &fake);
        proving(&dir, &cache, &fake);
        assert_eq!(*fake.calls.lock(), 2);
    }

    #[test]
    fn an_attempt_that_ran_out_of_time_is_not_tried_again_within_the_hour() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = Fake {
            result: Some(LeanResult {
                errors: vec![LeanError {
                    severity: "error".to_string(),
                    data: "timeout".to_string(),
                    line: Some(0),
                    col: Some(0),
                    pos: None,
                }],
                ..LeanResult::default()
            }),
            ..Fake::default()
        };
        proving(&dir, &cache, &fake);
        proving(&dir, &cache, &fake);
        assert_eq!(*fake.calls.lock(), 1);
    }

    #[test]
    fn an_error_in_the_proof_names_the_proof_line() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let spec = lean_spec(&dir, SPEC);
        let omega = spec
            .compose("Demo.double_even", PROOF)
            .lean_code
            .split('\n')
            .position(|line| line == "  omega")
            .expect("the proof is in the file");
        let fake = rejecting_at(u32::try_from(omega + 1).expect("it fits"));
        let session = Sessions::default()
            .open_spec(&Fake::default(), &cache, spec)
            .expect("Lean evaluates the spec");
        let outcomes = session
            .lock()
            .expect("a fresh session")
            .check(&Checker::new(&fake, table()), &cache, &proof())
            .expect("the property is registered");
        let outcome = outcomes.first().expect("one outcome");
        assert_eq!((outcome.line, outcome.col), (Some(7), Some(2)));
    }

    #[test]
    fn an_error_in_the_spec_names_no_line() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = rejecting_at(3);
        let session = Sessions::default()
            .open_spec(&Fake::default(), &cache, lean_spec(&dir, SPEC))
            .expect("Lean evaluates the spec");
        let outcomes = session
            .lock()
            .expect("a fresh session")
            .check(&Checker::new(&fake, table()), &cache, &proof())
            .expect("the property is registered");
        let outcome = outcomes.first().expect("one outcome");
        assert_eq!((outcome.line, outcome.col), (None, None));
    }

    #[test]
    fn a_proof_stays_cached_until_the_spec_changes() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = Fake::accepting();
        let sessions = Sessions::default();
        sessions
            .open_spec(&Fake::default(), &cache, lean_spec(&dir, SPEC))
            .expect("Lean evaluates the spec")
            .lock()
            .expect("a fresh session")
            .check(&Checker::new(&fake, table()), &cache, &proof())
            .expect("the property is registered");

        let same = sessions
            .open_spec(&Fake::default(), &cache, lean_spec(&dir, SPEC))
            .expect("Lean evaluates the spec");
        assert_eq!(
            same.lock().expect("a fresh session").cached_ids(),
            ["Demo.double_even"]
        );
        let edited = sessions
            .open_spec(
                &Fake::default(),
                &cache,
                lean_spec(&dir, &SPEC.replace("n + n", "2 * n")),
            )
            .expect("Lean evaluates the spec");
        assert_eq!(
            edited.lock().expect("a fresh session").cached_ids(),
            Vec::<&str>::new()
        );
    }
}

mod comparing {
    use std::fs;

    use formal_service::session::{
        CompareError,
        SecondModel,
    };
    use serde_json::{
        Value,
        json,
    };

    use super::*;

    const SPEC: &str = "namespace Demo\n\n/-- code: src/double.rs double -/\ndef double (n : Nat) : Nat := n + n\n\ndef double.inputs : List Nat := [0, 1, 2]\n\ndef double_even : Prop := ∀ n, double n % 2 = 0\n\nend Demo\n";

    fn lean_spec(dir: &TempDir) -> LeanSpec {
        let path = dir.path().join("Demo.lean");
        fs::write(&path, SPEC).expect("the spec is written");
        LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads")
    }

    fn printing(data: &str) -> Fake {
        Fake {
            result: Some(LeanResult {
                success: true,
                output: json!({ "severity": "information", "data": data }).to_string(),
                errors: Vec::new(),
                ..LeanResult::default()
            }),
            ..Fake::default()
        }
    }

    fn evaluating() -> Fake {
        printing("formal-compare Demo.double [[0,0],[1,2],[2,4]]\n")
    }

    fn answers(code: &[Value]) -> Vec<(String, Vec<Value>)> {
        vec![("Demo.double".to_string(), code.to_vec())]
    }

    #[test]
    fn a_session_on_a_spec_that_compares_holds_the_inputs_lean_printed() {
        let dir = TempDir::new().expect("a temporary directory");
        let fake = evaluating();
        let session = Sessions::default()
            .open_spec(&fake, &cache(&dir), lean_spec(&dir))
            .expect("Lean evaluates the spec");
        let session = session.lock().expect("a fresh session");
        assert_eq!(session.evaluated.len(), 1);
        assert_eq!(session.evaluated[0].inputs, [json!(0), json!(1), json!(2)]);
        let seen = fake.seen.lock();
        assert!(
            seen.iter()
                .any(|code| code.contains("#eval IO.println (\"formal-compare Demo.double \"")),
            "{seen:?}"
        );
    }

    fn weighing(dir: &TempDir, weak: Option<(&str, &str)>) -> Session {
        let spec = lean_spec(dir);
        let mutation = spec.mutation(&spec.mutable());
        let printed = [
            "formal-mutant Demo.double\u{1f}0\u{1f}`-` for `+`\u{1f}false",
            "formal-mutant Demo.double\u{1f}1\u{1f}`n` for `n + n`\u{1f}true",
            "formal-lint Demo.double\u{1f}Nat subtraction stops at 0",
        ]
        .map(|data| json!({ "severity": "information", "data": data }).to_string())
        .join("\n");
        let search = spec.weak_search(&[("Demo.double", 0)], &["Demo.double_even"]);
        let line = search.lines[0].1;
        let fake = Fake {
            answers: vec![
                (
                    mutation,
                    LeanResult {
                        success: true,
                        output: printed,
                        ..LeanResult::default()
                    },
                ),
                (
                    search.lean_code,
                    LeanResult {
                        success: true,
                        output: weak.map_or_else(String::new, |(severity, data)| {
                            json!({
                                "severity": severity,
                                "data": data,
                                "pos": { "line": line, "column": 0 },
                            })
                            .to_string()
                        }),
                        ..LeanResult::default()
                    },
                ),
            ],
            ..evaluating()
        };
        let session = Sessions::default()
            .open_weighed(&fake, &cache(dir), spec)
            .expect("Lean evaluates the spec");
        session.lock().expect("a fresh session").clone()
    }

    fn advice(subject: &str, said: &str) -> Advice {
        Advice {
            subject: subject.to_string(),
            said: said.to_string(),
        }
    }

    #[test]
    fn a_mutant_with_the_specs_answers_says_the_inputs_are_too_few() {
        let dir = TempDir::new().expect("a temporary directory");
        let session = weighing(&dir, None);
        assert_eq!(
            session.too_few,
            [advice(
                "Demo.double",
                "inputs too few: `n` for `n + n` gives the same answers"
            )]
        );
        assert_eq!(
            session.lints,
            [advice("Demo.double", "Nat subtraction stops at 0")]
        );
    }

    #[test]
    fn a_property_the_search_passes_with_a_mutant_is_too_weak() {
        let dir = TempDir::new().expect("a temporary directory");
        let session = weighing(
            &dir,
            Some(("information", "Unable to find a counter-example")),
        );
        assert_eq!(
            session.too_weak,
            [advice(
                "Demo.double_even",
                "too weak: no counterexample when Demo.double uses `-` for `+`"
            )]
        );
    }

    #[test]
    fn a_property_whose_search_with_a_mutant_errs_is_not_too_weak() {
        let dir = TempDir::new().expect("a temporary directory");
        for data in [
            "Unknown constant `Demo.double_even.formal_weak_0`",
            "Failed to create a testable instance",
        ] {
            let session = weighing(&dir, Some(("error", data)));
            assert_eq!(session.too_weak, [], "{data}");
        }
    }

    #[test]
    fn the_spec_is_evaluated_once_per_text() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = evaluating();
        let sessions = Sessions::default();
        sessions
            .open_spec(&fake, &cache, lean_spec(&dir))
            .expect("Lean evaluates the spec");
        let again = sessions
            .open_spec(&fake, &cache, lean_spec(&dir))
            .expect("the cache answers");
        let evaluations = fake
            .seen
            .lock()
            .iter()
            .filter(|code| code.contains("formal-compare"))
            .count();
        assert_eq!(evaluations, 1);
        assert_eq!(
            again.lock().expect("a fresh session").evaluated[0].answers,
            [json!(0), json!(2), json!(4)]
        );
    }

    #[test]
    fn a_spec_lean_rejects_says_so_though_its_evaluation_fails_too() {
        let dir = TempDir::new().expect("a temporary directory");
        let refused =
            Sessions::default().open_spec(&Fake::rejecting(), &cache(&dir), lean_spec(&dir));
        assert!(
            matches!(refused, Err(CompareError::Rejected(_))),
            "{:?}",
            refused.map(|_| ())
        );
    }

    #[test]
    fn a_spec_lean_cannot_evaluate_opens_no_session() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let spec = lean_spec(&dir);
        cache.save(
            &accepted_key(&spec.key_source()),
            &json!({ "accepted": true }),
        );
        let refused = Sessions::default().open_spec(&Fake::rejecting(), &cache, spec);
        assert!(
            matches!(refused, Err(CompareError::Evaluation(ref why)) if why == "unsolved goals"),
            "{:?}",
            refused.map(|_| ())
        );
        let silent = Sessions::default().open_spec(&printing("nothing"), &cache, lean_spec(&dir));
        assert!(matches!(silent, Err(CompareError::Evaluation(_))));
    }

    const TWO: &str = "namespace Demo\n\n/-- code: src/double.rs double -/\ndef double (n : Nat) : Nat := n + n\n\ndef double.inputs : List Nat := [0, 1]\n\ndef double.valid (n : Nat) : Bool := n < 4294967296\n\n/-- code: src/double.rs same -/\ndef same (n : Nat) : Nat := n\n\ndef same.inputs : List Nat := [0]\n\ndef same.valid (n : Nat) : Bool := n < 4294967296\n\ndef double_even : Prop := ∀ n, double n % 2 = 0\n\nend Demo\n";

    fn failing_at_the_bounds(
        dir: &TempDir,
        cache: &ProofCache,
        failure: &LeanResult,
    ) -> (LeanSpec, Fake) {
        let path = dir.path().join("Demo.lean");
        fs::write(&path, TWO).expect("the spec is written");
        let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("it loads");
        cache.save(
            &accepted_key(&spec.key_source()),
            &json!({ "accepted": true }),
        );
        let fake = Fake {
            answers: vec![
                (
                    spec.evaluation(&["Demo.double", "Demo.same"]),
                    failure.clone(),
                ),
                (spec.evaluation(&["Demo.double"]), failure.clone()),
            ],
            result: Some(LeanResult {
                success: true,
                output: ["Demo.double [[0,0],[1,2]]", "Demo.same [[0,0]]"]
                    .map(|line| {
                        json!({ "severity": "information", "data": format!("formal-compare {line}\n") })
                            .to_string()
                    })
                    .join("\n"),
                ..LeanResult::default()
            }),
            ..Fake::default()
        };
        (spec, fake)
    }

    fn remembered_without_bounds(dir: &TempDir) -> Vec<Value> {
        fs::read_dir(dir.path().join("cache"))
            .expect("the cache is a directory")
            .filter_map(|entry| fs::read_to_string(entry.ok()?.path()).ok())
            .filter_map(|text| serde_json::from_str::<Value>(&text).ok())
            .filter(|entry| entry["found"] == json!(["Demo.double"]))
            .collect()
    }

    #[test]
    fn only_the_function_that_fails_at_its_bounds_is_drawn_without_them_and_says_so() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let failure = Fake::rejecting().result.expect("a result");
        let (spec, fake) = failing_at_the_bounds(&dir, &cache, &failure);
        for _ in 0..2 {
            let session = Sessions::default()
                .open_spec(&fake, &cache, spec.clone())
                .expect("Lean evaluates the spec without the bounds");
            let session = session.lock().expect("a fresh session");
            assert_eq!(session.evaluated[0].inputs, [json!(0), json!(1)]);
            let spec = session.lean_spec.as_ref().expect("a spec");
            assert_eq!(spec.bounded(), ["Demo.same"]);
            let said: Vec<Advice> = spec
                .code_advice(&[])
                .into_iter()
                .filter(|advice| advice.said.contains("bounds"))
                .collect();
            assert_eq!(
                said,
                [advice(
                    "Demo.double",
                    "no input drawn at the bounds of double.valid: Lean could not evaluate it there"
                )]
            );
        }
        let evaluations = fake
            .seen
            .lock()
            .iter()
            .filter(|code| code.contains("formal-compare"))
            .count();
        assert_eq!(
            evaluations, 4,
            "both, each alone, both again, then the cache"
        );
        let remembered = remembered_without_bounds(&dir);
        assert_eq!(remembered.len(), 1);
        assert_eq!(remembered[0]["until"], Value::Null);
    }

    #[test]
    fn bounds_that_ran_out_of_time_are_tried_again_later() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let (spec, fake) = failing_at_the_bounds(&dir, &cache, &LeanResult::default());
        Sessions::default()
            .open_spec(&fake, &cache, spec)
            .expect("Lean evaluates the spec without the bounds");
        let remembered = remembered_without_bounds(&dir);
        assert_eq!(remembered.len(), 1);
        assert!(remembered[0]["until"].is_u64(), "{remembered:?}");
    }

    fn failing(data: &str) -> LeanResult {
        LeanResult {
            errors: vec![LeanError {
                severity: "error".to_string(),
                data: data.to_string(),
                ..LeanError::default()
            }],
            ..LeanResult::default()
        }
    }

    #[test]
    fn a_lean_that_dies_at_the_bounds_is_remembered_for_an_hour_only() {
        for data in ["timeout", UNAUDITED] {
            let dir = TempDir::new().expect("a temporary directory");
            let cache = cache(&dir);
            let (spec, fake) = failing_at_the_bounds(&dir, &cache, &failing(data));
            Sessions::default()
                .open_spec(&fake, &cache, spec)
                .expect("Lean evaluates the spec without the bounds");
            let remembered = remembered_without_bounds(&dir);
            assert_eq!(remembered.len(), 1);
            assert!(remembered[0]["until"].is_u64(), "{data}: {remembered:?}");
        }
    }

    #[test]
    fn answers_whose_separation_ran_out_of_time_are_kept_for_an_hour_only() {
        for (separated, forever) in [
            (failing("timeout"), false),
            (failing(UNAUDITED), false),
            (failing("unknown constant"), true),
            (evaluating().result.expect("a result"), true),
        ] {
            let dir = TempDir::new().expect("a temporary directory");
            let cache = cache(&dir);
            let spec = lean_spec(&dir);
            let fake = Fake {
                answers: vec![(spec.separation(&["Demo.double"]), separated)],
                ..evaluating()
            };
            let key = spec.answers_key("Demo.double");
            Sessions::default()
                .open_spec(&fake, &cache, spec)
                .expect("Lean evaluates the spec");
            let entry: Value = cache.load(&key).expect("the answers are cached");
            assert_eq!(entry["until"].is_null(), forever, "{entry}");
        }
    }

    #[test]
    fn a_spec_lean_cannot_evaluate_costs_no_other_run() {
        for lanes in [1, 4] {
            let dir = TempDir::new().expect("a temporary directory");
            let cache = cache(&dir);
            let spec = lean_spec(&dir);
            cache.save(
                &accepted_key(&spec.key_source()),
                &json!({ "accepted": true }),
            );
            let fake = Fake {
                lanes,
                ..Fake::rejecting()
            };
            let refused = Sessions::default().open_weighed(&fake, &cache, spec);
            assert!(matches!(refused, Err(CompareError::Evaluation(_))));
            assert_eq!(*fake.calls.lock(), 1, "{lanes} lanes: the evaluation");
        }
    }

    #[test]
    fn the_runs_that_open_a_spec_share_the_lanes_and_leave_the_same_cache() {
        let kept = |lanes: usize| {
            let dir = TempDir::new().expect("a temporary directory");
            let cache = cache(&dir);
            let failure = Fake::rejecting().result.expect("a result");
            let (spec, fake) = failing_at_the_bounds(&dir, &cache, &failure);
            let fake = Fake {
                lanes,
                pause: Some(Duration::from_millis(50)),
                ..fake
            };
            Sessions::default()
                .open_weighed(&fake, &cache, spec)
                .expect("Lean evaluates the spec without the bounds");
            assert_eq!(fake.entered.lock().iter().max(), Some(&lanes));
            assert_eq!(mutations(&fake), 1);
            let mut entries: Vec<_> = fs::read_dir(dir.path().join("cache"))
                .expect("the cache is a directory")
                .filter_map(|entry| {
                    let entry = entry.ok()?;
                    Some((entry.file_name(), fs::read_to_string(entry.path()).ok()?))
                })
                .collect();
            entries.sort();
            (entries, *fake.calls.lock())
        };
        let alone = kept(1);
        assert_eq!(kept(2), alone);
        assert_eq!(kept(3), alone);
    }

    fn mutations(fake: &Fake) -> usize {
        fake.seen
            .lock()
            .iter()
            .filter(|code| code.contains("#formal_mutate "))
            .count()
    }

    #[test]
    fn only_a_weighed_session_asks_for_the_mutation() {
        let dir = TempDir::new().expect("a temporary directory");
        let fake = evaluating();
        let cache = cache(&dir);
        let sessions = Sessions::default();
        sessions
            .open_spec(&fake, &cache, lean_spec(&dir))
            .expect("Lean evaluates the spec");
        assert_eq!(mutations(&fake), 0);
        sessions
            .open_weighed(&fake, &cache, lean_spec(&dir))
            .expect("Lean evaluates the spec");
        assert_eq!(mutations(&fake), 1);
    }

    #[test]
    fn a_spec_that_needs_a_missing_mathlib_costs_no_run() {
        let dir = TempDir::new().expect("a temporary directory");
        let path = dir.path().join("Demo.lean");
        fs::write(&path, format!("import Mathlib\n\n{SPEC}")).expect("the spec is written");
        let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("it loads");
        let fake = Fake {
            without_mathlib: true,
            lanes: 4,
            ..evaluating()
        };
        let refused = Sessions::default().open_weighed(&fake, &cache(&dir), spec);
        assert!(matches!(refused, Err(CompareError::NoMathlib(_))));
        assert_eq!(*fake.calls.lock(), 0);
    }

    #[test]
    fn a_function_with_no_input_to_compare_never_matches() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        fs::create_dir_all(dir.path().join("src")).expect("created");
        fs::write(
            dir.path().join("src/double.rs"),
            "fn double(n: u64) -> u64 { 7 }\n",
        )
        .expect("written");
        for _ in 0..2 {
            let session = Sessions::default()
                .open_spec(
                    &printing("formal-compare Demo.double []\n"),
                    &cache,
                    lean_spec(&dir),
                )
                .expect("Lean evaluates the spec");
            let session = session.lock().expect("a fresh session");
            let comparison = session
                .compare(&cache, &answers(&[]))
                .expect("the function is compared");
            assert_eq!(comparison.matched, Vec::<String>::new());
            assert_eq!(comparison.uncompared, ["Demo.double"]);
            let spec = session.lean_spec.as_ref().expect("a spec");
            let key = spec
                .match_key("Demo.double", &[])
                .expect("formal read the code");
            cache.save(&key, &json!({ "matched": true }));
            assert_eq!(session.kept(&cache), Vec::<&str>::new());
        }
    }

    #[test]
    fn code_that_answers_what_the_spec_answers_matches_and_other_code_differs() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let session = Sessions::default()
            .open_spec(&evaluating(), &cache, lean_spec(&dir))
            .expect("Lean evaluates the spec");
        let session = session.lock().expect("a fresh session");

        let same = session
            .compare(&cache, &answers(&[json!(0), json!(2), json!(4)]))
            .expect("the function is compared");
        assert_eq!(same.matched, ["Demo.double"]);
        assert_eq!(same.differed, []);

        let other = session
            .compare(&cache, &answers(&[json!(0), json!(1), json!(4)]))
            .expect("the function is compared");
        assert_eq!(other.matched, Vec::<String>::new());
        let [difference] = other.differed.as_slice() else {
            panic!("one difference, got {:?}", other.differed);
        };
        assert_eq!(
            (&difference.input, &difference.spec, &difference.code),
            (&json!(1), &json!(2), &json!(1))
        );
    }

    fn paired(dir: &TempDir) -> (formal_core::lean_spec::Second, ProofCache) {
        let code = dir.path().join("src/double.rs");
        fs::create_dir_all(code.parent().expect("a directory")).expect("created");
        fs::write(&code, "fn double(n: u64) -> u64 {\n    2 * n\n}\n").expect("written");
        let other = dir.path().join("Twice.lean");
        fs::write(
            &other,
            SPEC.replace("Demo", "Twice")
                .replace("n + n", "2 * n + n / 7"),
        )
        .expect("written");
        let second = lean_spec(dir)
            .second(&LeanSpec::load(other.to_str().expect("text")).expect("it loads"))
            .expect("the models pair");
        (second, cache(dir))
    }

    fn opened(cache: &ProofCache, dir: &TempDir) -> Session {
        let session = Sessions::default()
            .open_spec(&evaluating(), cache, lean_spec(dir))
            .expect("Lean evaluates the spec");
        session.lock().expect("a fresh session").clone()
    }

    const APART: &str = "formal-apart Demo.double {\"apart\":[[7,14,15]],\"tried\":1029}\n";

    #[test]
    fn each_input_where_a_second_model_answers_apart_joins_the_inputs_the_code_answers() {
        let dir = TempDir::new().expect("a temporary directory");
        let (second, cache) = paired(&dir);
        let mut session = opened(&cache, &dir);
        session
            .compare(&cache, &answers(&[json!(0), json!(2), json!(4)]))
            .expect("the function is compared");
        assert_eq!(session.kept(&cache), ["Demo.double"]);
        session.pair(&printing(APART), &cache, &second, &[]);
        assert_eq!(
            session.evaluated[0].inputs,
            [json!(0), json!(1), json!(2), json!(7)]
        );
        assert_eq!(
            session.evaluated[0].answers,
            [json!(0), json!(2), json!(4), json!(14)]
        );
        assert_eq!(session.kept(&cache), Vec::<&str>::new());
        session
            .compare(&cache, &answers(&[json!(0), json!(2), json!(4), json!(14)]))
            .expect("the function is compared");
        let mut again = opened(&cache, &dir);
        again.pair(&Fake::default(), &cache, &second, &[]);
        assert_eq!(again.kept(&cache), ["Demo.double"]);
        assert!(
            matches!(&again.paired[0].1, SecondModel::Searched(apart) if apart.tried == 1029),
            "{:?}",
            again.paired
        );
    }

    #[test]
    fn a_search_that_gives_no_answer_is_kept_so_the_inputs_stay_the_same() {
        let dir = TempDir::new().expect("a temporary directory");
        let (second, cache) = paired(&dir);
        let mut session = opened(&cache, &dir);
        session.pair(&printing(""), &cache, &second, &[]);
        assert_eq!(session.paired[0].1, SecondModel::Unanswered);
        let mut again = opened(&cache, &dir);
        again.pair(&printing(APART), &cache, &second, &[]);
        assert_eq!(again.paired[0].1, SecondModel::Unanswered);
        assert_eq!(again.evaluated[0].inputs, [json!(0), json!(1), json!(2)]);
    }

    fn entries(dir: &TempDir) -> Vec<std::path::PathBuf> {
        fs::read_dir(dir.path().join("cache"))
            .expect("the cache is a directory")
            .filter_map(|entry| Some(entry.ok()?.path()))
            .collect()
    }

    #[test]
    fn a_search_that_lean_did_not_finish_is_tried_again_after_an_hour() {
        for data in ["timeout", UNAUDITED] {
            let dir = TempDir::new().expect("a temporary directory");
            let (second, cache) = paired(&dir);
            let mut session = opened(&cache, &dir);
            let before = entries(&dir);
            let fake = Fake {
                result: Some(failing(data)),
                ..Fake::rejecting()
            };
            session.pair(&fake, &cache, &second, &[]);
            assert_eq!(session.paired[0].1, SecondModel::Unanswered);
            let added: Vec<_> = entries(&dir)
                .into_iter()
                .filter(|path| !before.contains(path))
                .collect();
            assert_eq!(added.len(), 1, "{added:?}");
            let text = fs::read_to_string(&added[0]).expect("the entry reads");
            let mut entry: Value = serde_json::from_str(&text).expect("the entry is JSON");
            assert!(entry["until"].is_u64(), "{data}: {text}");

            let mut soon = opened(&cache, &dir);
            soon.pair(&printing(APART), &cache, &second, &[]);
            assert_eq!(soon.paired[0].1, SecondModel::Unanswered);

            entry["until"] = json!(1);
            fs::write(&added[0], entry.to_string()).expect("written");
            let mut later = opened(&cache, &dir);
            later.pair(&printing(APART), &cache, &second, &[]);
            assert!(matches!(later.paired[0].1, SecondModel::Searched(_)));
        }
    }

    #[test]
    fn a_second_model_that_fails_at_the_bounds_is_searched_without_them() {
        let dir = TempDir::new().expect("a temporary directory");
        let (_, cache) = paired(&dir);
        let bounded = SPEC.replace(
            "def double_even",
            "def double.valid (n : Nat) : Bool := n < 4294967296\n\ndef double_even",
        );
        fs::write(dir.path().join("Demo.lean"), bounded).expect("written");
        let load = |name: &str| {
            LeanSpec::load(dir.path().join(name).to_str().expect("text")).expect("it loads")
        };
        let spec = load("Demo.lean");
        let second = spec.second(&load("Twice.lean")).expect("the models pair");
        let session = Sessions::default()
            .open_spec(&evaluating(), &cache, spec.clone())
            .expect("Lean evaluates the spec");
        let mut session = session.lock().expect("a fresh session").clone();
        let pairs: Vec<_> = second.pairs.iter().collect();
        let fake = Fake {
            answers: vec![(spec.apart(&second, &pairs), LeanResult::default())],
            ..printing(APART)
        };
        session.pair(&fake, &cache, &second, &[]);
        assert!(
            matches!(&session.paired[0].1, SecondModel::Searched(apart) if apart.tried == 1029),
            "{:?}",
            session.paired
        );
    }

    #[test]
    fn a_pair_lean_proves_equal_is_not_searched() {
        let dir = TempDir::new().expect("a temporary directory");
        let (second, cache) = paired(&dir);
        let mut session = opened(&cache, &dir);
        let fake = printing(APART);
        session.pair(&fake, &cache, &second, &second.spec.properties);
        assert_eq!(session.paired[0].1, SecondModel::Proved);
        assert_eq!(session.evaluated[0].inputs, [json!(0), json!(1), json!(2)]);
        assert!(
            fake.seen
                .lock()
                .iter()
                .all(|code| !code.contains("formal-apart")),
            "{:?}",
            fake.seen.lock()
        );
    }

    #[test]
    fn a_match_holds_while_the_spec_and_the_file_of_the_code_read_the_same() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let code = dir.path().join("src/double.rs");
        fs::create_dir_all(code.parent().expect("a directory")).expect("created");
        let write = |text: &str| fs::write(&code, text).expect("written");
        let open = || {
            Sessions::default()
                .open_spec(&evaluating(), &cache, lean_spec(&dir))
                .expect("Lean evaluates the spec")
        };
        let same = answers(&[json!(0), json!(2), json!(4)]);
        let other = answers(&[json!(0), json!(1), json!(4)]);
        let kept = || {
            let session = open();
            let session = session.lock().expect("a fresh session");
            session
                .compare(&cache, &[])
                .expect("nothing to compare")
                .kept
        };
        write("const ONE: u64 = 1;\n\nfn double(n: u64) -> u64 {\n    n + n * ONE\n}\n");
        assert_eq!(kept(), Vec::<String>::new());
        {
            let session = open();
            let session = session.lock().expect("a fresh session");
            write("const ONE: u64 = 1;\n\nfn double(n: u64) -> u64 {\n    2 * n * ONE\n}\n");
            session
                .compare(&cache, &same)
                .expect("the function is compared");
        }
        assert_eq!(kept(), Vec::<String>::new());
        let session = open();
        let session = session.lock().expect("a fresh session");
        session
            .compare(&cache, &same)
            .expect("the function is compared");
        assert_eq!(session.kept(&cache), ["Demo.double"]);
        assert_eq!(kept(), ["Demo.double"]);
        write("const ONE: u64 = 2;\n\nfn double(n: u64) -> u64 {\n    2 * n * ONE\n}\n");
        assert_eq!(session.kept(&cache), Vec::<&str>::new());
        assert_eq!(kept(), Vec::<String>::new());
        write("const ONE: u64 = 1;\n\nfn double(n: u64) -> u64 {\n    2 * n * ONE\n}\n");
        assert_eq!(kept(), ["Demo.double"]);
        session
            .compare(&cache, &other)
            .expect("the function is compared");
        assert_eq!(kept(), Vec::<String>::new());
    }

    #[test]
    fn an_unknown_function_or_a_wrong_count_of_answers_is_refused() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let session = Sessions::default()
            .open_spec(&evaluating(), &cache, lean_spec(&dir))
            .expect("Lean evaluates the spec");
        let session = session.lock().expect("a fresh session");

        let unknown = session.compare(
            &cache,
            &[
                ("Demo.triple".to_string(), Vec::new()),
                ("Demo.double".to_string(), vec![json!(0)]),
            ],
        );
        assert!(
            matches!(unknown, Err(CompareError::Unknown(ref names)) if names == &["Demo.triple"]),
            "{unknown:?}"
        );
        let short = session.compare(&cache, &answers(&[json!(0)]));
        assert!(
            matches!(
                short,
                Err(CompareError::Count {
                    answers: 1,
                    inputs: 3,
                    ..
                })
            ),
            "{short:?}"
        );
    }
}

mod searching {
    use std::fs;

    use serde_json::json;

    use super::*;

    const SPEC: &str = "namespace Demo\n\ndef double (n : Nat) : Nat := n + n\n\ndef double_odd : Prop := ∀ n, double n % 2 = 1\n\ndef double_mono : Prop := ∀ a b, a ≤ b → double a ≤ double b\n\nend Demo\n";

    const FOUND: &str = "\n===================\nFound a counter-example!\nn := 0\nissue: 0 = 1 does not hold\n(0 shrinks)\n-------------------";

    fn lean_spec(dir: &TempDir) -> LeanSpec {
        let path = dir.path().join("Demo.lean");
        fs::write(&path, SPEC).expect("the spec is written");
        LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads")
    }

    fn answering(spec: &LeanSpec, said: &[(&str, &str)]) -> Fake {
        let ids: Vec<&str> = spec.properties.iter().map(String::as_str).collect();
        let search = spec.search(&ids);
        let output: Vec<String> = said
            .iter()
            .map(|(id, data)| {
                let line = search
                    .lines
                    .iter()
                    .find(|(searched, _)| searched == id)
                    .map(|(_, line)| *line)
                    .expect("the property is searched");
                json!({ "severity": "error", "data": data, "pos": { "line": line, "column": 0 } })
                    .to_string()
            })
            .collect();
        Fake {
            result: Some(LeanResult {
                success: false,
                output: output.join("\n"),
                errors: Vec::new(),
                ..LeanResult::default()
            }),
            ..Fake::default()
        }
    }

    const SPLIT: &str =
        "unsolved goals\ncase left\nn : Nat\n⊢ double n % 2 = 0\n\ncase right\nn : Nat\n⊢ n = 5";

    fn goals_answering(spec: &LeanSpec, said: &[(&str, &str)]) -> Fake {
        let goals: Vec<&str> = said.iter().map(|(goal, _)| *goal).collect();
        let search = spec.goal_search(&goals);
        let output: Vec<String> = said
            .iter()
            .zip(&search.lines)
            .map(|((_, data), (_, line))| {
                json!({ "severity": "error", "data": data, "pos": { "line": line, "column": 0 } })
                    .to_string()
            })
            .collect();
        Fake {
            answers: vec![(
                search.lean_code,
                LeanResult {
                    output: output.join("\n"),
                    ..LeanResult::default()
                },
            )],
            ..Fake::default()
        }
    }

    fn rerunning(mut fake: Fake, spec: &LeanSpec, failed: &[Outcome]) -> Fake {
        fake.answers.extend(failed.iter().map(|outcome| {
            (
                spec.typed_goals(&outcome.id, &outcome.lean_code),
                LeanResult {
                    errors: vec![LeanError {
                        severity: "error".to_string(),
                        data: outcome.error.clone(),
                        ..LeanError::default()
                    }],
                    ..LeanResult::default()
                },
            )
        }));
        fake
    }

    #[test]
    fn a_false_goal_a_failed_proof_leaves_is_a_dead_end_and_the_answer_is_kept() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let spec = lean_spec(&dir);
        let fake = goals_answering(
            &spec,
            &[
                (
                    "∀ (n : Nat), double n % 2 = 0",
                    "Unable to find a counter-example",
                ),
                ("∀ (n : Nat), n = 5", FOUND),
            ],
        );
        let failed = [Outcome::rejected("Demo.double_odd", "", SPLIT, "")];
        let fake = rerunning(fake, &spec, &failed);
        let found = dead_ends(&fake, &cache, &spec, &failed);
        let [dead] = found.as_slice() else {
            panic!("one dead end, got {found:?}");
        };
        assert_eq!(dead.id, "Demo.double_odd");
        assert_eq!(
            dead.to_string(),
            "dead end: case right fails for n := 0 (0 = 1 does not hold). No tactic proves it, so go back to the step that made it."
        );
        let again = Fake::default();
        assert_eq!(dead_ends(&again, &cache, &spec, &failed), found);
        assert_eq!(*again.calls.lock(), 0);
    }

    #[test]
    fn goals_without_a_case_are_named_by_their_place() {
        let dir = TempDir::new().expect("a temporary directory");
        let spec = lean_spec(&dir);
        let fake = goals_answering(
            &spec,
            &[
                ("∀ (n : Nat), n = 4", FOUND),
                ("∀ (n : Nat), n = 5", FOUND),
                ("∀ (n : Nat), n = 6", FOUND),
            ],
        );
        let two = "unsolved goals\nn : Nat\n⊢ n = 4\n\nn : Nat\n⊢ n = 5";
        let one = "unsolved goals\nn : Nat\n⊢ n = 6";
        let failed = [
            Outcome::rejected("Demo.double_odd", "", two, ""),
            Outcome::rejected("Demo.double_mono", "", one, ""),
        ];
        let fake = rerunning(fake, &spec, &failed);
        let goals: Vec<String> = dead_ends(&fake, &cache(&dir), &spec, &failed)
            .into_iter()
            .map(|dead| format!("{} {}", dead.id, dead.goal))
            .collect();
        assert_eq!(
            goals,
            [
                "Demo.double_odd goal 1",
                "Demo.double_odd goal 2",
                "Demo.double_mono the goal"
            ]
        );
    }

    #[test]
    fn a_goal_whose_text_runs_code_is_never_searched() {
        let dir = TempDir::new().expect("a temporary directory");
        let spec = lean_spec(&dir);
        let error = "unsolved goals\n⊢ IO.println \"x\" = pure ()";
        let failed = [Outcome::rejected("Demo.double_odd", "", error, "")];
        let fake = rerunning(Fake::default(), &spec, &failed);
        assert_eq!(dead_ends(&fake, &cache(&dir), &spec, &failed), []);
        assert_eq!(*fake.seen.lock(), [spec.typed_goals("Demo.double_odd", "")]);
    }

    #[test]
    fn a_counterexample_lean_found_is_a_refutation_and_the_property_stays_work() {
        let dir = TempDir::new().expect("a temporary directory");
        let spec = lean_spec(&dir);
        let fake = answering(
            &spec,
            &[
                ("Demo.double_odd", FOUND),
                ("Demo.double_mono", "Unable to find a counter-example"),
            ],
        );
        let session = Sessions::default()
            .open_spec(&fake, &cache(&dir), spec)
            .expect("the spec compares nothing");
        let session = session.lock().expect("a fresh session");
        let [refutation] = session.refuted.as_slice() else {
            panic!("one refutation, got {:?}", session.refuted);
        };
        assert_eq!(refutation.id, "Demo.double_odd");
        assert_eq!(refutation.counterexample, ["n := 0"]);
        assert_eq!(refutation.issue, "0 = 1 does not hold");
        assert_eq!(session.work_ids(), ["Demo.double_odd", "Demo.double_mono"]);
    }

    #[test]
    fn a_search_that_never_met_the_hypotheses_marks_the_property_vacuous_and_keeps_it_work() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let spec = lean_spec(&dir);
        let fake = answering(
            &spec,
            &[
                ("Demo.double_odd", "Unable to find a counter-example"),
                (
                    "Demo.double_mono",
                    "Gave up after failing to generate values that fulfill the preconditions 100 times.",
                ),
            ],
        );
        let sessions = Sessions::default();
        for _ in 0..2 {
            let session = sessions
                .open_spec(&fake, &cache, spec.clone())
                .expect("the spec compares nothing");
            let session = session.lock().expect("a fresh session");
            assert_eq!(session.vacuous, ["Demo.double_mono"]);
            assert_eq!(session.refuted, []);
            assert_eq!(session.work_ids(), ["Demo.double_odd", "Demo.double_mono"]);
        }
        let search_file = spec
            .search(&["Demo.double_odd", "Demo.double_mono"])
            .lean_code;
        let searches = fake
            .seen
            .lock()
            .iter()
            .filter(|code| **code == search_file)
            .count();
        assert_eq!(searches, 1);
    }

    fn ending(data: Option<&str>, limit: Duration) -> Fake {
        Fake {
            result: Some(LeanResult {
                errors: data
                    .map(|data| LeanError {
                        severity: "error".to_string(),
                        data: data.to_string(),
                        ..LeanError::default()
                    })
                    .into_iter()
                    .collect(),
                ..LeanResult::default()
            }),
            limit,
            ..Fake::default()
        }
    }

    #[test]
    fn a_search_that_ran_out_of_time_is_run_again_only_under_another_limit() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let spec = lean_spec(&dir);
        for (seconds, runs) in [(6, 4), (6, 0), (90, 4), (90, 0)] {
            let fake = ending(Some("timeout"), Duration::from_secs(seconds));
            let found = search(&fake, &cache, &spec);
            assert_eq!(found.unsearched.len(), spec.properties.len());
            assert!(
                found
                    .unsearched
                    .iter()
                    .all(|lost| lost.why == NoAnswer::Time)
            );
            assert_eq!(fake.seen.lock().len(), runs, "{seconds}");
        }
    }

    #[test]
    fn a_search_that_runs_out_of_time_keeps_what_the_bare_one_finds() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let spec = lean_spec(&dir);
        let bare = answering(
            &spec.bare(),
            &[
                ("Demo.double_odd", FOUND),
                (
                    "Demo.double_mono",
                    "Failed to create an instance.\nWhat to do:",
                ),
            ],
        );
        let late = Fake {
            answers: vec![(
                spec.search(&["Demo.double_odd", "Demo.double_mono"])
                    .lean_code,
                ending(Some("timeout"), Duration::ZERO)
                    .result
                    .expect("the run ends"),
            )],
            ..bare
        };
        let found = search(&late, &cache, &spec);
        assert_eq!(found.refuted.len(), 1);
        assert_eq!(found.refuted[0].id, "Demo.double_odd");
        assert_eq!(
            found.unsearched,
            [Unsearched {
                id: "Demo.double_mono".to_string(),
                why: NoAnswer::Time,
            }]
        );
    }

    #[test]
    fn a_goal_search_that_ran_out_of_time_is_not_run_again_at_the_next_check() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let spec = lean_spec(&dir);
        let failed = [Outcome::rejected("Demo.double_odd", "", SPLIT, "")];
        let runs = || {
            let late = ending(Some("timeout"), Duration::from_secs(6));
            let fake = rerunning(late, &spec, &failed);
            assert_eq!(dead_ends(&fake, &cache, &spec, &failed), []);
            let seen = fake.seen.lock();
            seen.iter()
                .filter(|code| code.contains("plausible (config"))
                .count()
        };
        assert_eq!(runs(), 4);
        assert_eq!(runs(), 0);
    }

    #[test]
    fn a_remembered_timeout_is_not_remembered_for_longer_by_a_second_open() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let spec = lean_spec(&dir);
        let written = || -> Vec<(std::path::PathBuf, std::time::SystemTime)> {
            let mut files = vec![dir.path().to_path_buf()];
            let mut found = Vec::new();
            while let Some(path) = files.pop() {
                if path.is_dir() {
                    files.extend(
                        std::fs::read_dir(&path)
                            .expect("the directory reads")
                            .map(|entry| entry.expect("the entry reads").path()),
                    );
                } else {
                    let changed = path.metadata().and_then(|found| found.modified());
                    found.push((path, changed.expect("the file has a time")));
                }
            }
            found.sort();
            found
        };
        search(
            &ending(Some("timeout"), Duration::from_secs(6)),
            &cache,
            &spec,
        );
        let before = written();
        assert!(before.len() > 1);
        std::thread::sleep(Duration::from_millis(20));
        search(
            &ending(Some("timeout"), Duration::from_secs(6)),
            &cache,
            &spec,
        );
        assert_eq!(written(), before);
    }

    #[test]
    fn a_search_where_lean_died_is_said_and_run_again_only_after_an_hour() {
        for (said, runs) in [(None, [2, 2]), (Some(UNAUDITED), [4, 0])] {
            let dir = TempDir::new().expect("a temporary directory");
            let cache = cache(&dir);
            let spec = lean_spec(&dir);
            for runs in runs {
                let fake = ending(said, Duration::from_secs(60));
                let found = search(&fake, &cache, &spec);
                assert_eq!(found.unsearched.len(), spec.properties.len());
                assert!(
                    found
                        .unsearched
                        .iter()
                        .all(|lost| lost.why == NoAnswer::Silent)
                );
                assert_eq!(fake.seen.lock().len(), runs);
            }
        }
    }

    #[test]
    fn a_slow_property_leaves_time_for_the_others_on_any_number_of_lanes() {
        for lanes in [1, 2, 4] {
            let dir = TempDir::new().expect("a temporary directory");
            let cache = cache(&dir);
            let spec = lean_spec(&dir);
            let last = spec.properties.last().expect("a property").clone();
            let alone = spec.search(&[last.as_str()]);
            let found = json!({
                "severity": "error",
                "data": FOUND,
                "pos": { "line": alone.lines[0].1, "column": 0 },
            });
            let fake = Fake {
                answers: vec![(
                    alone.lean_code,
                    LeanResult {
                        output: found.to_string(),
                        ..LeanResult::default()
                    },
                )],
                takes_its_time: true,
                lanes,
                ..ending(Some("timeout"), Duration::from_millis(600))
            };
            let answers = search(&fake, &cache, &spec);
            assert_eq!(answers.refuted.len(), 1, "{lanes} lanes");
            assert_eq!(answers.refuted[0].id, last);
            assert!(
                answers
                    .unsearched
                    .iter()
                    .all(|lost| lost.why == NoAnswer::Time)
            );
        }
    }

    #[test]
    fn each_property_without_an_answer_says_what_its_own_search_did() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let spec = lean_spec(&dir);
        let first = spec.search(&[spec.properties[0].as_str()]).lean_code;
        let timed_out = ending(Some("timeout"), Duration::ZERO)
            .result
            .expect("the run ends");
        let fake = Fake {
            answers: vec![(first, timed_out)],
            ..ending(Some(UNAUDITED), Duration::from_secs(60))
        };
        for _ in 0..2 {
            let why: Vec<NoAnswer> = search(&fake, &cache, &spec)
                .unsearched
                .into_iter()
                .map(|lost| lost.why)
                .collect();
            assert_eq!(why, [NoAnswer::Time, NoAnswer::Silent]);
        }
    }

    #[test]
    fn a_property_that_kills_lean_costs_no_other_its_answer() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let spec = lean_spec(&dir);
        let alone = spec.search(&["Demo.double_mono"]);
        let found = json!({
            "severity": "error",
            "data": FOUND,
            "pos": { "line": alone.lines[0].1, "column": 0 },
        });
        let fake = Fake {
            answers: vec![(
                alone.lean_code,
                LeanResult {
                    output: found.to_string(),
                    ..LeanResult::default()
                },
            )],
            ..ending(Some(UNAUDITED), Duration::from_secs(60))
        };
        let answers = search(&fake, &cache, &spec);
        let refuted: Vec<&str> = answers.refuted.iter().map(|one| one.id.as_str()).collect();
        assert_eq!(refuted, ["Demo.double_mono"]);
        assert_eq!(answers.unsearched.len(), spec.properties.len() - 1);
        assert_eq!(fake.seen.lock().len(), 4);
    }

    #[test]
    fn a_search_that_dies_partway_keeps_its_answers_and_asks_only_for_the_rest() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let spec = lean_spec(&dir);
        let mut early = answering(&spec, &[("Demo.double_odd", FOUND)])
            .result
            .expect("the run ends");
        early.errors = [FOUND, UNAUDITED]
            .map(|data| LeanError {
                severity: "error".to_string(),
                data: data.to_string(),
                ..LeanError::default()
            })
            .to_vec();
        let ids: Vec<&str> = spec.properties.iter().map(String::as_str).collect();
        let rest = spec.bare().search(&["Demo.double_mono"]);
        let found = json!({
            "severity": "error",
            "data": FOUND,
            "pos": { "line": rest.lines[0].1, "column": 0 },
        });
        let fake = Fake {
            answers: vec![
                (spec.search(&ids).lean_code, early),
                (
                    rest.lean_code,
                    LeanResult {
                        output: found.to_string(),
                        ..LeanResult::default()
                    },
                ),
            ],
            ..Fake::default()
        };
        let refuted: Vec<String> = search(&fake, &cache, &spec)
            .refuted
            .into_iter()
            .map(|refuted| refuted.id)
            .collect();
        assert_eq!(refuted, ids);
    }

    #[test]
    fn a_statement_that_lean_wraps_is_said_whole_and_an_old_answer_is_asked_again() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let spec = lean_spec(&dir);
        for id in &spec.properties {
            cache.save(&spec.search_key(id), &json!({ "answer": "Unrefuted" }));
        }
        let fake = answering(
            &spec,
            &[
                (
                    "Demo.double_odd",
                    "Failed to create an instance for `∀ (a : Nat),\n  a = b`.\nWhat to do:",
                ),
                ("Demo.double_mono", "Unable to find a counter-example"),
            ],
        );
        let found = search(&fake, &cache, &spec);
        assert_eq!(
            found.unsearched,
            [Unsearched {
                id: "Demo.double_odd".to_string(),
                why: NoAnswer::Error(
                    "Failed to create an instance for `∀ (a : Nat), a = b`.".to_string()
                ),
            }]
        );
    }

    #[test]
    fn a_search_lean_answered_is_not_run_again() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let spec = lean_spec(&dir);
        let fake = answering(
            &spec,
            &[
                ("Demo.double_odd", FOUND),
                ("Demo.double_mono", "Unable to find a counter-example"),
            ],
        );
        let sessions = Sessions::default();
        sessions
            .open_spec(&fake, &cache, spec.clone())
            .expect("the spec compares nothing");
        let search_file = spec
            .search(&["Demo.double_odd", "Demo.double_mono"])
            .lean_code;
        let again = sessions
            .open_spec(&fake, &cache, spec)
            .expect("the spec compares nothing");
        let searches = fake
            .seen
            .lock()
            .iter()
            .filter(|code| **code == search_file)
            .count();
        assert_eq!(searches, 1);
        assert_eq!(again.lock().expect("a fresh session").refuted.len(), 1);
    }

    #[test]
    fn a_lean_that_never_ran_refutes_nothing_and_is_asked_again() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = Fake::default();
        let sessions = Sessions::default();
        let spec = lean_spec(&dir);
        let ids: Vec<&str> = spec.properties.iter().map(String::as_str).collect();
        let search_file = spec.search(&ids).lean_code;
        let session = sessions
            .open_spec(&fake, &cache, lean_spec(&dir))
            .expect("the spec compares nothing");
        assert_eq!(session.lock().expect("a fresh session").refuted, []);
        sessions
            .open_spec(&fake, &cache, lean_spec(&dir))
            .expect("the spec compares nothing");
        let searches = fake
            .seen
            .lock()
            .iter()
            .filter(|code| **code == search_file)
            .count();
        assert_eq!(searches, 2);
    }
}

mod exploring {
    use std::fs;

    use serde_json::json;

    use super::*;

    const SPEC: &str = "namespace Bounded\n\ninductive Action where\n  | inc\n  | reset\n\nstructure State where\n  count : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨min (s.count + 1) 2⟩\n  | .reset => ⟨0⟩\n\ndef count_at_most_two : State → Prop := fun s => s.count ≤ 2\n\ndef count_below_two : State → Prop := fun s => s.count < 2\n\nend Bounded\n";

    fn lean_spec(dir: &TempDir) -> LeanSpec {
        written(dir, SPEC)
    }

    fn written(dir: &TempDir, text: &str) -> LeanSpec {
        let path = dir.path().join("Bounded.lean");
        fs::write(&path, text).expect("the spec is written");
        LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads")
    }

    fn told(fake: &Fake) -> Vec<(String, Duration)> {
        fake.told.lock().clone()
    }

    #[test]
    fn a_native_walk_stops_at_two_million_states_after_two_minutes() {
        let dir = TempDir::new().expect("a temporary directory");
        let fake = compiled("", 1);
        Sessions::default()
            .open_spec(&fake, &cache(&dir), lean_spec(&dir))
            .expect("the spec compares nothing");
        assert_eq!(
            told(&fake),
            [("2000000".to_string(), Duration::from_mins(2))]
        );
    }

    #[test]
    fn a_spec_that_raises_its_states_gets_a_longer_native_walk() {
        let dir = TempDir::new().expect("a temporary directory");
        let text = SPEC.replace(
            "end Bounded",
            "def states : Nat := 5_000_000\n\nend Bounded",
        );
        let fake = compiled("", 1);
        Sessions::default()
            .open_spec(&fake, &cache(&dir), written(&dir, &text))
            .expect("the spec compares nothing");
        assert_eq!(
            told(&fake),
            [("5000000".to_string(), Duration::from_mins(5))]
        );
    }

    #[test]
    fn a_spec_that_lowers_its_states_keeps_two_minutes() {
        let dir = TempDir::new().expect("a temporary directory");
        let text = SPEC.replace("end Bounded", "def states : Nat := 1000\n\nend Bounded");
        let fake = compiled("", 1);
        Sessions::default()
            .open_spec(&fake, &cache(&dir), written(&dir, &text))
            .expect("the spec compares nothing");
        assert_eq!(told(&fake), [("1000".to_string(), Duration::from_mins(2))]);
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

    fn explorations(fake: &Fake) -> usize {
        fake.seen
            .lock()
            .iter()
            .filter(|code| code.contains("FormalBounded.explore"))
            .count()
    }

    #[test]
    fn an_invariant_that_held_to_the_depth_is_a_bound_and_is_not_explored_again() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = printing(&[
            "formal-bounded Bounded.count_at_most_two.always bounded 10 3\n",
            "formal-bounded Bounded.count_below_two.always falsified [Bounded.Action.inc, Bounded.Action.inc]\n",
        ]);
        let sessions = Sessions::default();
        let session = sessions
            .open_spec(&fake, &cache, lean_spec(&dir))
            .expect("the spec compares nothing");
        let bounded = session.lock().expect("a fresh session").bounded.clone();
        assert_eq!(bounded.len(), 1);
        assert_eq!(
            (bounded[0].id.as_str(), bounded[0].depth, bounded[0].states),
            ("Bounded.count_at_most_two.always", 10, 3)
        );
        sessions
            .open_spec(&fake, &cache, lean_spec(&dir))
            .expect("the spec compares nothing");
        assert_eq!(explorations(&fake), 1);
    }

    fn compiled(stdout: &str, code: i32) -> Fake {
        Fake {
            computed: Some(Captured {
                code: Some(code),
                stdout: stdout.to_string(),
                stderr: String::new(),
                timed_out: false,
            }),
            ..printing(&[])
        }
    }

    fn programs(fake: &Fake) -> usize {
        fake.programs.lock().len()
    }

    #[test]
    fn an_invariant_the_walk_held_is_not_called_vacuous_by_the_search() {
        let dir = TempDir::new().expect("a temporary directory");
        let spec = lean_spec(&dir);
        let ids: Vec<&str> = spec.properties.iter().map(String::as_str).collect();
        let line = spec
            .search(&ids)
            .lines
            .into_iter()
            .find(|(id, _)| id == "Bounded.count_at_most_two.always")
            .map(|(_, line)| line)
            .expect("the invariant is searched");
        let gave_up = json!({
            "severity": "warning",
            "data": "Gave up after failing to generate values that fulfill the preconditions 100 times.",
            "pos": { "line": line, "column": 0 },
        });
        let fake = Fake {
            result: Some(LeanResult {
                success: true,
                output: gave_up.to_string(),
                errors: Vec::new(),
                ..LeanResult::default()
            }),
            ..compiled(
                "formal-bounded Bounded.count_at_most_two.always bounded 10 3\u{1e}",
                0,
            )
        };
        let session = Sessions::default()
            .open_spec(&fake, &cache(&dir), spec)
            .expect("the spec compares nothing");
        let session = session.lock().expect("a fresh session");
        assert_eq!(session.bounded.len(), 1);
        assert_eq!(session.vacuous, Vec::<String>::new());
    }

    #[test]
    fn a_native_walk_answers_and_the_interpreter_never_runs() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = compiled(
            "formal-bounded Bounded.count_at_most_two.always bounded 10 3\u{1e}formal-bounded Bounded.count_below_two.always falsified [Bounded.Action.inc,\n Bounded.Action.inc]\u{1e}formal-bounded Bounded.step idle 10 3\u{1e}",
            0,
        );
        let sessions = Sessions::default();
        let session = sessions
            .open_spec(&fake, &cache, lean_spec(&dir))
            .expect("the spec compares nothing");
        {
            let session = session.lock().expect("a fresh session");
            assert_eq!(session.bounded.len(), 1);
            let [refutation] = session.refuted.as_slice() else {
                panic!("one refutation, got {:?}", session.refuted);
            };
            assert_eq!(
                refutation.counterexample,
                ["actions := [Bounded.Action.inc,\n Bounded.Action.inc]"]
            );
        }
        sessions
            .open_spec(&fake, &cache, lean_spec(&dir))
            .expect("the spec compares nothing");
        assert_eq!((programs(&fake), explorations(&fake)), (1, 0));
    }

    #[test]
    fn a_program_that_fails_leaves_the_walk_to_the_interpreter() {
        let dir = TempDir::new().expect("a temporary directory");
        let fake = Fake {
            computed: compiled("", 1).computed,
            ..printing(&["formal-bounded Bounded.count_at_most_two.always bounded 10 3\n"])
        };
        let session = Sessions::default()
            .open_spec(&fake, &cache(&dir), lean_spec(&dir))
            .expect("the spec compares nothing");
        assert_eq!(session.lock().expect("a fresh session").bounded.len(), 1);
        assert_eq!((programs(&fake), explorations(&fake)), (1, 1));
    }

    #[test]
    fn a_native_walk_that_timed_out_leaves_what_it_did_not_finish_to_the_interpreter() {
        let dir = TempDir::new().expect("a temporary directory");
        let mut fake = printing(&[
            "formal-bounded Bounded.count_below_two.always falsified [Bounded.Action.inc, Bounded.Action.inc]\n",
        ]);
        fake.computed = Some(Captured {
            code: None,
            stdout: "formal-bounded Bounded.count_at_most_two.always bounded 10 3\u{1e}formal-bounded Bounded.count_below_two.always falsified [Bounded.Action.inc".to_string(),
            stderr: String::new(),
            timed_out: true,
        });
        let session = Sessions::default()
            .open_spec(&fake, &cache(&dir), lean_spec(&dir))
            .expect("the spec compares nothing");
        let session = session.lock().expect("a fresh session");
        assert_eq!(session.bounded.len(), 1);
        let [refutation] = session.refuted.as_slice() else {
            panic!("one refutation, got {:?}", session.refuted);
        };
        assert_eq!(
            refutation.counterexample,
            ["actions := [Bounded.Action.inc, Bounded.Action.inc]"]
        );
        assert_eq!((programs(&fake), explorations(&fake)), (1, 1));
    }

    fn said(session: &Session, id: &str) -> Vec<String> {
        session
            .stopped
            .iter()
            .filter(|stopped| stopped.id == id)
            .map(|stopped| stopped.stop.to_string())
            .collect()
    }

    #[test]
    fn a_native_walk_out_of_time_keeps_the_last_depth_it_finished_and_says_why() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let mut fake = printing(&[]);
        fake.computed = Some(Captured {
            code: None,
            stdout: String::new(),
            stderr: "formal-bounded Bounded.count_at_most_two.always bounded 1 2\nformal-bounded Bounded.count_at_most_two.always bounded 2 3\n".to_string(),
            timed_out: true,
        });
        let sessions = Sessions::default();
        let session = sessions
            .open_spec(&fake, &cache, lean_spec(&dir))
            .expect("the spec compares nothing");
        {
            let session = session.lock().expect("a fresh session");
            let bounded: Vec<(&str, u32, u32)> = session
                .bounded
                .iter()
                .map(|bound| (bound.id.as_str(), bound.depth, bound.states))
                .collect();
            assert_eq!(bounded, [("Bounded.count_at_most_two.always", 2, 3)]);
            assert_eq!(
                said(&session, "Bounded.count_at_most_two.always"),
                ["stopped: the native walk ran out of its 2 minutes"]
            );
        }
        sessions
            .open_spec(&fake, &cache, lean_spec(&dir))
            .expect("the spec compares nothing");
        assert_eq!(programs(&fake), 2);
    }

    #[test]
    fn an_interpreter_that_walks_deeper_than_a_cut_native_walk_gives_the_answer() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let mut fake = printing(&[
            "formal-bounded Bounded.count_at_most_two.always bounded 10 3\n",
            "formal-bounded Bounded.count_below_two.always falsified [Bounded.Action.inc, Bounded.Action.inc]\n",
            "formal-bounded Bounded.step idle 10 3\n",
        ]);
        fake.computed = Some(Captured {
            code: None,
            stdout: String::new(),
            stderr: "formal-bounded Bounded.count_at_most_two.always bounded 1 2\n".to_string(),
            timed_out: true,
        });
        let sessions = Sessions::default();
        let session = sessions
            .open_spec(&fake, &cache, lean_spec(&dir))
            .expect("the spec compares nothing");
        {
            let session = session.lock().expect("a fresh session");
            let depths: Vec<u32> = session.bounded.iter().map(|bound| bound.depth).collect();
            assert_eq!(depths, [10]);
            assert_eq!(
                said(&session, "Bounded.count_at_most_two.always"),
                Vec::<String>::new()
            );
        }
        sessions
            .open_spec(&fake, &cache, lean_spec(&dir))
            .expect("the spec compares nothing");
        assert_eq!(explorations(&fake), 1);
    }

    #[test]
    fn a_walk_cut_at_its_state_limit_says_so() {
        let dir = TempDir::new().expect("a temporary directory");
        let fake =
            printing(&["formal-bounded Bounded.count_at_most_two.always bounded 3 100001\n"]);
        let session = Sessions::default()
            .open_spec(&fake, &cache(&dir), lean_spec(&dir))
            .expect("the spec compares nothing");
        let session = session.lock().expect("a fresh session");
        assert_eq!(
            said(&session, "Bounded.count_at_most_two.always"),
            ["stopped: the walk reached its limit of 100000 states"]
        );
    }

    #[test]
    fn a_walk_that_gives_no_answer_says_why() {
        let dir = TempDir::new().expect("a temporary directory");
        let mut fake = Fake {
            result: Some(LeanResult {
                success: false,
                output: "Lean verification timed out after 120s".to_string(),
                errors: vec![LeanError {
                    severity: "error".to_string(),
                    data: "timeout".to_string(),
                    ..LeanError::default()
                }],
                ..LeanResult::default()
            }),
            ..Fake::default()
        };
        fake.computed = Some(Captured {
            code: None,
            stdout: String::new(),
            stderr: String::new(),
            timed_out: true,
        });
        let session = Sessions::default()
            .open_spec(&fake, &cache(&dir), lean_spec(&dir))
            .expect("the spec compares nothing");
        let session = session.lock().expect("a fresh session");
        assert_eq!(session.bounded, []);
        assert_eq!(
            said(&session, "Bounded.count_below_two.always"),
            [
                "not walked: the native walk ran out of its 2 minutes, and the interpreter ran out of time"
            ]
        );
    }

    #[test]
    fn a_walk_without_a_program_names_the_interpreter_error() {
        let dir = TempDir::new().expect("a temporary directory");
        let spec = lean_spec(&dir);
        let mut ids = spec.explorable();
        ids.extend(spec.stepped());
        let ids: Vec<&str> = ids.iter().map(String::as_str).collect();
        let fake = Fake {
            answers: vec![(
                spec.exploration(&ids).lean_code,
                LeanResult {
                    success: false,
                    output: String::new(),
                    errors: vec![LeanError {
                        severity: "error".to_string(),
                        data: "maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>`".to_string(),
                        ..LeanError::default()
                    }],
                    ..LeanResult::default()
                },
            )],
            ..printing(&[])
        };
        let session = Sessions::default()
            .open_spec(&fake, &cache(&dir), lean_spec(&dir))
            .expect("the spec compares nothing");
        let session = session.lock().expect("a fresh session");
        assert_eq!(
            said(&session, "Bounded.count_at_most_two.always"),
            [
                "not walked: the native program did not build, and the interpreter stopped on an error: maximum recursion depth has been reached"
            ]
        );
    }

    #[test]
    fn a_walk_error_keeps_the_lines_lean_indents_under_it() {
        let dir = TempDir::new().expect("a temporary directory");
        let spec = lean_spec(&dir);
        let mut ids = spec.explorable();
        ids.extend(spec.stepped());
        let ids: Vec<&str> = ids.iter().map(String::as_str).collect();
        let fake = Fake {
            answers: vec![(
                spec.exploration(&ids).lean_code,
                LeanResult {
                    success: false,
                    output: String::new(),
                    errors: vec![LeanError {
                        severity: "error".to_string(),
                        data: "failed to synthesize instance of type class\n  Decidable\n    (match s.count with\n    | 0 => True\n    | n => n < 2)\n\nHint: Type class instance resolution failures can be inspected".to_string(),
                        ..LeanError::default()
                    }],
                    ..LeanResult::default()
                },
            )],
            ..printing(&[])
        };
        let session = Sessions::default()
            .open_spec(&fake, &cache(&dir), lean_spec(&dir))
            .expect("the spec compares nothing");
        let session = session.lock().expect("a fresh session");
        assert_eq!(
            said(&session, "Bounded.count_at_most_two.always"),
            [
                "not walked: the native program did not build, and the interpreter stopped on an error: failed to synthesize instance of type class Decidable (match s.count with | 0 => True | n => n < 2)"
            ]
        );
    }

    #[test]
    fn an_answer_the_interpreter_budget_cut_gives_way_to_a_native_walk() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let interpreted =
            printing(&["formal-bounded Bounded.count_at_most_two.always bounded 3 100001\n"]);
        let sessions = Sessions::default();
        sessions
            .open_spec(&interpreted, &cache, lean_spec(&dir))
            .expect("the spec compares nothing");
        let native = compiled(
            "formal-bounded Bounded.count_at_most_two.always bounded 10 3\u{1e}",
            0,
        );
        let session = sessions
            .open_spec(&native, &cache, lean_spec(&dir))
            .expect("the spec compares nothing");
        let bounded = session.lock().expect("a fresh session").bounded.clone();
        assert_eq!(
            (bounded[0].depth, bounded[0].states, programs(&native)),
            (10, 3, 1)
        );
    }

    #[test]
    fn a_violation_the_exploration_found_is_a_refutation_with_its_trace() {
        let dir = TempDir::new().expect("a temporary directory");
        let fake = printing(&[
            "formal-bounded Bounded.count_below_two.always falsified [Bounded.Action.inc, Bounded.Action.inc]\n",
        ]);
        let session = Sessions::default()
            .open_spec(&fake, &cache(&dir), lean_spec(&dir))
            .expect("the spec compares nothing");
        let session = session.lock().expect("a fresh session");
        let [refutation] = session.refuted.as_slice() else {
            panic!("one refutation, got {:?}", session.refuted);
        };
        assert_eq!(refutation.id, "Bounded.count_below_two.always");
        assert_eq!(
            refutation.counterexample,
            ["actions := [Bounded.Action.inc, Bounded.Action.inc]"]
        );
        assert_eq!(session.bounded, []);
        assert_eq!(
            session.work_ids(),
            [
                "Bounded.count_at_most_two.always",
                "Bounded.count_below_two.always"
            ]
        );
    }

    #[test]
    fn a_lean_that_printed_nothing_bounds_nothing_and_is_asked_again() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = Fake::default();
        let sessions = Sessions::default();
        for _ in 0..2 {
            let session = sessions
                .open_spec(&fake, &cache, lean_spec(&dir))
                .expect("the spec compares nothing");
            assert_eq!(session.lock().expect("a fresh session").bounded, []);
        }
        assert_eq!(explorations(&fake), 2);
    }
}

mod inducting {
    use std::fs;

    use serde_json::json;

    use super::*;

    const SPEC: &str = "namespace Cycle\n\ninductive Action where\n  | inc\n  | reset\n\nstructure State where\n  count : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨if s.count = 2 then 0 else s.count + 1⟩\n  | .reset => ⟨0⟩\n\ndef count_at_most_two : State → Prop := fun s => s.count ≤ 2\n\ndef count_is_not_five : State → Prop := fun s => s.count ≠ 5\n\nend Cycle\n";

    const BOTH_BOUNDED: [&str; 2] = [
        "formal-bounded Cycle.count_at_most_two.always bounded 10 3\n",
        "formal-bounded Cycle.count_is_not_five.always bounded 10 3\n",
    ];

    const INDUCTION: [&str; 3] = [
        "formal-inductive Cycle.count_at_most_two.always kept 120\n",
        "formal-inductive Cycle.count_is_not_five.always broken\u{1f}{ count := 4 }\u{1f}Cycle.Action.inc\u{1f}{ count := 5 }\n",
        "formal-inductive Cycle.count_at_most_two.always,Cycle.count_is_not_five.always kept 129\n",
    ];

    fn lean_spec(dir: &TempDir) -> LeanSpec {
        let path = dir.path().join("Cycle.lean");
        fs::write(&path, SPEC).expect("the spec is written");
        LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads")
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

    fn inductions(fake: &Fake) -> usize {
        fake.seen
            .lock()
            .iter()
            .filter(|code| code.contains("FormalInductive.search"))
            .count()
    }

    #[test]
    fn a_broken_step_is_not_inductive_and_a_kept_conjunction_is_inductive_together() {
        let dir = TempDir::new().expect("a temporary directory");
        let lines: Vec<&str> = BOTH_BOUNDED.iter().chain(&INDUCTION).copied().collect();
        let session = Sessions::default()
            .open_spec(&printing(&lines), &cache(&dir), lean_spec(&dir))
            .expect("the spec compares nothing");
        let session = session.lock().expect("a fresh session");
        let found: Vec<(&str, &str, &str, &str)> = session
            .not_inductive
            .iter()
            .map(|found| {
                (
                    found.id.as_str(),
                    found.state.as_str(),
                    found.action.as_str(),
                    found.next.as_str(),
                )
            })
            .collect();
        assert_eq!(
            found,
            [(
                "Cycle.count_is_not_five.always",
                "{ count := 4 }",
                "Cycle.Action.inc",
                "{ count := 5 }"
            )]
        );
        assert_eq!(
            session.inductive_together,
            [
                "Cycle.count_at_most_two.always",
                "Cycle.count_is_not_five.always"
            ]
        );
    }

    #[test]
    fn a_refuted_invariant_is_not_tested_and_an_answer_is_not_asked_twice() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = printing(&[
            "formal-bounded Cycle.count_at_most_two.always bounded 10 3\n",
            "formal-bounded Cycle.count_is_not_five.always falsified [Cycle.Action.inc]\n",
            "formal-inductive Cycle.count_at_most_two.always kept 120\n",
        ]);
        let sessions = Sessions::default();
        for _ in 0..2 {
            let session = sessions
                .open_spec(&fake, &cache, lean_spec(&dir))
                .expect("the spec compares nothing");
            let session = session.lock().expect("a fresh session");
            assert_eq!(session.not_inductive, []);
            assert_eq!(session.inductive_together, Vec::<String>::new());
        }
        assert_eq!(inductions(&fake), 1);
        let seen = fake.seen.lock();
        let induction = seen
            .iter()
            .find(|code| code.contains("FormalInductive.search"))
            .expect("the induction ran");
        assert!(
            !induction.contains("\"Cycle.count_is_not_five.always\""),
            "{induction}"
        );
        assert!(
            induction.contains("\"Cycle.count_at_most_two.always\""),
            "{induction}"
        );
    }

    #[test]
    fn a_test_no_drawn_state_reached_gives_no_answer_and_runs_again() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let lines: Vec<&str> = BOTH_BOUNDED
            .iter()
            .copied()
            .chain([
                "formal-inductive Cycle.count_at_most_two.always kept 120\n",
                "formal-inductive Cycle.count_is_not_five.always broken\u{1f}{ count := 4 }\u{1f}Cycle.Action.inc\u{1f}{ count := 5 }\n",
                "formal-inductive Cycle.count_at_most_two.always,Cycle.count_is_not_five.always kept 0\n",
            ])
            .collect();
        let fake = printing(&lines);
        let sessions = Sessions::default();
        for _ in 0..2 {
            let session = sessions
                .open_spec(&fake, &cache, lean_spec(&dir))
                .expect("the spec compares nothing");
            assert_eq!(
                session.lock().expect("a fresh session").inductive_together,
                Vec::<String>::new()
            );
        }
        assert_eq!(inductions(&fake), 2);
    }
}

mod lasso {
    use std::fs;

    use serde_json::json;

    use super::*;

    const SPEC: &str = include_str!("../../../tests/fixtures/lean_spec/Live.lean");

    fn lean_spec(dir: &TempDir) -> LeanSpec {
        let path = dir.path().join("Live.lean");
        fs::write(&path, SPEC).expect("the spec is written");
        LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads")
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

    #[test]
    fn a_lasso_is_refuted_a_complete_walk_is_a_bound_and_nothing_runs_twice() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = printing(&[
            "formal-bounded Live.positive.always falsified []\n",
            "formal-bounded Live.a_fair_reset_empties_it bounded 10 3\n",
            "formal-bounded Live.two_comes lasso\u{1f}[]\u{1f}[Live.Action.inc, Live.Action.reset]\n",
            "formal-bounded Live.unfair lasso\u{1f}[Live.Action.inc, Live.Action.inc]\u{1f}[Live.Action.inc]\n",
        ]);
        let sessions = Sessions::default();
        for _ in 0..2 {
            let session = sessions
                .open_spec(&fake, &cache, lean_spec(&dir))
                .expect("the spec compares nothing");
            let session = session.lock().expect("a fresh session");
            let refuted: Vec<(&str, Vec<&str>)> = session
                .refuted
                .iter()
                .map(|refutation| {
                    (
                        refutation.id.as_str(),
                        refutation
                            .counterexample
                            .iter()
                            .map(String::as_str)
                            .collect(),
                    )
                })
                .collect();
            assert_eq!(
                refuted,
                [
                    ("Live.positive.always", vec!["actions := []"]),
                    (
                        "Live.two_comes",
                        vec![
                            "actions := []",
                            "then forever := [Live.Action.inc, Live.Action.reset]"
                        ]
                    ),
                    (
                        "Live.unfair",
                        vec![
                            "actions := [Live.Action.inc, Live.Action.inc]",
                            "then forever := [Live.Action.inc]"
                        ]
                    ),
                ]
            );
            let bounded: Vec<(&str, u32, u32)> = session
                .bounded
                .iter()
                .map(|bound| (bound.id.as_str(), bound.depth, bound.states))
                .collect();
            assert_eq!(bounded, [("Live.a_fair_reset_empties_it", 10, 3)]);
        }
        let explorations = fake
            .seen
            .lock()
            .iter()
            .filter(|code| code.contains("FormalLasso.search Live"))
            .count();
        assert_eq!(explorations, 1);
    }

    #[test]
    fn a_walk_that_missed_part_of_the_machine_says_so_under_the_property() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        let fake = printing(&["formal-bounded Live.a_fair_reset_empties_it unsettled\n"]);
        let sessions = Sessions::default();
        for _ in 0..2 {
            let session = sessions
                .open_spec(&fake, &cache, lean_spec(&dir))
                .expect("the spec compares nothing");
            let session = session.lock().expect("a fresh session");
            let said: Vec<String> = session
                .stopped
                .iter()
                .filter(|stopped| stopped.id == "Live.a_fair_reset_empties_it")
                .map(|stopped| stopped.stop.to_string())
                .collect();
            assert_eq!(
                said,
                ["not settled: the walk missed part of the machine, so it gives no answer"]
            );
        }
    }
}

mod the_spec_alone {
    use std::path::Path;

    use formal_lean::{
        audit::UNAUDITED,
        verifier::{
            LeanError,
            LeanResult,
        },
    };
    use formal_service::session::refusal;

    fn said(data: &str, line: u32, output: &str) -> LeanResult {
        LeanResult {
            success: false,
            output: output.to_string(),
            errors: vec![LeanError {
                severity: "error".to_string(),
                data: data.to_string(),
                line: Some(line),
                col: Some(4),
                pos: None,
            }],
            ..LeanResult::default()
        }
    }

    fn told(alone: &LeanResult, source: &str, text: &str) -> Option<String> {
        refusal(alone, source, text, Path::new("S.lean"))
    }

    #[test]
    fn a_spec_lean_accepts_is_usable() {
        let alone = LeanResult {
            success: true,
            ..LeanResult::default()
        };
        assert_eq!(told(&alone, "a\n", "a\n"), None);
    }

    #[test]
    fn an_error_is_placed_in_the_file_that_holds_it() {
        let alone = said("boom\n\nnote", 2, "");
        assert_eq!(
            told(&alone, "a\nb\n", "a\nb\n").as_deref(),
            Some("Lean rejected the spec: S.lean:2:4\nboom")
        );
    }

    #[test]
    fn an_error_in_what_formal_adds_to_a_machine_has_no_line() {
        let refusal = told(&said("boom", 9, ""), "a\nb\nrun", "a\nb\n");
        assert_eq!(
            refusal.as_deref(),
            Some("Lean rejected the spec: S.lean\nboom")
        );
    }

    #[test]
    fn an_error_in_a_spec_with_imports_is_not_blamed_on_one_file() {
        let refusal = told(&said("boom", 1, ""), "other\na\n", "import Spec.X\na\n");
        assert_eq!(
            refusal.as_deref(),
            Some("Lean rejected the spec: S.lean or a spec it imports\nboom")
        );
    }

    #[test]
    fn a_keyword_used_as_a_name_comes_with_its_hint() {
        let error = "unexpected token 'at'; expected command";
        let refusal = told(&said(error, 2, ""), "a\nb\n", "a\nb\n");
        assert_eq!(
            refusal.as_deref(),
            Some(
                "Lean rejected the spec: S.lean:2:4\nunexpected token 'at'; expected command\n\
                 hint: The token in the error is a Lean keyword. A keyword such as `at`, `from`, \
                 `have`, `show`, `by`, `fun`, `end`, `in`, `do`, `with` or `where` cannot name a \
                 field, a parameter or a constructor argument. When you chose it as a name, rename it."
            )
        );
    }

    #[test]
    fn a_crash_is_not_a_rejection() {
        for alone in [
            said(UNAUDITED, 1, "bwrap: no permission"),
            said("timeout", 0, "Lean verification timed out after 40s"),
            LeanResult {
                output: "Could not run Lean".to_string(),
                ..LeanResult::default()
            },
        ] {
            let refusal = told(&alone, "a\n", "a\n").expect("it is refused");
            assert_eq!(
                refusal,
                format!("could not run Lean on the spec: {}", alone.output)
            );
        }
    }
}

mod tracing {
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
        let fake =
            printing(&["formal-trace {\"states\":[{\"count\":100000000000000000000001}]}\n"]);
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
            let printed = format!(
                r#"{{"states":[{{"formal-structure":{{{fields}}},"optional":["leader"]}}]}}"#
            );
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
        let trace =
            |last: u32| json!([{ "action": "inc", "state": { "term": [[0, 4], [2, last]] } }]);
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
}
