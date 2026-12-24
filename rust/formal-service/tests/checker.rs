//! Tests for the checker — the core an agent drives directly.
//!
//! Two invariants matter here beyond correctness: a malformed proof must never
//! cost a Mathlib import, and an outcome must never carry the full Lean output.
//! Both exist to keep the caller's token bill down, and neither is visible from
//! the return value — so both are asserted on what the verifier was asked, not on
//! what came back.

mod support;

use std::time::{
    Duration,
    Instant,
};

use formal_core::{
    hints::Table,
    lean_spec::{
        Clauses,
        LeanSpec,
    },
};
use formal_lean::{
    run::{
        Captured,
        RECHECK_FAILED,
    },
    verifier::{
        BatchEntry,
        LeanError,
        LeanResult,
        Pos,
    },
};
use formal_service::checker::{
    Checker,
    Outcome,
    Status,
    Submission,
    Verifier,
    can_cache,
    fmt_elapsed,
};
use support::Shared;

const PROOF: &str = "import Mathlib\ntheorem t : True := by trivial";

fn table() -> &'static Table {
    Table::shipped().expect("the shipped table is valid")
}

fn ok() -> LeanResult {
    LeanResult {
        success: true,
        output: "ok".to_string(),
        errors: Vec::new(),
        ..LeanResult::default()
    }
}

fn fail(data: &str, line: u32, col: u32, output: &str) -> LeanResult {
    LeanResult {
        success: false,
        output: output.to_string(),
        errors: vec![LeanError {
            severity: "error".to_string(),
            data: data.to_string(),
            pos: Some(Pos {
                line: Some(line),
                column: Some(col),
            }),
            ..LeanError::default()
        }],
        ..LeanResult::default()
    }
}

fn rejected() -> LeanResult {
    fail(
        "unknown identifier 'foo'",
        3,
        7,
        "…thousands of tokens of Mathlib noise…",
    )
}

fn subs(ids: &[&str]) -> Vec<Submission> {
    ids.iter()
        .map(|id| Submission::new(*id, format!("theorem {id} : True := by trivial")))
        .collect()
}

/// A verifier that answers as told and remembers what it was asked.
#[derive(Default)]
struct Fake {
    single: Option<LeanResult>,
    batch: Option<Vec<(String, LeanResult)>>,
    /// Every proof handed to `verify`, in order.
    verified: Shared<Vec<String>>,
    /// Every set of keys handed to `verify_batch`, in order.
    batched: Shared<Vec<Vec<String>>>,
}

impl Fake {
    fn answering(result: LeanResult) -> Self {
        Self {
            single: Some(result),
            ..Self::default()
        }
    }

    fn batching(pairs: &[(&str, LeanResult)]) -> Self {
        Self {
            batch: Some(
                pairs
                    .iter()
                    .map(|(key, r)| ((*key).to_string(), r.clone()))
                    .collect(),
            ),
            ..Self::default()
        }
    }

    fn verify_calls(&self) -> usize {
        self.verified.lock().len()
    }

    fn batch_calls(&self) -> usize {
        self.batched.lock().len()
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

    fn verify(&self, lean_code: &str, _timeout: Option<Duration>) -> LeanResult {
        self.verified.lock().push(lean_code.to_string());
        self.single.clone().unwrap_or_else(ok)
    }

    fn verify_batch(
        &self,
        entries: &mut [BatchEntry],
        _timeout: Option<Duration>,
    ) -> Option<Vec<(String, LeanResult)>> {
        self.batched
            .lock()
            .push(entries.iter().map(|entry| entry.key.clone()).collect());
        self.batch.clone()
    }
}

fn check(fake: &Fake, submissions: &[Submission]) -> Vec<Outcome> {
    Checker::new(fake, table()).check_batch(submissions, None)
}

mod syntax_screening {
    use super::*;

    #[test]
    fn a_malformed_proof_never_reaches_lean() {
        let fake = Fake::default();
        let outcomes = check(&fake, &[Submission::new("p1", "x + 1 = 2")]);
        assert_eq!(fake.verify_calls(), 0);
        assert_eq!(fake.batch_calls(), 0);
        assert_eq!(outcomes[0].status, Status::Failed);
        assert!(
            outcomes[0].error.contains("must contain at least one of"),
            "{:?}",
            outcomes[0]
        );
    }

    #[test]
    fn only_the_malformed_one_is_screened_out() {
        let fake = Fake::default();
        let submissions = vec![
            Submission::new("p1", "theorem p1 : True := by trivial"),
            Submission::new("p2", "not a proof at all"),
            Submission::new("p3", "theorem p3 : True := by trivial"),
        ];
        let outcomes = check(&fake, &submissions);
        let statuses: Vec<Status> = outcomes.iter().map(|outcome| outcome.status).collect();
        assert_eq!(
            statuses,
            [Status::Verified, Status::Failed, Status::Verified]
        );
    }

    #[test]
    fn a_screened_proof_is_not_marked_as_checked() {
        let outcomes = check(&Fake::default(), &[Submission::new("p1", "x + 1 = 2")]);
        assert!(
            !outcomes[0].checked,
            "nothing checked it, so it cannot be cached"
        );
    }
}

mod batching {
    use super::*;

    #[test]
    fn many_proofs_share_one_lean_run() {
        let fake = Fake::batching(&[("p1", ok()), ("p2", ok())]);
        let outcomes = check(&fake, &subs(&["p1", "p2"]));
        assert_eq!(fake.batch_calls(), 1);
        assert_eq!(fake.verify_calls(), 0);
        assert!(outcomes.iter().all(Outcome::verified));
    }

    #[test]
    fn a_single_proof_skips_the_batch() {
        let fake = Fake::answering(ok());
        check(&fake, &subs(&["p1"]));
        assert_eq!(fake.batch_calls(), 0);
        assert_eq!(fake.verify_calls(), 1);
    }

    #[test]
    fn an_unattributable_batch_falls_back_to_one_run_each() {
        let fake = Fake::answering(ok());
        let outcomes = check(&fake, &subs(&["p1", "p2"]));
        assert_eq!(fake.batch_calls(), 1);
        assert_eq!(fake.verify_calls(), 2);
        assert!(outcomes.iter().all(Outcome::verified));
    }
}

mod outcomes {
    use super::*;

    #[test]
    fn a_failure_carries_the_first_error_and_its_hint() {
        let fake = Fake::answering(fail("no goals", 4, 2, "noise"));
        let outcome = check(&fake, &subs(&["p1"])).remove(0);
        assert_eq!(outcome.status, Status::Failed);
        assert_eq!(outcome.error, "no goals");
        assert_eq!((outcome.line, outcome.col), (Some(4), Some(2)));
        assert_ne!(outcome.hint, "");
    }

    #[test]
    fn a_failure_omits_the_full_lean_output() {
        let noise = "x".repeat(5000);
        let fake = Fake::answering(fail("no goals", 1, 1, &noise));
        let outcome = check(&fake, &subs(&["p1"])).remove(0);
        assert!(!format!("{outcome:?}").contains(&noise));
    }

    #[test]
    fn a_failure_with_no_diagnostic_hands_over_what_lean_did_say() {
        let output = (1..=20)
            .map(|n| format!("line {n}"))
            .collect::<Vec<_>>()
            .join("\n");
        let fake = Fake::answering(LeanResult {
            success: false,
            output,
            errors: Vec::new(),
            ..LeanResult::default()
        });
        let outcome = check(&fake, &subs(&["p1"])).remove(0);
        assert_eq!(outcome.error.lines().count(), 12, "{}", outcome.error);
        assert!(outcome.error.starts_with("line 9"), "{}", outcome.error);
        assert!(outcome.hint.contains("maxRecDepth"), "{}", outcome.hint);
        assert_eq!((outcome.line, outcome.col), (None, None));
    }

    #[test]
    fn a_failure_with_neither_diagnostic_nor_output_still_says_something() {
        let fake = Fake::answering(LeanResult::default());
        let outcome = check(&fake, &subs(&["p1"])).remove(0);
        assert_eq!(outcome.error, "Lean produced no output and no diagnostics");
    }

    #[test]
    fn the_order_matches_the_submissions() {
        let fake = Fake::answering(ok());
        let submissions = vec![
            Submission::new("p1", "theorem p1 : True := by trivial"),
            Submission::new("p2", "not a proof at all"),
            Submission::new("p3", "theorem p3 : True := by trivial"),
        ];
        let ids: Vec<String> = check(&fake, &submissions)
            .into_iter()
            .map(|o| o.id)
            .collect();
        assert_eq!(ids, ["p1", "p2", "p3"]);
    }

    #[test]
    fn a_verified_proof_reports_no_error() {
        let fake = Fake::answering(ok());
        let outcome = check(&fake, &subs(&["p1"])).remove(0);
        assert!(outcome.verified());
        assert_eq!(outcome.error, "");
        assert_eq!(outcome.hint, "");
    }
}

mod recovery {
    use super::*;

    /// A verifier that rejects the submission and accepts the tactic chain.
    #[derive(Default)]
    struct Recovering {
        seen: Shared<Vec<String>>,
        refuses_again: bool,
    }

    impl Verifier for Recovering {
        fn recheck(
            &self,
            result: LeanResult,
            lean_code: &str,
            _spec: Option<(&str, &[&str])>,
            _timeout: Option<Duration>,
        ) -> LeanResult {
            if self.refuses_again && lean_code.contains("first |") {
                return fail(RECHECK_FAILED, 1, 0, "");
            }
            result
        }

        fn recheck_batch(
            &self,
            results: Vec<(String, LeanResult)>,
            _timeout: Option<Duration>,
        ) -> Vec<(String, LeanResult)> {
            results
        }

        fn verify(&self, lean_code: &str, _timeout: Option<Duration>) -> LeanResult {
            self.seen.lock().push(lean_code.to_string());
            if lean_code.contains("first |") {
                ok()
            } else {
                rejected()
            }
        }

        fn verify_batch(
            &self,
            _entries: &mut [BatchEntry],
            _timeout: Option<Duration>,
        ) -> Option<Vec<(String, LeanResult)>> {
            None
        }
    }

    #[test]
    fn a_recovery_the_second_check_refuses_leaves_the_error_of_the_proof() {
        let verifier = Recovering {
            refuses_again: true,
            ..Recovering::default()
        };
        let proof = Submission::new("p1", "theorem p1 : True := by\n  omega\n");
        let outcome = Checker::new(&verifier, table())
            .check_batch(&[proof], None)
            .remove(0);
        assert!(!outcome.verified() && !outcome.recovered);
        assert_eq!(outcome.error, "unknown identifier 'foo'");
        assert_eq!(outcome.line, Some(3));
    }

    #[derive(Default)]
    struct Suggesting {
        seen: Shared<Vec<String>>,
    }

    impl Verifier for Suggesting {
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

        fn verify(&self, lean_code: &str, _timeout: Option<Duration>) -> LeanResult {
            self.seen.lock().push(lean_code.to_string());
            LeanResult {
                output: "{\"severity\":\"information\",\"data\":\"Try this: run_tac f\"}".into(),
                ..rejected()
            }
        }

        fn verify_batch(
            &self,
            _entries: &mut [BatchEntry],
            _timeout: Option<Duration>,
        ) -> Option<Vec<(String, LeanResult)>> {
            None
        }
    }

    #[test]
    fn a_suggestion_that_runs_code_never_reaches_lean() {
        let fake = Suggesting::default();
        let proof = "import Mathlib\ntheorem t : 1 = 2 := by simp";
        let outcome = Checker::new(&fake, table())
            .check_batch(&[Submission::new("p1", proof)], None)
            .remove(0);
        assert!(!outcome.verified());
        let seen = fake.seen.lock();
        assert!(seen.iter().any(|code| code.contains("exact?")), "{seen:?}");
        assert!(
            !seen.iter().any(|code| code.contains("run_tac")),
            "{seen:?}"
        );
    }

    #[test]
    fn lean_reads_a_proof_without_its_comments() {
        let fake = Suggesting::default();
        let proof = "-- -/ #eval 41\ntheorem t : True := trivial /- b -/";
        let _ = Checker::new(&fake, table()).check_batch(&[Submission::new("p1", proof)], None);
        assert_eq!(
            fake.seen.lock()[0],
            format!(
                "{}\ntheorem t : True := trivial {}",
                " ".repeat(14),
                " ".repeat(7)
            )
        );
    }

    #[test]
    fn a_recovered_proof_replaces_the_submission() {
        let fake = Recovering::default();
        let outcome = Checker::new(&fake, table())
            .check_batch(&subs(&["p1"]), None)
            .remove(0);
        assert_eq!(outcome.status, Status::Verified);
        assert!(
            outcome.lean_code.contains("first |"),
            "{}",
            outcome.lean_code
        );
        assert!(outcome.recovered);
    }

    #[test]
    fn recovery_is_not_attempted_on_success() {
        let fake = Fake::answering(ok());
        let outcome = check(&fake, &subs(&["p1"])).remove(0);
        assert_eq!(fake.verify_calls(), 1, "{:?}", fake.verified.lock());
        assert!(!outcome.recovered);
    }

    #[test]
    fn a_failed_recovery_leaves_the_original_verdict() {
        let fake = Fake::answering(fail("still broken", 1, 1, "noise"));
        let outcome = check(&fake, &subs(&["p1"])).remove(0);
        assert_eq!(outcome.status, Status::Failed);
        assert_eq!(outcome.error, "still broken");
        assert!(!outcome.recovered);
    }
}

mod elapsed {
    use super::*;

    #[test]
    fn under_a_minute_is_tenths_of_a_second() {
        assert_eq!(fmt_elapsed(Duration::from_millis(3140)), "3.1s");
    }

    #[test]
    fn over_a_minute_is_minutes_and_seconds() {
        assert_eq!(fmt_elapsed(Duration::from_secs(125)), "2m 5s");
        assert_eq!(fmt_elapsed(Duration::from_mins(1)), "1m 0s");
    }
}

mod caching {
    use super::*;

    fn outcome() -> Outcome {
        Outcome {
            id: "p1".to_string(),
            status: Status::Verified,
            lean_code: PROOF.to_string(),
            error: String::new(),
            line: None,
            col: None,
            hint: String::new(),
            checked: true,
            recovered: false,
            proved: Vec::new(),
        }
    }

    #[test]
    fn an_evidenced_proof_can_be_cached() {
        assert!(can_cache(&outcome()));
    }

    #[test]
    fn a_failure_can_never_be_cached() {
        assert!(!can_cache(&Outcome {
            status: Status::Failed,
            ..outcome()
        }));
    }

    #[test]
    fn an_unchecked_verdict_can_never_be_cached() {
        assert!(!can_cache(&Outcome {
            checked: false,
            ..outcome()
        }));
    }

    #[test]
    fn a_name_that_holds_sorry_is_not_sorry() {
        assert!(can_cache(&Outcome {
            lean_code:
                "theorem t : True := by simp only [Run.a_sorry_warning, sorry_free]; trivial"
                    .to_string(),
            ..outcome()
        }));
    }

    #[test]
    fn a_proof_containing_sorry_can_never_be_cached() {
        assert!(!can_cache(&Outcome {
            lean_code: "theorem t : True := by sorry".to_string(),
            ..outcome()
        }));
    }

    #[test]
    fn a_proof_that_would_not_pass_screening_can_never_be_cached() {
        assert!(!can_cache(&Outcome {
            lean_code: "x + 1 = 2".to_string(),
            ..outcome()
        }));
    }

    #[test]
    fn the_status_is_written_as_the_api_says_it() {
        assert_eq!(
            serde_json::to_string(&Status::Verified).expect("it serialises"),
            "\"verified\""
        );
        assert_eq!(
            serde_json::to_string(&Status::Failed).expect("it serialises"),
            "\"failed\""
        );
    }
}

mod induction {
    use formal_service::checker::{
        MEMORY_GOALS,
        Settled,
        inductive_together,
        learned_together,
    };
    use tempfile::TempDir;

    use super::*;

    const MACHINE: &str = "namespace M\n\ninductive Action where\n  | up\n\nstructure State where\n  n : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .up => ⟨s.n + 1⟩\n\ndef a (s : State) : Prop := 0 ≤ s.n\n\ndef b (s : State) : Prop := s.n < 5\n\ndef c (s : State) : Prop := s.n < 6\n\nend M\n";

    struct Scripted<F: Fn(&str) -> LeanResult + Sync> {
        answer: F,
        asked: Shared<usize>,
        prepared: Shared<Vec<(String, bool)>>,
        computed: Shared<Vec<String>>,
    }

    impl<F: Fn(&str) -> LeanResult + Sync> Verifier for Scripted<F> {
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

        fn verify(&self, lean_code: &str, _timeout: Option<Duration>) -> LeanResult {
            *self.asked.lock() += 1;
            (self.answer)(lean_code)
        }

        fn verify_batch(
            &self,
            _entries: &mut [BatchEntry],
            _timeout: Option<Duration>,
        ) -> Option<Vec<(String, LeanResult)>> {
            None
        }

        fn prepare(&self, program: &str, _timeout: Duration, stop: &dyn Fn() -> bool) {
            let until = Instant::now() + Duration::from_secs(1);
            while !stop() && Instant::now() < until {
                std::thread::sleep(Duration::from_millis(1));
            }
            self.prepared.lock().push((program.to_string(), stop()));
        }

        fn compute(
            &self,
            program: &str,
            _input: &str,
            _timeout: Duration,
            _stop: &dyn Fn() -> bool,
        ) -> Option<Captured> {
            self.computed.lock().push(program.to_string());
            None
        }
    }

    fn scripted<F: Fn(&str) -> LeanResult + Sync>(answer: F) -> Scripted<F> {
        Scripted {
            answer,
            asked: Shared::from(0),
            prepared: Shared::from(Vec::new()),
            computed: Shared::from(Vec::new()),
        }
    }

    fn spec() -> LeanSpec {
        let dir = TempDir::new().expect("a temporary directory");
        let path = dir.path().join("M.lean");
        std::fs::write(&path, MACHINE).expect("writable");
        LeanSpec::load(&path.to_string_lossy()).expect("it loads")
    }

    fn kept(fake: &impl Verifier, spec: &LeanSpec, invariants: &[&str]) -> Settled<Vec<String>> {
        Checker::new(fake, table()).kept(spec, invariants, &|left| {
            Some(inductive_together(spec, left))
        })
    }

    fn broken_at(code: &str, theorem: &str) -> Option<LeanResult> {
        let at = code
            .lines()
            .position(|line| line.starts_with(&format!("theorem _root_.M.{theorem}")))?;
        Some(fail(
            "unsolved goals",
            u32::try_from(at + 1).expect("a line"),
            0,
            "noise",
        ))
    }

    #[test]
    fn an_invariant_lean_rejects_is_dropped_and_the_rest_are_tried_again() {
        let fake = scripted(|code| {
            broken_at(code, "c.formal_step")
                .or_else(|| broken_at(code, "b.formal_start"))
                .unwrap_or_else(ok)
        });
        let kept = kept(&fake, &spec(), &["a", "b", "c"]);
        assert_eq!(
            kept,
            Settled {
                found: vec!["a".to_string()],
                by_lean: true
            }
        );
        assert_eq!(*fake.asked.lock(), 3);
    }

    #[test]
    fn dropping_every_invariant_is_an_answer_lean_gave() {
        let fake = scripted(|code| broken_at(code, "a.formal_step").unwrap_or_else(ok));
        let kept = kept(&fake, &spec(), &["a"]);
        assert_eq!((kept.found, kept.by_lean), (Vec::new(), true));
    }

    #[test]
    fn an_invariant_false_at_the_start_never_reaches_the_steps() {
        let fake = scripted(|code| {
            if code.contains("a.formal_step") {
                fail("timeout", 0, 0, "noise")
            } else {
                broken_at(code, "a.formal_start").unwrap_or_else(ok)
            }
        });
        let kept = kept(&fake, &spec(), &["a", "b"]);
        assert_eq!((kept.found, kept.by_lean), (vec!["b".to_string()], true));
        assert_eq!(*fake.asked.lock(), 2);
    }

    #[test]
    fn an_error_in_the_spec_or_a_timeout_drops_nothing_one_by_one() {
        for (result, by_lean) in [
            (fail("bad spec", 2, 0, "noise"), true),
            (fail("timeout", 0, 0, "noise"), false),
            (LeanResult::default(), false),
        ] {
            let fake = scripted(|_| result.clone());
            let kept = kept(&fake, &spec(), &["a", "b"]);
            assert_eq!((kept.found, kept.by_lean), (Vec::new(), by_lean));
            assert_eq!(*fake.asked.lock(), 1);
        }
    }

    #[test]
    fn the_symbolic_bound_stops_where_lean_does_and_a_timeout_settles_nothing() {
        for (result, by_lean) in [
            (fail("unsolved goals", 40, 0, "noise"), true),
            (fail("timeout", 0, 0, "noise"), false),
        ] {
            let fake = scripted(|code| {
                if code.contains("∀ a0 a1 a2,") {
                    result.clone()
                } else {
                    ok()
                }
            });
            let survived = Checker::new(&fake, table()).symbolic(&spec(), "b");
            assert_eq!((survived.found, survived.by_lean), (2, by_lean));
        }
    }

    #[test]
    fn a_counterexample_the_search_found_counts_only_when_lean_proves_it() {
        let printed = serde_json::json!({
            "severity": "information",
            "data": "formal-finite b broken \u{1f}[M.Action.up]\n",
            "pos": { "line": 1, "column": 0 },
        })
        .to_string();
        for proved in [true, false] {
            let fake = scripted(|code| {
                if code.contains("FormalFinite") {
                    LeanResult {
                        success: false,
                        output: printed.clone(),
                        errors: Vec::new(),
                        ..LeanResult::default()
                    }
                } else if proved {
                    ok()
                } else {
                    fail("unsolved goals", 40, 0, "noise")
                }
            });
            let settled = Checker::new(&fake, table()).broken(&spec(), "b", &|| false);
            assert_eq!(settled.found.is_some(), proved);
            assert!(settled.by_lean);
        }
    }

    #[test]
    fn a_stopped_search_asks_lean_nothing_and_claims_no_answer() {
        let fake = scripted(|_| panic!("the search was stopped"));
        let settled = Checker::new(&fake, table()).broken(&spec(), "b", &|| true);
        assert!(settled.found.is_none());
        assert!(!settled.by_lean);
    }

    fn says(text: &str) -> LeanResult {
        let printed = serde_json::json!({
            "severity": "information",
            "data": text,
            "pos": { "line": 1, "column": 0 },
        });
        LeanResult {
            success: false,
            output: printed.to_string(),
            errors: Vec::new(),
            ..LeanResult::default()
        }
    }

    #[test]
    fn the_branch_formal_first_took_goes_first_in_the_next_run() {
        let asked = Shared::from(Vec::<String>::new());
        let fake = scripted(|code| {
            asked.lock().push(code.to_string());
            LeanResult {
                success: true,
                ..says("formal_first 7:3\n")
            }
        });
        let checker = Checker::new(&fake, table());
        checker.recall(vec![(5, 1)]);
        let kept = checker.kept(&spec(), &["a", "b"], &|_| None);
        assert_eq!(kept.found, ["a", "b"]);
        let asked = asked.lock().clone();
        assert!(asked[0].contains("\nset_option formal.memory \"5:1\"\n"));
        assert!(asked[1].contains("\nset_option formal.memory \"5:1,7:3\"\n"));
        assert_eq!(checker.memory(), [(5, 1), (7, 3)]);
        checker.recall((0..=MEMORY_GOALS as u64).map(|key| (key, 0)).collect());
        let memory = checker.memory();
        assert_eq!(memory.len(), MEMORY_GOALS);
        assert_eq!(memory[0].0, 1);
    }

    #[test]
    fn the_memory_keeps_only_a_key_formal_first_could_have_written() {
        let asked = Shared::from(Vec::<String>::new());
        let fake = scripted(|code| {
            asked.lock().push(code.to_string());
            let output = ["formal_first 1\" #exit --:0", "formal_first 7:3"]
                .map(|data| says(data).output)
                .join("\n");
            LeanResult {
                success: true,
                output,
                ..LeanResult::default()
            }
        });
        let checker = Checker::new(&fake, table());
        let _ = checker.kept(&spec(), &["a"], &|_| None);
        assert_eq!(checker.memory(), [(7, 3)]);
        assert!(asked.lock().iter().all(|code| !code.contains("#exit")));
    }

    #[test]
    fn a_learned_invariant_counts_only_when_lean_keeps_it_with_the_property() {
        for keeps in [true, false] {
            let fake = scripted(|code| {
                if code.contains("FormalLearn.choose all") {
                    says("formal-learned s.n = 0\nformal-learned s.n = 1\n")
                } else if code.contains("FormalLearn.lang") {
                    says("formal-learned [[(0, true)]]\n")
                } else {
                    broken_at(code, "formal_learned_1.formal_step")
                        .or_else(|| (!keeps).then(|| broken_at(code, "b.formal_step"))?)
                        .unwrap_or_else(ok)
                }
            });
            let settled = Checker::new(&fake, table()).learned(&spec(), &["b"], Clauses::Plain);
            let want: &[&str] = if keeps { &["s.n = 0"] } else { &[] };
            assert_eq!(settled.found, want);
        }
    }

    #[test]
    fn the_interpreter_never_learns_which_node_a_number_names() {
        let fake = scripted(|code| {
            assert!(!code.contains("FormalLearn.lang"), "the interpreter ran");
            broken_at(code, "b.formal_step").unwrap_or_else(ok)
        });
        let settled = Checker::new(&fake, table()).learned(&spec(), &["b"], Clauses::Equal);
        assert_eq!(settled.found, Vec::<String>::new());
        assert_eq!(fake.computed.lock().len(), 1);
    }

    #[test]
    fn a_history_invariant_that_holds_with_the_property_needs_no_learner() {
        let fake = scripted(|code| {
            assert!(!code.contains("FormalLearn.lang"), "the learner ran");
            if code.contains("#formal_history") {
                says("formal-learned s.n = 0\n")
            } else {
                ok()
            }
        });
        let settled = Checker::new(&fake, table()).learned(&spec(), &["b"], Clauses::Plain);
        assert_eq!(settled.found, ["s.n = 0"]);
    }

    #[test]
    fn the_learner_assumes_the_history_invariants_lean_kept() {
        let assumed = Shared::from(false);
        let fake = scripted(|code| {
            if code.contains("#formal_history") {
                says("formal-learned s.n = 1\n")
            } else if code.contains("FormalLearn.choose all") {
                *assumed.lock() =
                    code.contains("formal_learned_0 (s : _root_.M.State) : Prop := s.n = 1");
                says("formal-learned s.n = 0\n")
            } else if code.contains("FormalLearn.lang") {
                says("formal-learned [[(0, true)]]\n")
            } else if code.contains("formal_learned_1") {
                ok()
            } else {
                broken_at(code, "b.formal_step").unwrap_or_else(ok)
            }
        });
        let settled = Checker::new(&fake, table()).learned(&spec(), &["b"], Clauses::Plain);
        assert_eq!(settled.found, ["s.n = 0", "s.n = 1"]);
        assert!(*assumed.lock());
    }

    #[test]
    fn the_existential_pass_reuses_the_history_invariants_the_plain_pass_kept() {
        let histories = Shared::from(0);
        let fake = scripted(|code| {
            if code.contains("#formal_history") {
                *histories.lock() += 1;
                says("formal-learned s.n = 1\n")
            } else if code.contains("FormalLearn.lang") {
                says("")
            } else {
                broken_at(code, "b.formal_step").unwrap_or_else(ok)
            }
        });
        let checker = Checker::new(&fake, table());
        for kind in [Clauses::Plain, Clauses::Existential] {
            assert_eq!(
                checker.learned(&spec(), &["b"], kind).found,
                Vec::<String>::new()
            );
        }
        assert_eq!(*histories.lock(), 1);
    }

    #[test]
    fn the_history_invariants_that_timed_out_get_one_more_try() {
        let histories = Shared::from(0);
        let fake = scripted(|code| {
            if code.contains("#formal_history") {
                *histories.lock() += 1;
                says("formal-learned s.n = 1\n")
            } else if code.contains("FormalLearn.lang") {
                says("")
            } else {
                fail("timeout", 0, 0, "noise")
            }
        });
        let checker = Checker::new(&fake, table());
        for (kind, asked) in [
            (Clauses::Existential, 1),
            (Clauses::Existential, 2),
            (Clauses::Comparing, 2),
        ] {
            let settled = checker.learned(&spec(), &["b"], kind);
            assert_eq!((settled.found, settled.by_lean), (Vec::new(), false));
            assert_eq!(*histories.lock(), asked, "{kind:?}");
        }
    }

    #[test]
    fn an_invariant_the_search_refutes_is_never_proved_by_the_learner_beside_it() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = formal_service::cache::ProofCache::new(
            dir.path().join("cache"),
            Duration::from_hours(1),
            || Some("Lean".to_string()),
        );
        let source = spec().source;
        let fake = scripted(|code| {
            if code == source || code.contains("formal_learned_0") {
                return ok();
            }
            if code.contains("#formal_history") {
                return says("formal-learned s.n = 1\n");
            }
            if code.contains("FormalFinite") {
                return says("formal-finite b broken \u{1f}[M.Action.up]\n");
            }
            if code.contains("[M.Action.up]") {
                return ok();
            }
            let line = code.trim_end().lines().count().saturating_sub(2);
            fail(
                "unsolved goals",
                u32::try_from(line).expect("a line"),
                0,
                "noise",
            )
        });
        let session = formal_service::session::Sessions::default()
            .open_spec(&fake, &cache, spec())
            .expect("it compares nothing");
        let ids = ["M.a.always", "M.b.always", "M.c.always"].map(str::to_string);
        let outcomes = session.lock().expect("a fresh session").prove(
            &Checker::new(&fake, table()),
            &cache,
            &ids,
        );
        let proved: Vec<&str> = outcomes
            .iter()
            .filter(|outcome| outcome.verified())
            .map(|outcome| outcome.id.as_str())
            .collect();
        assert!(proved.contains(&"M.a.always"), "{outcomes:?}");
        assert!(!proved.contains(&"M.b.always"), "{outcomes:?}");
    }

    #[test]
    fn existential_clauses_wait_until_the_plain_ones_failed_for_every_group() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = formal_service::cache::ProofCache::new(
            dir.path().join("cache"),
            Duration::from_hours(1),
            || Some("Lean".to_string()),
        );
        let kinds = Shared::from(Vec::new());
        let source = spec().source;
        let fake = scripted(|code| {
            if code == source {
                return ok();
            }
            if code.contains("FormalLearn.clauses") {
                kinds.lock().push(code.contains("2 1 from"));
            }
            let line = code.trim_end().lines().count().saturating_sub(2);
            fail(
                "unsolved goals",
                u32::try_from(line).expect("a line"),
                0,
                "noise",
            )
        });
        let session = formal_service::session::Sessions::default()
            .open_spec(&fake, &cache, spec())
            .expect("it compares nothing");
        let ids = ["M.a.always", "M.b.always"].map(str::to_string);
        session
            .lock()
            .expect("a fresh session")
            .prove(&Checker::new(&fake, table()), &cache, &ids);
        let learned: Vec<bool> = kinds.lock().iter().copied().take(6).collect();
        assert_eq!(learned, [false, false, false, true, true, true]);
    }

    #[test]
    fn steps_that_time_out_do_not_settle_that_nothing_can_be_learned() {
        let fake = scripted(|code| {
            if code.contains("FormalLearn.choose all") {
                says("formal-learned s.n = 0\n")
            } else if code.contains("FormalLearn.lang") {
                says("formal-learned [[(0, true)]]\n")
            } else {
                fail("timeout", 0, 0, "noise")
            }
        });
        let settled = Checker::new(&fake, table()).learned(&spec(), &["b"], Clauses::Plain);
        assert_eq!((settled.found, settled.by_lean), (Vec::new(), false));
    }

    #[test]
    fn the_bound_takes_the_layers_when_they_reach_further_and_the_unrolling_otherwise() {
        for (proves, want) in [(true, 4), (false, 3)] {
            let fake = scripted(|code| {
                if code.contains("FormalLearn.layers all") {
                    says(&"formal-learned layer;s.n = 0\n".repeat(5))
                } else if code.contains("FormalLearn") {
                    says("formal-learned [[[(0, true)]]]\n")
                } else if code.contains("formal_layer_run_0") && !proves {
                    fail("unsolved goals", 40, 0, "noise")
                } else {
                    ok()
                }
            });
            let survived = Checker::new(&fake, table()).symbolic(&spec(), "b");
            assert_eq!((survived.found, survived.by_lean), (want, true));
        }
    }

    #[test]
    fn a_search_that_timed_out_settles_nothing() {
        let fake = scripted(|_| fail("timeout", 0, 0, "noise"));
        let settled = Checker::new(&fake, table()).broken(&spec(), "b", &|| false);
        assert_eq!((settled.found, settled.by_lean), (None, false));
    }

    #[test]
    fn a_second_run_asks_lean_nothing_about_what_it_settled() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = formal_service::cache::ProofCache::new(
            dir.path().join("cache"),
            Duration::from_hours(1),
            || Some("Lean".to_string()),
        );
        let path = dir.path().join("M.lean");
        std::fs::write(&path, MACHINE).expect("writable");
        let source = spec().source;
        let fake = scripted(|code| {
            if code == source {
                return ok();
            }
            let line = code.trim_end().lines().count().saturating_sub(2);
            fail(
                "unsolved goals",
                u32::try_from(line).expect("a line"),
                0,
                "noise",
            )
        });
        let mut asked = Vec::new();
        for _ in 0..2 {
            let spec = LeanSpec::load(&path.to_string_lossy()).expect("it loads");
            let session = formal_service::session::Sessions::default()
                .open_spec(&fake, &cache, spec)
                .expect("it compares nothing");
            let before = *fake.asked.lock();
            session.lock().expect("a fresh session").prove(
                &Checker::new(&fake, table()),
                &cache,
                &["M.b.always".to_string()],
            );
            asked.push(*fake.asked.lock() - before);
        }
        assert!(asked[0] > 0, "{asked:?}");
        assert_eq!(asked[1], 0, "{asked:?}");
    }

    #[test]
    fn the_run_that_keeps_the_invariants_is_the_proof_of_them() {
        let fake = scripted(|code| broken_at(code, "c.formal_step").unwrap_or_else(ok));
        let spec = spec();
        let checker = Checker::new(&fake, table());
        let kept = checker.kept(&spec, &["a", "b", "c"], &|left| {
            Some(inductive_together(&spec, left))
        });
        assert_eq!(kept.found, ["a", "b"]);
        let asked = *fake.asked.lock();
        let proof = inductive_together(&spec, &["a", "b"]);
        let outcomes = checker.prove_together(&proof);
        assert!(outcomes.iter().all(Outcome::verified));
        assert_eq!(*fake.asked.lock(), asked);
        let again = checker.prove_together(&proof);
        assert!(again.iter().all(Outcome::verified));
        assert_eq!(*fake.asked.lock(), asked + 1);
    }

    #[test]
    fn the_proof_of_the_learned_invariants_is_the_run_that_kept_them() {
        let fake = scripted(|code| {
            if code.contains("#formal_history") {
                says("formal-learned s.n = 0\n")
            } else {
                ok()
            }
        });
        let spec = spec();
        let checker = Checker::new(&fake, table());
        let settled = checker.learned(&spec, &["b"], Clauses::Plain);
        assert_eq!(settled.found, ["s.n = 0"]);
        let asked = *fake.asked.lock();
        let proof = learned_together(&spec, &["b"], &settled.found).expect("a proof");
        assert!(checker.prove_together(&proof).iter().all(Outcome::verified));
        assert_eq!(*fake.asked.lock(), asked);
    }

    #[test]
    fn the_learner_compiles_while_lean_checks_the_history_and_runs_what_it_compiled() {
        let fake = scripted(|code| broken_at(code, "b.formal_step").unwrap_or_else(ok));
        let spec = spec();
        let checker = Checker::new(&fake, table());
        let settled = checker.learned(&spec, &["b"], Clauses::Plain);
        assert_eq!(settled.found, Vec::<String>::new());
        let plain = spec.program(&["b"], Clauses::Plain).expect("a program");
        let computed = fake.computed.lock().clone();
        assert_ne!(computed, Vec::<String>::new());
        assert!(computed.iter().all(|program| *program == plain));
        assert!(
            fake.prepared
                .lock()
                .iter()
                .any(|(early, _)| *early == plain)
        );
    }

    #[test]
    fn the_wider_compile_stops_when_the_plain_pass_proves_the_invariant() {
        let fake = scripted(|code| {
            if code.contains("#formal_history") {
                ok()
            } else if code.contains("formal_lang") {
                says("formal-learned s.n = 0\n")
            } else if code.contains("formal_learned_0") {
                ok()
            } else {
                broken_at(code, "b.formal_step").unwrap_or_else(ok)
            }
        });
        let spec = spec();
        let settled = Checker::new(&fake, table()).learned(&spec, &["b"], Clauses::Plain);
        assert_eq!(settled.found, ["s.n = 0"]);
        let wide = spec
            .program(&["b"], Clauses::Existential)
            .expect("a program");
        let prepared = fake.prepared.lock().clone();
        assert!(prepared.iter().any(|(program, _)| *program == wide));
        assert!(prepared.iter().all(|(_, stopped)| *stopped));
    }

    #[test]
    fn a_plain_learner_that_fails_compiles_the_program_of_the_wider_clauses() {
        let fake = scripted(|code| broken_at(code, "b.formal_step").unwrap_or_else(ok));
        let spec = spec();
        let checker = Checker::new(&fake, table());
        let plain = checker.learned(&spec, &["b"], Clauses::Plain);
        assert_eq!(plain.found, Vec::<String>::new());
        let prepared: Vec<String> = fake
            .prepared
            .lock()
            .iter()
            .map(|(program, _)| program.clone())
            .collect();
        fake.computed.lock().clear();
        let wide = checker.learned(&spec, &["b"], Clauses::Existential);
        assert_eq!(wide.found, Vec::<String>::new());
        let computed = fake.computed.lock().clone();
        assert_ne!(computed, Vec::<String>::new());
        assert!(computed.iter().all(|program| prepared.contains(program)));
    }

    #[test]
    fn a_learner_the_history_settles_stops_its_compile_rather_than_wait_for_it() {
        let fake = scripted(|code| {
            if code.contains("#formal_history") {
                says("formal-learned s.n = 0\n")
            } else {
                ok()
            }
        });
        let spec = spec();
        let settled = Checker::new(&fake, table()).learned(&spec, &["b"], Clauses::Plain);
        assert_eq!(settled.found, ["s.n = 0"]);
        assert!(fake.prepared.lock().iter().all(|(_, stopped)| *stopped));
        assert!(fake.computed.lock().is_empty());
    }

    #[test]
    fn the_lines_of_a_learned_proof_are_those_of_its_theorems() {
        let spec = spec();
        let proof = learned_together(&spec, &["b"], &["s.n = 0".to_string()]).expect("a proof");
        let line = |at: u32| {
            let at = usize::try_from(at).expect("a line") - 1;
            proof
                .proof
                .lean_code
                .lines()
                .nth(at)
                .unwrap_or_default()
                .to_string()
        };
        let heads: Vec<String> = proof.proof.starts.iter().map(|at| line(*at)).collect();
        assert!(
            heads[0].starts_with("theorem _root_.M.b.formal_start "),
            "{heads:?}"
        );
        assert!(
            heads[1].starts_with("theorem _root_.M.formal_learned_0.formal_start "),
            "{heads:?}"
        );
        assert!(line(proof.proof.results).starts_with("theorem _root_.M.b.always.holds "));
    }

    #[test]
    fn an_error_in_the_proof_of_a_property_drops_no_invariant() {
        let fake = scripted(|code| {
            let at = code.lines().position(|line| line.contains(".holds : "));
            at.map_or_else(ok, |at| {
                fail(
                    "type mismatch",
                    u32::try_from(at + 2).expect("a line"),
                    0,
                    "noise",
                )
            })
        });
        let kept = kept(&fake, &spec(), &["a", "b"]);
        assert_eq!((kept.found, kept.by_lean), (Vec::new(), true));
    }

    #[test]
    fn the_invariants_are_proved_in_one_run_that_states_each_of_them() {
        let fake = scripted(|code| {
            assert!(code.contains("#formal_holds \"M.a.always\""), "{code}");
            assert!(code.contains("#formal_holds \"M.b.always\""), "{code}");
            ok()
        });
        let spec = spec();
        let outcomes =
            Checker::new(&fake, table()).prove_together(&inductive_together(&spec, &["a", "b"]));
        assert!(outcomes.iter().all(Outcome::verified));
        assert_eq!(*fake.asked.lock(), 1);
    }
}

mod recheck {
    use tempfile::TempDir;

    use super::*;

    type Asked = (String, Option<(String, Vec<String>)>);

    #[derive(Default)]
    struct Recording {
        asked: Shared<Vec<Asked>>,
        batches: bool,
        refuses: bool,
    }

    impl Verifier for Recording {
        fn verify(&self, _lean_code: &str, _timeout: Option<Duration>) -> LeanResult {
            unreachable!("a proof someone sent is checked with `check`")
        }

        fn check(&self, _lean_code: &str, _timeout: Option<Duration>) -> LeanResult {
            LeanResult {
                success: true,
                ..LeanResult::default()
            }
        }

        fn verify_batch(
            &self,
            entries: &mut [BatchEntry],
            timeout: Option<Duration>,
        ) -> Option<Vec<(String, LeanResult)>> {
            self.batches.then(|| {
                entries
                    .iter()
                    .map(|entry| (entry.key.clone(), self.check("", timeout)))
                    .collect()
            })
        }

        fn recheck(
            &self,
            result: LeanResult,
            lean_code: &str,
            spec: Option<(&str, &[&str])>,
            _timeout: Option<Duration>,
        ) -> LeanResult {
            self.asked.lock().push((
                lean_code.to_string(),
                spec.map(|(trusted, ids)| {
                    (
                        trusted.to_string(),
                        ids.iter().map(ToString::to_string).collect(),
                    )
                }),
            ));
            if self.refuses {
                return fail(RECHECK_FAILED, 1, 0, "");
            }
            result
        }

        fn recheck_batch(
            &self,
            results: Vec<(String, LeanResult)>,
            _timeout: Option<Duration>,
        ) -> Vec<(String, LeanResult)> {
            let asked = results.iter().map(|(key, _)| (key.clone(), None));
            self.asked.lock().extend(asked);
            results
        }
    }

    const PROOF: &str = "theorem S.p.holds : S.p := by\n  have _ := \"\nimport Init theorem smuggled : True := trivial\"\n  trivial\n";

    #[test]
    fn a_spec_proof_is_checked_again_after_the_spec_alone() {
        let dir = TempDir::new().expect("a temporary directory");
        let path = dir.path().join("S.lean");
        std::fs::write(&path, "namespace S\n\ndef p : Prop := True\n\nend S\n").expect("writable");
        let spec = LeanSpec::load(&path.to_string_lossy()).expect("it loads");
        let fake = Recording::default();
        let outcomes = Checker::new(&fake, table()).check_all_against(
            &spec,
            &[Submission::new("S.p", PROOF)],
            None,
        );
        assert!(outcomes[0].verified(), "{outcomes:?}");
        let asked = fake.asked.lock();
        let [(lean_code, Some((trusted, ids)))] = asked.as_slice() else {
            panic!("one recheck with the spec, got {asked:?}");
        };
        assert_eq!(lean_code, PROOF);
        assert_eq!(*ids, ["S.p"]);
        assert!(trusted.contains("def p : Prop := True"), "{trusted}");
        assert!(!trusted.contains("smuggled"), "{trusted}");
    }

    #[test]
    fn a_spec_proof_that_takes_the_next_command_is_not_proved() {
        let dir = TempDir::new().expect("a temporary directory");
        let path = dir.path().join("S.lean");
        std::fs::write(&path, "namespace S\n\ndef p : Prop := True\n\nend S\n").expect("writable");
        let spec = LeanSpec::load(&path.to_string_lossy()).expect("it loads");
        let open = "theorem S.p.holds : S.p := trivial\nset_option maxRecDepth 1000 in\n";
        let outcomes = Checker::new(&Recording::default(), table()).check_all_against(
            &spec,
            &[Submission::new("S.p", open)],
            None,
        );
        assert!(!outcomes[0].verified(), "{outcomes:?}");
    }

    #[test]
    fn a_spec_proof_that_the_second_check_refuses_is_not_proved() {
        let dir = TempDir::new().expect("a temporary directory");
        let path = dir.path().join("S.lean");
        std::fs::write(&path, "namespace S\n\ndef p : Prop := True\n\nend S\n").expect("writable");
        let spec = LeanSpec::load(&path.to_string_lossy()).expect("it loads");
        let fake = Recording {
            refuses: true,
            ..Recording::default()
        };
        let outcomes = Checker::new(&fake, table()).check_all_against(
            &spec,
            &[Submission::new("S.p", PROOF)],
            None,
        );
        assert!(!outcomes[0].verified(), "{outcomes:?}");
    }

    #[test]
    fn a_proof_without_a_spec_is_checked_again_on_its_own() {
        let fake = Recording::default();
        let outcomes =
            Checker::new(&fake, table()).check_batch(&[Submission::new("t", PROOF)], None);
        assert!(outcomes[0].verified(), "{outcomes:?}");
        assert_eq!(*fake.asked.lock(), [(PROOF.to_string(), None)]);
    }

    #[test]
    fn each_proof_of_a_batch_is_checked_again() {
        let fake = Recording {
            batches: true,
            ..Recording::default()
        };
        let outcomes = Checker::new(&fake, table()).check_batch(
            &[Submission::new("t", PROOF), Submission::new("u", PROOF)],
            None,
        );
        assert!(outcomes.iter().all(Outcome::verified), "{outcomes:?}");
        assert_eq!(
            *fake.asked.lock(),
            [("t".to_string(), None), ("u".to_string(), None)]
        );
    }
}

mod confirming {
    use formal_lean::verifier::Proved;

    use super::*;

    fn passing(names: &[&str]) -> LeanResult {
        LeanResult {
            success: true,
            proved: Some(
                names
                    .iter()
                    .map(|name| Proved {
                        name: (*name).to_string(),
                        statement: "2 + 2 = 4".to_string(),
                        uses: Vec::new(),
                    })
                    .collect(),
            ),
            ..LeanResult::default()
        }
    }

    const DECLARING: &str = "namespace N\n\n@[simp] theorem t : 2 + 2 = 4 := rfl\n\nend N\n";

    #[test]
    fn a_theorem_the_proof_declares_must_be_confirmed() {
        let fake = Fake::answering(passing(&["N.other"]));
        let outcomes =
            Checker::new(&fake, table()).check_batch(&[Submission::new("p", DECLARING)], None);
        assert!(!outcomes[0].verified(), "{outcomes:?}");
        assert!(outcomes[0].error.contains("`N.t`"), "{}", outcomes[0].error);
    }

    #[test]
    fn a_confirmed_theorem_is_reported_with_its_statement() {
        let fake = Fake::answering(passing(&["N.t"]));
        let outcomes =
            Checker::new(&fake, table()).check_batch(&[Submission::new("p", DECLARING)], None);
        assert!(outcomes[0].verified(), "{outcomes:?}");
        assert_eq!(
            outcomes[0].proved,
            passing(&["N.t"]).proved.unwrap_or_default()
        );
    }

    #[test]
    fn each_proof_of_a_batch_must_have_its_theorems_confirmed() {
        let fake = Fake::batching(&[("p", passing(&["N.t"])), ("q", passing(&[]))]);
        let outcomes = Checker::new(&fake, table()).check_batch(
            &[
                Submission::new("p", DECLARING),
                Submission::new("q", DECLARING),
            ],
            None,
        );
        let verified: Vec<bool> = outcomes.iter().map(Outcome::verified).collect();
        assert_eq!(verified, [true, false], "{outcomes:?}");
    }
}

mod one_proof_of_several_properties {
    use tempfile::TempDir;

    use super::*;

    const BOTH: &str = "theorem S.p.holds : S.p := trivial\ntheorem S.q.holds : S.q := trivial\n";

    fn spec(dir: &TempDir) -> LeanSpec {
        let path = dir.path().join("S.lean");
        std::fs::write(
            &path,
            "namespace S\ndef p : Prop := True\ndef q : Prop := True\ndef r : Prop := True\nend S\n",
        )
        .expect("writable");
        LeanSpec::load(&path.to_string_lossy()).expect("it loads")
    }

    fn checked(fake: &Fake, submissions: &[Submission]) -> Vec<Outcome> {
        let dir = TempDir::new().expect("a temporary directory");
        Checker::new(fake, table()).check_all_against(&spec(&dir), submissions, None)
    }

    fn shared() -> [Submission; 3] {
        [
            Submission::new("S.p", BOTH),
            Submission::new("S.r", "theorem S.r.holds : S.r := trivial\n"),
            Submission::new("S.q", BOTH),
        ]
    }

    #[test]
    fn it_costs_one_run_that_states_each_of_them() {
        let fake = Fake::default();
        let outcomes = checked(&fake, &shared());
        assert!(outcomes.iter().all(Outcome::verified), "{outcomes:?}");
        let ids: Vec<&str> = outcomes.iter().map(|outcome| outcome.id.as_str()).collect();
        assert_eq!(ids, ["S.p", "S.r", "S.q"]);
        let asked = fake.verified.lock();
        assert_eq!(asked.len(), 2, "{asked:?}");
        assert!(
            asked
                .iter()
                .any(|code| code.contains("#formal_holds \"S.p\"")
                    && code.contains("#formal_holds \"S.q\"")),
            "{asked:?}"
        );
    }

    #[test]
    fn an_error_on_a_line_of_the_proof_is_the_error_of_each_of_them() {
        let dir = TempDir::new().expect("a temporary directory");
        let first = spec(&dir)
            .compose("S.p", BOTH)
            .lean_code
            .lines()
            .position(|line| line.starts_with("theorem S.p.holds"))
            .expect("the proof is there");
        let line = u32::try_from(first + 1).expect("a line");
        let fake = Fake::answering(fail("type mismatch", line, 4, "noise"));
        let [p, _, q] = shared();
        let outcomes = checked(&fake, &[p, q]);
        assert_eq!(fake.verify_calls(), 1);
        for outcome in &outcomes {
            assert_eq!(
                (outcome.error.as_str(), outcome.line),
                ("type mismatch", Some(1))
            );
        }
    }

    #[test]
    fn an_error_outside_the_proof_is_settled_for_each_of_them_alone() {
        let fake = Fake::answering(fail("there is no theorem `S.q.holds`", 9999, 0, "noise"));
        let [p, _, q] = shared();
        let outcomes = checked(&fake, &[p, q]);
        assert!(!outcomes.iter().any(Outcome::verified));
        let asked = fake.verified.lock();
        let both = |code: &String| {
            code.contains("#formal_holds \"S.p\"") && code.contains("#formal_holds \"S.q\"")
        };
        assert_eq!(
            asked.iter().filter(|code| both(code)).count(),
            1,
            "{asked:?}"
        );
        assert!(asked.len() > 2, "{asked:?}");
    }

    #[test]
    fn a_run_out_of_time_is_not_repeated_for_each_of_them() {
        let fake = Fake::answering(fail("Lean took more than 120s", 0, 0, ""));
        let [p, _, q] = shared();
        let outcomes = checked(&fake, &[p, q]);
        assert_eq!(fake.verify_calls(), 1);
        for outcome in &outcomes {
            assert!(!outcome.verified());
            assert_eq!(outcome.error, "Lean took more than 120s");
        }
    }

    #[test]
    fn a_failure_of_the_second_check_is_settled_for_each_of_them_alone() {
        let late = format!("{RECHECK_FAILED}con-ron took more than 120s");
        let fake = Fake::answering(fail(&late, 9999, 0, ""));
        let [p, _, q] = shared();
        checked(&fake, &[p, q]);
        assert_eq!(fake.verify_calls(), 3);
    }

    #[test]
    fn an_error_that_names_one_of_them_first_is_settled_for_each_alone() {
        let named = fail("`S.q.holds` does not state `S.q`", 9999, 0, "noise");
        let sorry = fail("declaration uses `sorry`", 8, 0, "noise");
        let mixed = LeanResult {
            errors: [named.errors, sorry.errors].concat(),
            ..named
        };
        let fake = Fake::answering(mixed);
        let [p, _, q] = shared();
        checked(&fake, &[p, q]);
        assert_eq!(fake.verify_calls(), 3);
    }

    #[test]
    fn a_failed_tactic_is_recovered_once_for_all_of_them() {
        let dir = TempDir::new().expect("a temporary directory");
        let spec = spec(&dir);
        let proof = "theorem S.p.holds : S.p := trivial\ntheorem S.q.holds : S.q := by\n  omega\n";
        let composed = spec.compose("S.p", proof).lean_code;
        let at = composed
            .lines()
            .position(|line| line == "  omega")
            .expect("it is there");
        let fake = Scripted {
            asked: Shared::default(),
            line: u32::try_from(at + 1).expect("a line"),
        };
        let outcomes = Checker::new(&fake, table()).check_all_against(
            &spec,
            &[Submission::new("S.p", proof), Submission::new("S.q", proof)],
            None,
        );
        assert!(
            outcomes
                .iter()
                .all(|outcome| outcome.verified() && outcome.recovered),
            "{outcomes:?}"
        );
        assert_eq!(*fake.asked.lock(), 2);
    }

    struct Scripted {
        asked: Shared<usize>,
        line: u32,
    }

    impl Verifier for Scripted {
        fn verify(&self, _lean_code: &str, _timeout: Option<Duration>) -> LeanResult {
            let mut asked = self.asked.lock();
            *asked += 1;
            if *asked == 1 {
                fail("omega failed", self.line, 2, "")
            } else {
                ok()
            }
        }

        fn verify_batch(
            &self,
            _entries: &mut [BatchEntry],
            _timeout: Option<Duration>,
        ) -> Option<Vec<(String, LeanResult)>> {
            None
        }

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
    }
}
