//! The invariants proved by induction, and the facts learned for them.

use std::time::Instant;

use formal_core::lean_spec::Clauses;
use formal_lean::run::Captured;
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
    let outcomes =
        session
            .lock()
            .expect("a fresh session")
            .prove(&Checker::new(&fake, table()), &cache, &ids);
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
