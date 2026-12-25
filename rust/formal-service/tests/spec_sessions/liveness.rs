//! The properties that hold on each fair run.

use super::*;

fn failing(runner: &Runner, name: &str, spec: &str, proofs: &[(&str, &str)]) -> Vec<String> {
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join(format!("{name}.lean"));
    fs::write(&path, spec).expect("written");
    let proofs: Vec<(String, String)> = proofs
        .iter()
        .map(|(id, proof)| (format!("{name}.{id}"), (*proof).to_string()))
        .collect();
    let checked = check(runner, &dir, load(&path), &proofs);
    assert_eq!(checked.outcomes.len(), proofs.len());
    checked
        .outcomes
        .iter()
        .filter(|outcome| !outcome.verified())
        .map(|outcome| outcome.id.clone())
        .collect()
}

#[test]
fn a_spec_proves_safety_and_liveness_with_formal_s_temporal_library() {
    let Some(runner) = runner() else {
        return;
    };
    let live = "import Formal.Temporal\n\nnamespace Live\n\ninductive Action where\n  | inc\n  | reset\n\nstructure State where\n  count : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨min (s.count + 1) 2⟩\n  | .reset => ⟨0⟩\n\ndef count_stays_small : Prop := Temporal.always init step (fun s => s.count ≤ 2)\n\ndef a_fair_reset_empties_the_count : Prop :=\n  Temporal.leadsTo init step (Temporal.fair Action.reset) (fun s => 0 < s.count) (fun s => s.count = 0)\n\ndef a_reset_empties_the_count_without_fairness : Prop :=\n  Temporal.leadsTo init step (fun _ => True) (fun s => 0 < s.count) (fun s => s.count = 0)\n\ndef unfairness_breaks_it : Prop := ¬ a_reset_empties_the_count_without_fairness\n\nend Live\n";
    let always = "namespace Live\n\ntheorem count_stays_small.holds : count_stays_small :=\n  Temporal.always_of_inductive (by simp [init]) (by\n    intro s a h\n    cases a <;> simp [step] <;> omega)\n\nend Live\n";
    let leads = "namespace Live\n\ntheorem a_fair_reset_empties_the_count.holds : a_fair_reset_empties_the_count :=\n  Temporal.leadsTo_of_fair_step Action.reset (fun _ fair => fair) ⟨_, Temporal.fair_constant Action.reset⟩\n    Temporal.always_true\n    (by\n      intro s b _ _ _\n      cases b <;> simp [step] <;> omega)\n    (by\n      intro s _ _ _\n      simp [step])\n\nend Live\n";
    let broken = "namespace Live\n\ntheorem unfairness_breaks_it.holds : unfairness_breaks_it := by\n  unfold unfairness_breaks_it a_reset_empties_the_count_without_fairness Temporal.leadsTo\n  intro ⟨_, leads⟩\n  have positive : ∀ m, 0 < (Temporal.states init step (fun _ => Action.inc) (m + 1)).count := by\n    intro m\n    simp only [Temporal.states, step]\n    omega\n  obtain ⟨m, hm, empty⟩ := leads (fun _ => Action.inc) trivial 1 (by simp [Temporal.states, step, init])\n  have := positive (m - 1)\n  rw [show m - 1 + 1 = m by omega] at this\n  omega\n\nend Live\n";
    let unfair = leads.replace(
        "a_fair_reset_empties_the_count",
        "a_reset_empties_the_count_without_fairness",
    );
    assert_eq!(
        failing(
            &runner,
            "Live",
            live,
            &[
                ("count_stays_small", always),
                ("a_fair_reset_empties_the_count", leads),
                ("a_reset_empties_the_count_without_fairness", &unfair),
                ("unfairness_breaks_it", broken),
            ],
        ),
        ["Live.a_reset_empties_the_count_without_fairness"]
    );
}

#[test]
fn a_decreasing_measure_proves_that_a_fair_drain_empties_the_tank() {
    let Some(runner) = runner() else {
        return;
    };
    let drain = "import Formal.Temporal\n\nnamespace Drain\n\ninductive Action where\n  | drain\n  | wait\n\nstructure State where\n  level : Nat\n\ndef init : State := ⟨3⟩\n\ndef step (s : State) : Action → State\n  | .drain => ⟨s.level - 1⟩\n  | .wait => s\n\ndef a_full_tank_empties : Prop :=\n  Temporal.leadsTo init step (Temporal.fair Action.drain) (fun s => 0 < s.level) (fun s => s.level = 0)\n\ndef the_tank_empties : Prop :=\n  Temporal.eventually init step (Temporal.fair Action.drain) (fun s => s.level = 0)\n\ndef draining_while_waiting_empties_it : Prop :=\n  Temporal.leadsTo init step (fun run => Temporal.fair Action.drain run ∧ Temporal.fair Action.wait run)\n    (fun s => 0 < s.level) (fun s => s.level = 0)\n\nend Drain\n";
    let leads = "namespace Drain\n\ntheorem a_full_tank_empties.holds : a_full_tank_empties :=\n  Temporal.leadsTo_of_measure Action.drain (fun _ fair => fair) ⟨_, Temporal.fair_constant Action.drain⟩\n    Temporal.always_true\n    (fun s => s.level)\n    (by\n      intro s b _ _ _\n      cases b <;> simp [step] <;> omega)\n    (by\n      intro s _ _ _\n      simp [step]\n      omega)\n\nend Drain\n";
    let eventually = "namespace Drain\n\ntheorem the_tank_empties.holds : the_tank_empties :=\n  Temporal.eventually_of_leadsTo (p := fun (s : State) => 0 < s.level) (by simp [init]) a_full_tank_empties.holds\n\nend Drain\n";
    let both = format!("{leads}\n{eventually}");
    let two = leads
        .replace("a_full_tank_empties", "draining_while_waiting_empties_it")
        .replace(
            "(fun _ fair => fair) ⟨_, Temporal.fair_constant Action.drain⟩",
            "(fun _ fair => fair.1)\n    ⟨_, Temporal.fair_cycle Action.drain [Action.wait] Action.drain (by simp),\n      Temporal.fair_cycle Action.drain [Action.wait] Action.wait (by simp)⟩",
        );
    assert_eq!(
        failing(
            &runner,
            "Drain",
            drain,
            &[
                ("a_full_tank_empties", leads),
                ("the_tank_empties", &both),
                ("draining_while_waiting_empties_it", &two),
            ],
        ),
        Vec::<String>::new()
    );
}

#[test]
fn no_temporal_property_holds_for_want_of_a_run() {
    let Some(runner) = runner() else {
        return;
    };
    let empty = "import Formal.Temporal\n\nnamespace Empty\n\ninductive Action where\n\ndef init_breaks_it : Prop :=\n  Temporal.always (1 : Nat) (fun n (_ : Action) => n) (fun n => n = 0)\n\ndef seven_comes_with_no_run : Prop :=\n  Temporal.eventually (1 : Nat) (fun n (_ : Bool) => n) (fun _ => False) (fun n => n = 7)\n\nend Empty\n";
    let no_action = "namespace Empty\n\ntheorem init_breaks_it.holds : init_breaks_it := fun run _ => nomatch run 0\n\nend Empty\n";
    let no_run = "namespace Empty\n\ntheorem seven_comes_with_no_run.holds : seven_comes_with_no_run :=\n  ⟨by simp, fun _ impossible => impossible.elim⟩\n\nend Empty\n";
    assert_eq!(
        failing(
            &runner,
            "Empty",
            empty,
            &[
                ("init_breaks_it", no_action),
                ("seven_comes_with_no_run", no_run),
            ],
        ),
        ["Empty.init_breaks_it", "Empty.seven_comes_with_no_run"]
    );
}

fn liveness_answers(
    runner: &Runner,
    name: &str,
    spec: &str,
) -> (Vec<(String, Vec<String>)>, Vec<String>) {
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join(format!("{name}.lean"));
    fs::write(&path, spec).expect("written");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let session = Sessions::default()
        .open_spec(runner, &cache, load(&path))
        .expect("the spec compares nothing");
    let session = session.lock().expect("a fresh session");
    (
        session
            .refuted
            .iter()
            .map(|refutation| (refutation.id.clone(), refutation.counterexample.clone()))
            .collect(),
        session
            .bounded
            .iter()
            .map(|bound| bound.id.clone())
            .collect(),
    )
}

#[test]
fn a_false_liveness_property_comes_back_with_a_fair_run_that_never_reaches_its_goal() {
    let Some(runner) = runner() else {
        return;
    };
    let live = "import Formal.Temporal\n\nnamespace Live\n\ninductive Action where\n  | inc\n  | reset\n\nstructure State where\n  count : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨min (s.count + 1) 2⟩\n  | .reset => ⟨0⟩\n\ndef a_fair_reset_empties_the_count : Prop :=\n  Temporal.leadsTo init step (Temporal.fair Action.reset) (fun s => 0 < s.count) (fun s => s.count = 0)\n\ndef a_reset_empties_the_count_without_fairness : Prop :=\n  Temporal.leadsTo init step (fun _ => True) (fun s => 0 < s.count) (fun s => s.count = 0)\n\nend Live\n";
    let (refuted, bounded) = liveness_answers(&runner, "Live", live);
    assert_eq!(
        refuted,
        [(
            "Live.a_reset_empties_the_count_without_fairness".to_string(),
            vec![
                "actions := [Live.Action.inc, Live.Action.inc]".to_string(),
                "then forever := [Live.Action.inc]".to_string()
            ]
        )]
    );
    assert_eq!(bounded, ["Live.a_fair_reset_empties_the_count"]);
}

#[test]
fn a_walk_that_stops_inside_a_state_refutes_no_fair_property() {
    let Some(runner) = runner() else {
        return;
    };
    let cut = include_str!("../../../../tests/fixtures/fairness/Cut.lean");
    let (refuted, bounded) = liveness_answers(&runner, "Cut", cut);
    assert_eq!((refuted, bounded), (Vec::new(), Vec::new()));
}

#[test]
fn a_group_over_incomplete_samples_leaves_the_other_properties_their_native_walk() {
    let Some(runner) = runner() else {
        return;
    };
    let wide = include_str!("../../../../tests/fixtures/fairness/Wide.lean");
    let (refuted, bounded) = liveness_answers(&runner, "Wide", wide);
    let steps = refuted
        .iter()
        .map(|(id, trace)| (id.as_str(), trace.join(" ").matches("Action.").count()));
    assert_eq!(steps.collect::<Vec<_>>(), [("Wide.small.always", 500)]);
    assert_eq!(bounded, Vec::<String>::new());
}

#[test]
fn weak_fairness_leaves_a_door_that_strong_fairness_enters() {
    let Some(runner) = runner() else {
        return;
    };
    let door = include_str!("../../../../tests/fixtures/fairness/Door.lean");
    let (refuted, bounded) = liveness_answers(&runner, "Door", door);
    let answer = |name: &str, forever: &str| {
        let forever = format!("then forever := [{forever}]");
        (name.to_string(), vec!["actions := []".to_string(), forever])
    };
    let turning = "Door.Action.turn, Door.Action.turn";
    assert_eq!(
        refuted,
        [
            answer("Door.weak_is_enough", turning),
            answer("Door.turning_is_needed", "Door.Action.enter"),
        ]
    );
    assert_eq!(bounded, ["Door.strong_is_enough"]);
    let proof = include_str!("../../../../tests/fixtures/fairness/strong_is_enough.lean");
    let proofs = [
        ("strong_is_enough", proof.to_string()),
        (
            "weak_is_enough",
            proof.replace("strong_is_enough", "weak_is_enough"),
        ),
    ];
    let proofs = proofs
        .each_ref()
        .map(|(name, proof)| (*name, proof.as_str()));
    let left = failing(&runner, "Door", door, &proofs);
    assert_eq!(left, ["Door.weak_is_enough"]);
}

#[test]
fn a_liveness_property_on_a_walk_cut_at_its_depth_gets_no_answer() {
    let Some(runner) = runner() else {
        return;
    };
    let climb = "import Formal.Temporal\n\nnamespace Climb\n\ninductive Action where\n  | up\n\nstructure State where\n  height : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .up => ⟨s.height + 1⟩\n\ndef the_top_comes : Prop :=\n  Temporal.leadsTo init step (Temporal.fair Action.up) (fun s => s.height < 1000) (fun s => s.height = 1000)\n\nend Climb\n";
    let (refuted, bounded) = liveness_answers(&runner, "Climb", climb);
    assert_eq!(refuted, Vec::<(String, Vec<String>)>::new());
    assert_eq!(bounded, Vec::<String>::new());
}

#[test]
fn a_liveness_property_over_thousands_of_states_naming_the_spec_s_own_max_is_bounded() {
    let Some(runner) = runner() else {
        return;
    };
    let climb = "import Formal.Temporal\n\nnamespace Climb\n\ninductive Action where\n  | up\n\nstructure State where\n  height : Nat\n\ndef max : Nat := 5000\n\ndef depth : Nat := 5100\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .up => ⟨min (s.height + 1) max⟩\n\ndef the_top_comes : Prop :=\n  Temporal.leadsTo init step (Temporal.fair Action.up) (fun s => s.height < max) (fun s => s.height = max)\n\nend Climb\n";
    let (refuted, bounded) = liveness_answers(&runner, "Climb", climb);
    assert_eq!(refuted, Vec::<(String, Vec<String>)>::new());
    assert_eq!(bounded, ["Climb.the_top_comes"]);
}

#[test]
fn a_liveness_property_whose_fair_action_the_samples_leave_out_is_not_bounded() {
    let Some(runner) = runner() else {
        return;
    };
    let add = "import Formal.Temporal\n\nnamespace Add\n\ninductive Action where\n  | add (n : Nat)\n  | reset\n\nstructure State where\n  count : Nat\n\ndef Action.samples : List Action := [Action.reset]\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .add n => ⟨min (s.count + n) 3⟩\n  | .reset => ⟨0⟩\n\ndef two_comes : Prop :=\n  Temporal.eventually init step (Temporal.fair (Action.add 1)) (fun s => s.count = 2)\n\nend Add\n";
    let (_, bounded) = liveness_answers(&runner, "Add", add);
    assert_eq!(bounded, Vec::<String>::new());
}

#[test]
fn a_lasso_is_reached_through_other_states_and_takes_every_fair_action_beside_an_invariant() {
    let Some(runner) = runner() else {
        return;
    };
    let mix = "import Formal.Temporal\n\nnamespace Mix\n\ninductive Action where\n  | down\n  | bounce\n\nstructure State where\n  n : Nat\n\ndef init : State := ⟨5⟩\n\ndef step (s : State) : Action → State\n  | .down => ⟨s.n - 1⟩\n  | .bounce => ⟨if s.n = 2 then 3 else s.n - 1⟩\n\ndef at_most_five (s : State) : Prop := s.n ≤ 5\n\ndef a_fair_bounce_empties_it : Prop :=\n  Temporal.leadsTo init step (Temporal.fair Action.bounce) (fun s => s.n = 5) (fun s => s.n = 0)\n\ndef fair_down_and_bounce_empty_it : Prop :=\n  Temporal.eventually init step (fun run => Temporal.fair Action.down run ∧ Temporal.fair Action.bounce run)\n    (fun s => s.n = 0)\n\nend Mix\n";
    let (refuted, bounded) = liveness_answers(&runner, "Mix", mix);
    assert_eq!(
        refuted,
        [
            (
                "Mix.a_fair_bounce_empties_it".to_string(),
                vec![
                    "actions := [Mix.Action.down, Mix.Action.down]".to_string(),
                    "then forever := [Mix.Action.bounce, Mix.Action.bounce]".to_string()
                ]
            ),
            (
                "Mix.fair_down_and_bounce_empty_it".to_string(),
                vec![
                    "actions := [Mix.Action.down, Mix.Action.down]".to_string(),
                    "then forever := [Mix.Action.down, Mix.Action.bounce]".to_string()
                ]
            ),
        ]
    );
    assert_eq!(bounded, ["Mix.at_most_five.always"]);
}

#[test]
fn a_long_run_on_which_a_thread_waits_for_good_has_a_proof() {
    let Some(runner) = runner() else { return };
    let table = Table::shipped().expect("the shipped table is valid");
    let checker = Checker::new(&runner, table);
    let limit = Duration::from_mins(1);
    for machine in ["BurnsLynch", "Dijkstra", "LamportOneBit"] {
        let spec = load(&repository().join(format!("bench/held_out/{machine}.lean")));
        let id = format!("{machine}.served");
        let file = spec.helping(&id).expect("a file for the search");
        let helped = checker.helped(&file, &id, limit).found.expect("an answer");
        let stuck = helped.stuck.expect("a run");
        let file = spec.unserved(&id, &stuck).expect("a file for the proof");
        assert!(checker.unserved(&file, limit).found, "{machine}: {file}");
    }
}

#[test]
fn a_stated_measure_that_a_step_breaks_comes_back_with_the_step() {
    let Some(runner) = runner() else { return };
    let table = Table::shipped().expect("the shipped table is valid");
    let checker = Checker::new(&runner, table);
    let ticket = std::fs::read_to_string(repository().join("bench/protocols/Ticket.lean"))
        .expect("the spec");
    let answer = |stated: &str| {
        let dir = tempfile::tempdir().expect("a folder");
        let path = dir.path().join("Ticket.lean");
        let text = ticket.replace("end Ticket", &format!("{stated}\nend Ticket"));
        std::fs::write(&path, text).expect("a file");
        let spec = load(&path);
        let id = "Ticket.non_starvation";
        let file = spec.helping(id).expect("a file for the search");
        let found = checker.helped(&file, id, Duration::from_mins(1)).found;
        found.unwrap_or_else(|| panic!("no answer: {file}"))
    };
    let queue = "def non_starvation.measure (t : Thread) (s : State) : Nat := s.m t - s.service\n";
    let helper = "def non_starvation.helper (_ : Thread) (s : State) (u : Thread) : Prop :=\n  \
        s.m u = s.service ∧ s.pc u ≠ .idle\n\
        instance : Decidable (non_starvation.helper t s u) := by\n  \
        unfold non_starvation.helper; infer_instance\n";
    let phase = "def non_starvation.measure (t : Thread) (s : State) : Nat × Nat :=\n  \
        (s.m t - s.service, if ∃ u, u < s.n ∧ s.pc u = .critical then 0 else 1)\n";
    let broken = |stated: &str| {
        let breaks = answer(stated).breaks.expect("a step");
        (breaks.condition, breaks.action, breaks.before, breaks.after)
    };
    let enter = Some("Ticket.Action.enter 0".to_string());
    assert_eq!(
        broken(&format!("{queue}{helper}")),
        ("the measure stays".to_string(), enter, vec![1], vec![1])
    );
    let take = Some("Ticket.Action.take 1".to_string());
    assert_eq!(
        broken(phase),
        (
            "the measure stays".to_string(),
            take,
            vec![0, 1],
            vec![0, 1]
        )
    );
    let right = answer(&format!("{phase}{helper}"));
    assert_eq!(right.breaks, None);
    let parts: Vec<&str> = right.found[0]
        .measure
        .iter()
        .map(|part| part.text.as_str())
        .collect();
    let measure = "(Ticket.non_starvation.measure t s)";
    assert_eq!(parts, [format!("{measure}.1"), format!("{measure}.2")]);
    assert_eq!(
        right.found[0].helper,
        ["Ticket.non_starvation.helper t s u"]
    );
}

#[test]
fn a_session_says_why_a_stated_measure_proves_nothing() {
    let Some(runner) = runner() else { return };
    let table = Table::shipped().expect("the shipped table is valid");
    let checker = Checker::new(&runner, table);
    let machine = repository().join("tests/fixtures/machines/WorkOnce.lean");
    let machine = std::fs::read_to_string(machine).expect("the spec");
    let id = "WorkOnce.finishes".to_string();
    let stops = |from: &str, to: &str| {
        assert!(machine.contains(from), "{from}");
        let dir = tempfile::tempdir().expect("a folder");
        let path = dir.path().join("WorkOnce.lean");
        std::fs::write(&path, machine.replace(from, to)).expect("a file");
        let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
            Some("Lean".to_string())
        });
        let session = Sessions::default()
            .open_spec(&runner, &cache, load(&path))
            .expect("Lean accepts the spec");
        let mut session = session.lock().expect("a fresh session");
        session.prove(&checker, &cache, std::slice::from_ref(&id));
        assert_eq!(
            session.verified.contains_key(&id),
            session.measures.is_empty()
        );
        let stops: Vec<_> = session
            .measures
            .iter()
            .map(|measure| measure.stop.clone())
            .collect();
        assert!(session.measures.iter().all(|measure| measure.id == id));
        stops
    };
    let measure = "def finishes.measure";
    assert_eq!(stops(measure, &format!("noncomputable {measure}")), []);
    let number = "(s : State) : Nat :=
  Temporal.total (fun u => left (s.pc u)) s.n";
    let integer = "(s : State) : Int :=
  Temporal.total (fun u => left (s.pc u)) s.n";
    assert_eq!(stops(number, integer), [MeasureStop::Unanswered]);
    let broken = stops("| .working => 1", "| .working => 2");
    let [MeasureStop::Breaks(breaks)] = broken.as_slice() else {
        panic!("a step: {broken:?}")
    };
    assert_eq!(breaks.condition, "the measure stays");
    assert_eq!(breaks.action.as_deref(), Some("WorkOnce.Action.begin 0"));
}

#[test]
fn a_measure_that_no_search_can_read_hides_no_refutation() {
    let Some(runner) = runner() else { return };
    let table = Table::shipped().expect("the shipped table is valid");
    let checker = Checker::new(&runner, table);
    let machine = repository().join("tests/fixtures/machines/MutexRingStuck.lean");
    let machine = fs::read_to_string(machine).expect("the spec");
    let end = "end MutexRingStuck";
    let stated = "def served.measure (_ : Nat) (s : State) : Int := s.n\n\n";
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("MutexRingStuck.lean");
    fs::write(&path, machine.replace(end, &format!("{stated}{end}"))).expect("written");
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let session = Sessions::default()
        .open_spec(&runner, &cache, load(&path))
        .expect("Lean accepts the spec");
    let mut session = session.lock().expect("a fresh session");
    let id = "MutexRingStuck.served".to_string();
    session.prove(&checker, &cache, std::slice::from_ref(&id));
    let refuted: Vec<&String> = session.refuted.iter().map(|found| &found.id).collect();
    assert_eq!(refuted, [&id]);
    let stops: Vec<_> = session
        .measures
        .iter()
        .map(|measure| &measure.stop)
        .collect();
    assert_eq!(stops, [&MeasureStop::Unanswered]);
}

#[test]
fn a_step_past_the_limit_of_the_search_still_breaks_a_measure() {
    let Some(runner) = runner() else { return };
    let table = Table::shipped().expect("the shipped table is valid");
    let checker = Checker::new(&runner, table);
    let machine = repository().join("tests/fixtures/machines/WorkQueue.lean");
    let mut machine = fs::read_to_string(machine).expect("the spec");
    for (from, to) in [
        (
            "  queue : List Nat\n",
            "  queue : List Nat\n  count : Nat\n",
        ),
        ("[7, 8]⟩", "[], 0⟩"),
        (
            ".take i _ tools =>\n    if i < s.n ∧ s.queue ≠ []",
            ".take i k tools =>\n    if i < s.n ∧ s.count < 6",
        ),
        (
            "queue := s.queue.tail",
            "queue := k :: s.queue, count := s.count + 1",
        ),
        ("s.queue = []", "s.count = 6"),
        ("| .done => 0", "| .done => 2"),
        ("+ s.queue.length", "+ (6 - s.count)"),
    ] {
        assert!(machine.contains(from), "{from}");
        machine = machine.replace(from, to);
    }
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("WorkQueue.lean");
    fs::write(&path, machine).expect("written");
    let id = "WorkQueue.finishes";
    let file = load(&path).helping(id).expect("a file for the search");
    let answer = checker.helped(&file, id, Duration::from_mins(1));
    let helped = answer.found.expect("an answer");
    let breaks = helped.breaks.expect("a step");
    assert_eq!(breaks.condition, "the measure rises");
    assert!(!helped.whole);
}

#[test]
fn a_phase_that_only_a_longer_list_opens_belongs_to_the_wait() {
    let Some(runner) = runner() else { return };
    let table = Table::shipped().expect("the shipped table is valid");
    let checker = Checker::new(&runner, table);
    let machine = repository().join("tests/fixtures/machines/WorkQueue.lean");
    let mut machine = fs::read_to_string(machine).expect("the spec");
    let begin = "  | .begin i =>
    if i < s.n ∧ s.pc i = .ready ∧ s.queue.length = 4 then
      { s with pc := fun u => if u = i then .working else s.pc u }
    else s
  | .finish i =>";
    for (from, to) in [
        ("  | ready\n", "  | ready\n  | working\n"),
        (
            "  | finish (i : Nat)",
            "  | begin (i : Nat)\n  | finish (i : Nat)",
        ),
        ("[7, 8]⟩", "[]⟩"),
        (".take i _ tools", ".take i k _"),
        ("s.queue ≠ [] ∧ tools ≠ []", "s.queue.length < 4 ∧ k < 3"),
        ("s.queue.tail", "k :: s.queue"),
        ("s.pc i = .ready ∧ s.queue = []", "s.pc i = .working"),
        ("  | .finish i =>", begin),
        ("∨ a = .finish i", "∨ a = .begin i ∨ a = .finish i"),
        ("  | .ready => 1", "  | .ready => 2\n  | .working => 1"),
        ("+ s.queue.length", "+ (4 - s.queue.length)"),
    ] {
        assert!(machine.contains(from), "{from}");
        machine = machine.replace(from, to);
    }
    let dir = TempDir::new().expect("a temporary directory");
    let path = dir.path().join("WorkQueue.lean");
    fs::write(&path, machine).expect("written");
    let id = "WorkQueue.finishes";
    let file = load(&path).helping(id).expect("a file for the search");
    let answer = checker.helped(&file, id, Duration::from_mins(1));
    let helped = answer.found.expect("an answer");
    assert_eq!(helped.breaks, None);
    assert_eq!(helped.found.len(), 1);
    let waits = helped.waits.expect("a wider wait");
    assert!(waits.contains("working"), "{waits}");
}
