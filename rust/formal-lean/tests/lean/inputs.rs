//! The inputs that `valid` bounds or refuses, and the values that cross from Lean.

use formal_core::lean_spec::{
    read_mutation,
    read_separation,
};

use super::*;

#[test]
fn an_input_that_tells_a_change_apart_joins_the_drawn_ones() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Threshold.lean");
    fs::write(&path, THRESHOLD).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let result = runner.verify(
        &spec.separation(&["Threshold.small"]),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let separated = read_separation("Threshold.small", &printed).expect("Lean printed the search");
    let added: Vec<&serde_json::Value> = separated.added.iter().map(|(input, _)| input).collect();
    assert!(added.contains(&&serde_json::json!(60)), "{added:?}");
    assert!(separated.same.is_empty(), "{:?}", separated.same);
}

#[test]
fn each_way_to_write_a_bound_in_valid_gives_the_inputs_at_it() {
    let Some(runner) = runner() else {
        return;
    };
    for bound in [
        "-9223372036854775808 ≤ n && n ≤ 9223372036854775807",
        "-2 ^ 63 ≤ n && n < 2 ^ 63",
        "Int64.minValue.toInt ≤ n && n ≤ Int64.maxValue.toInt",
        "-limit ≤ n && n < limit",
        "fits n",
        "n < 9223372036854775808 && n > -2 ^ 63 - 1",
    ] {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let path = dir.path().join("Wide.lean");
        fs::write(
            &path,
            format!(
                "namespace Wide\n\ndef limit : Int := 2 ^ 63\n\ndef fits (n : Int) : Bool := -limit ≤ n && n < limit\n\n/-- code: wide.rs same -/\ndef same (n : Int) : Int := n\n\ndef same.inputs : List Int := [3]\n\ndef same.valid (n : Int) : Bool := {bound}\n\ndef same_zero : Prop := same 0 = 0\n\nend Wide\n"
            ),
        )
        .expect("the spec is written");
        let spec =
            LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
        let result = runner.verify(
            &spec.evaluation(&["Wide.same"]),
            Some(Duration::from_mins(2)),
        );
        assert!(result.success, "{bound}: {:?}", result.errors);
        let printed = result.printed();
        let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
        let compared: Vec<_> = spec.compared.iter().collect();
        let inputs =
            &read_evaluation(&compared, &printed).expect("Lean printed the answers")[0].inputs;
        for end in [i64::MIN, i64::MAX] {
            assert!(inputs.contains(&serde_json::json!(end)), "{bound}: {end}");
        }
    }
}

#[test]
fn a_bound_of_valid_draws_no_integer_past_64_bits() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Open.lean");
    fs::write(
        &path,
        "namespace Open\n\n/-- code: open.rs same -/\ndef same (n : Int) : Int := n\n\ndef same.inputs : List Int := [3]\n\ndef same.valid (n : Int) : Bool := n < 18446744073709551616\n\ndef same_zero : Prop := same 0 = 0\n\nend Open\n",
    )
    .expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let result = runner.verify(
        &spec.evaluation(&["Open.same"]),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let compared: Vec<_> = spec.compared.iter().collect();
    let inputs = &read_evaluation(&compared, &printed).expect("Lean printed the answers")[0].inputs;
    assert!(inputs.contains(&serde_json::json!(u64::MAX)), "{inputs:?}");
    assert!(
        inputs.iter().all(|input| input.is_i64() || input.is_u64()),
        "{inputs:?}"
    );
}

#[test]
fn a_valid_with_more_numbers_than_formal_draws_says_how_many_it_left_out() {
    let Some(runner) = runner() else {
        return;
    };
    for (count, characters, left_out) in [(16, 0, 0), (18, 0, 2), (3, 20, 0)] {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let path = dir.path().join("Many.lean");
        let letters = (0..characters).map(|n| format!("'{}' != 'z'", char::from(b'a' + n)));
        let numbers: Vec<String> = letters
            .chain((0..count).map(|n| format!("n != {}", 500 + n)))
            .collect();
        fs::write(
            &path,
            format!(
                "namespace Many\n\n/-- code: many.rs same -/\ndef same (n : Nat) : Nat := n\n\ndef same.inputs : List Nat := [3]\n\ndef same.valid (n : Nat) : Bool := {}\n\ndef same_zero : Prop := same 0 = 0\n\nend Many\n",
                numbers.join(" && ")
            ),
        )
        .expect("the spec is written");
        let spec =
            LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
        let result = runner.verify(
            &spec.evaluation(&["Many.same"]),
            Some(Duration::from_mins(2)),
        );
        assert!(result.success, "{:?}", result.errors);
        let printed = result.printed();
        let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
        let compared: Vec<_> = spec.compared.iter().collect();
        let evaluated = read_evaluation(&compared, &printed).expect("Lean printed the answers");
        assert_eq!(evaluated[0].left_out, left_out, "{count}");
        assert!(
            evaluated[0].inputs.contains(&serde_json::json!(499)),
            "{:?}",
            evaluated[0].inputs
        );
    }
}

#[test]
fn a_float_crosses_from_lean_with_its_exact_value() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Real.lean");
    fs::write(
        &path,
        "namespace Real\n\n/-- code: real.py pick -/\ndef pick (n : Nat) : List Float := if n = 0 then [1e-20] else if n = 1 then [2.0 ^ 69.0, 0.1] else [2.0]\n\ndef pick.inputs : List Nat := [0, 1, 2]\n\ndef pick_zero : Prop := (0 : Nat) = 0\n\nend Real\n",
    )
    .expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let result = runner.verify(
        &spec.evaluation(&["Real.pick"]),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let compared: Vec<_> = spec.compared.iter().collect();
    let evaluated = read_evaluation(&compared, &printed).expect("Lean printed the answers");
    assert_eq!(
        evaluated[0].answers[..3],
        [
            serde_json::json!([1e-20]),
            serde_json::json!([2f64.powi(69), 0.1]),
            serde_json::json!([2.0])
        ]
    );
}

#[test]
fn floats_are_drawn_between_zero_and_one_and_far_outside() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    fs::write(
        dir.path().join("mix.py"),
        "def part(x):\n    return 1.0 if x < 0.35 else 0.0\n",
    )
    .expect("the code is written");
    let path = dir.path().join("Mix.lean");
    fs::write(
        &path,
        "namespace Mix\n\n/-- code: mix.py mix -/\ndef mix (x : Float × List Float) : Float := x.1\n\ndef mix.inputs : List (Float × List Float) := []\n\n/-- code: mix.py far -/\ndef far (x : Float) : Float := x\n\ndef far.valid (x : Float) : Bool := x.abs < 1e300\n\ndef far.inputs : List Float := []\n\n/-- code: mix.py part -/\ndef part (x : Float) : Float := x\n\ndef part.valid (x : Float) : Bool := 0 ≤ x && x ≤ 1\n\ndef part.inputs : List Float := []\n\ndef mix_zero : Prop := (0 : Nat) = 0\n\nend Mix\n",
    )
    .expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let result = runner.verify(
        &spec.evaluation(&["Mix.mix", "Mix.far", "Mix.part"]),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let compared: Vec<_> = spec.compared.iter().collect();
    let evaluated = read_evaluation(&compared, &printed).expect("Lean printed the answers");
    let drawn = |at: usize| -> Vec<f64> {
        evaluated[at]
            .answers
            .iter()
            .map(|answer| answer.as_f64().expect("each drawn float is a number"))
            .collect()
    };
    let mixed = drawn(0);
    assert!(mixed.iter().any(|x| *x != 0.0 && x.abs() < 1e-12));
    assert!(mixed.iter().all(|x| x.abs() < 1e3));
    assert!(drawn(1).iter().any(|x| *x > 1e12) && drawn(1).iter().any(|x| *x < -1e12));
    assert!(mixed.iter().any(|x| *x < 0.0));
    assert!(evaluated[0].inputs.iter().any(|input| {
        input[1]
            .as_array()
            .is_some_and(|list| list.len() > 1 && list.iter().all(serde_json::Value::is_f64))
    }));
    let part = drawn(2);
    for seed in [0.35_f64.next_down(), 0.35, 0.35_f64.next_up()] {
        assert!(part.contains(&seed), "{seed}");
    }
    assert!(part.iter().filter(|x| 0.0 < **x && **x < 1.0).count() > 20);
    assert!(part.iter().all(|x| (0.0..=1.0).contains(x)));
}

#[test]
fn the_inputs_that_valid_refuses_are_counted_with_a_constant_of_the_code() {
    let Some(runner) = runner() else {
        return;
    };
    let evaluated = evaluated_of(
        &runner,
        "namespace V\n\n/-- code: m.rs double -/\ndef double (n : Int) : Int := 2 * n\n\ndef double.valid (n : Int) : Prop := 0 ≤ n ∧ n ≤ 10\n\ninstance (n : Int) : Decidable (double.valid n) := by unfold double.valid; infer_instance\n\ndef double.inputs : List Int := [1]\n\nstructure P where\n  name : String\n  size : Nat\n\n/-- code: m.rs held -/\ndef held (p : P) : Nat := p.size\n\ndef held.valid (p : P) : Bool := p.size < 3\n\ndef held.inputs : List P := []\n\n/-- code: m.rs every -/\ndef every (n : Int) : Int := n\n\ndef every.valid (n : Int) : Bool := n = n\n\ndef every.inputs : List Int := []\n\n/-- code: m.rs free -/\ndef free (n : Int) : Int := n\n\ndef free.inputs : List Int := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend V\n",
        "fn double(n: i64) -> i64 { if n == 500 { 0 } else { 2 * n } }\nfn held(p: P) -> u64 { if p.size == 90 { 70 } else { p.size } }\nfn every(n: i64) -> i64 { n }\nfn free(n: i64) -> i64 { n }\n",
    );
    let [double, held, every, free] = &evaluated[..] else {
        panic!("four functions are evaluated");
    };
    let refused = double.refused.as_ref().expect("double refuses some");
    assert_eq!(refused.example, 500);
    assert!(refused.count > 0 && refused.count < refused.drawn);
    assert_eq!(refused.drawn - refused.count, double.inputs.len());
    let refused = held.refused.as_ref().expect("held refuses some");
    assert_eq!(refused.example["size"], 90);
    assert_eq!(every.refused, None);
    assert_eq!(free.refused, None);
}

#[test]
fn a_refused_example_holds_each_kind_of_constant_and_few_empty_parts() {
    let Some(runner) = runner() else {
        return;
    };
    let evaluated = evaluated_of(
        &runner,
        "namespace V\n\n/-- code: m.rs neg -/\ndef neg (_ : Int) : Int := 0\n\ndef neg.valid (n : Int) : Bool := 0 ≤ n\n\ndef neg.inputs : List (Int) := []\n\n/-- code: m.rs word -/\ndef word (_ : String) : Int := 0\n\ndef word.valid (n : String) : Bool := n.length < 3 && n != \"\"\n\ndef word.inputs : List (String) := []\n\n/-- code: m.rs part -/\ndef part (_ : Float) : Int := 0\n\ndef part.valid (n : Float) : Bool := n < 3.0\n\ndef part.inputs : List (Float) := []\n\n/-- code: m.rs wide -/\ndef wide (_ : UInt64) : Int := 0\n\ndef wide.valid (n : UInt64) : Bool := n < 10\n\ndef wide.inputs : List (UInt64) := []\n\n/-- code: m.rs pair -/\ndef pair (_ : Int × Int) : Int := 0\n\ndef pair.valid (n : Int × Int) : Bool := n.1 < 10 && n.2 != 0\n\ndef pair.inputs : List (Int × Int) := []\n\n/-- code: m.rs bare -/\ndef bare (_ : Int × Int) : Int := 0\n\ndef bare.valid (n : Int × Int) : Bool := n.2 != 0 && n.1 < 1\n\ndef bare.inputs : List (Int × Int) := []\n\n/-- code: m.rs scale -/\ndef scale (_ : Float) : Int := 0\n\ndef scale.valid (n : Float) : Bool := n < 50.0\n\ndef scale.inputs : List Float := []\n\n/-- code: m.rs both -/\ndef both (_ : Float × Float) : Int := 0\n\ndef both.valid (n : Float × Float) : Bool := n.2 != 0 && n.1 < 1\n\ndef both.inputs : List (Float × Float) := []\n\n/-- code: m.rs unit -/\ndef unit (_ : Int) : Int := 0\n\ndef unit.valid (n : Int) : Bool := n ≤ 0\n\ndef unit.inputs : List Int := [7]\n\n/-- code: m.rs digit -/\ndef digit (_ : Char) : Int := 0\n\ndef digit.valid (c : Char) : Bool := '0' ≤ c && c ≤ '9'\n\ndef digit.inputs : List Char := ['0', 'x']\n\nstructure Fee where\n  f0 : Int\n  f1 : Int\n  f2 : Int\n  f3 : Int\n  f4 : Int\n  f5 : Int\n  f6 : Int\n  f7 : Int\n  f8 : Int\n  f9 : Int\n  f10 : Int\n  f11 : Int\n  f12 : Int\n  f13 : Int\n  status : String\n\n/-- code: m.rs fee -/\ndef fee (_ : Fee) : Int := 0\n\ndef fee.valid (x : Fee) : Bool := 0 < x.f0 && x.f0 < 50 && x.f1 < 81 && x.f2 < 112 && x.f3 < 143 && x.f4 < 174 && x.f5 < 205 && x.f6 < 236 && x.f7 < 267 && x.f8 < 298 && x.f9 < 329 && x.f10 < 360 && x.f11 < 391 && x.f12 < 422 && x.f13 < 453 && x.status.length ≤ 2\n\ndef fee.inputs : List Fee := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend V\n",
        "fn neg(n: i64) -> i64 { if n == -500 { 1 } else { 0 } }\nfn word(n: &str) -> i64 { if n == \"admin\" { 1 } else { 0 } }\nfn part(n: f64) -> i64 { if n == 7.25 { 1.0 } else { 0.0 } }\nfn wide(n: u64) -> i64 { if n == 500 { 1 } else { 0 } }\nfn pair(n: (i64, i64)) -> i64 { if n.0 == 500 { 1 } else { 0 } }\nfn bare(n: (i64, i64)) -> i64 { n.0 }\nfn scale(n: f64) -> i64 { if n > 100 { 1 } else { 0 } }\nfn both(n: (f64, f64)) -> i64 { n.0 }\nfn digit(n: char) -> i64 { 0 }\nfn fee(n: Fee) -> i64 { if n.status == \"express\" { 1 } else { 0 } }\nfn unit(n: i64) -> i64 { if n == 1 { 1 } else { 0 } }\n",
    );
    let examples: Vec<&serde_json::Value> = evaluated
        .iter()
        .map(|evaluated| {
            &evaluated
                .refused
                .as_ref()
                .expect("some are refused")
                .example
        })
        .collect();
    let wanted = [
        serde_json::json!(-500),
        serde_json::json!("admin"),
        serde_json::json!(7.25),
        serde_json::json!("500"),
        serde_json::json!([500, 1]),
    ];
    for (example, wanted) in examples.iter().zip(&wanted) {
        assert_eq!(*example, wanted, "{examples:?}");
    }
    for pair in [5, 7] {
        let parts = examples[pair].as_array().expect("a pair");
        assert!(
            parts.iter().all(|part| part.as_f64() != Some(0.0)),
            "{examples:?}"
        );
    }
    assert_eq!(examples[6].as_f64(), Some(100.0), "{examples:?}");
    assert_eq!(*examples[8], 1, "{examples:?}");
    assert_eq!(*examples[9], "x", "{examples:?}");
    assert_eq!(examples[10]["status"], "express", "{examples:?}");
}

#[test]
fn a_type_lean_derives_no_json_for_is_refused_by_name() {
    let Some(runner) = runner() else {
        return;
    };
    for field in ["go : Nat → Nat", "n : Nat\n  small : n < 5"] {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let path = dir.path().join("H.lean");
        fs::write(
            &path,
            format!("namespace H\n\nstructure Small where\n  {field}\n\n/-- code: h.rs f -/\ndef f (_ : Small) : Nat := 0\n\ndef f.inputs : List Small := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend H\n"),
        )
        .expect("the spec is written");
        let spec =
            LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
        let result = runner.verify(&spec.evaluation(&["H.f"]), Some(Duration::from_mins(1)));
        let said = format!("{:?}", result.errors);
        assert!(!result.success);
        assert!(
            said.contains("formal cannot compare H.f: Lean derives no JSON for H.Small"),
            "{said}"
        );
    }
}

#[test]
fn a_function_on_the_types_of_the_spec_gets_inputs() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Own.lean");
    fs::write(
        &path,
        "namespace Own\n\ninductive Shape where\n  | dot\n  | box (w h : Int)\n  | tag : Nat → Shape\n  deriving Repr\n\nstructure Point where\n  x : Int\n  shape : Shape\n\ninductive Tree where\n  | leaf\n  | node (l : Tree) (n : Nat) (r : Tree)\n\nstructure Made where\n  f : Nat → Nat\n\n/-- code: own.py near -/\ndef near (p : Point × List Point) : Int := p.1.x\n\ndef near.valid (p : Point × List Point) : Bool := p.1.x < 2 ^ 40\n\ndef near.inputs : List (Point × List Point) := [(⟨7, .tag 3⟩, [])]\n\n/-- code: own.py grow -/\ndef grow (n : Nat) : Tree := .node .leaf n .leaf\n\ndef grow.inputs : List Nat := [4]\n\n/-- code: own.py size -/\ndef size : Tree → Nat\n  | .leaf => 0\n  | .node l _ r => size l + 1 + size r\n\ndef size.inputs : List Tree := []\n\ndef made (m : Made) : Nat := m.f 0\n\ndef near_zero : Prop := (0 : Nat) = 0\n\nend Own\n",
    )
    .expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let functions = ["Own.near", "Own.grow", "Own.size"];
    let result = runner.verify(&spec.evaluation(&functions), Some(Duration::from_mins(2)));
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let compared: Vec<_> = spec.compared.iter().collect();
    let evaluated = read_evaluation(&compared, &printed).expect("Lean printed the answers");
    let [near, grow, size] = &evaluated[..] else {
        panic!("three functions are evaluated");
    };
    assert_eq!(
        near.inputs[0],
        serde_json::json!([{ "x": 7, "shape": { "tag": 3 } }, []])
    );
    let shapes: Vec<&serde_json::Value> =
        near.inputs.iter().map(|input| &input[0]["shape"]).collect();
    assert!(shapes.contains(&&serde_json::json!("dot")));
    assert!(shapes.contains(&&serde_json::json!({ "box": { "w": 0, "h": 1 } })));
    assert!(near.answers.contains(&serde_json::json!((1_i64 << 40) - 1)));
    assert!(
        near.inputs
            .iter()
            .any(|input| { input[1].as_array().is_some_and(|points| points.len() > 1) })
    );
    assert_eq!(
        grow.answers[0],
        serde_json::json!({ "node": { "l": "leaf", "n": 4, "r": "leaf" } })
    );
    assert!(size.answers.iter().any(|size| size.as_u64() > Some(3)));
    let result = runner.verify(&spec.separation(&functions), Some(Duration::from_secs(30)));
    assert!(result.success, "{:?}", result.errors);
}

#[test]
fn a_function_on_a_list_of_steps_is_told_that_drawn_lists_can_miss_an_order() {
    let Some(runner) = runner() else {
        return;
    };
    let on_steps = [
        "List Edit",
        "Log",
        "Log × Bool",
        "Array Edit",
        "List (Nat × Edit)",
        "List Stamped",
        "Input",
        "Option (Pair Input)",
        "Pair (Pair (List Edit))",
        "Pair (List (Pair Edit))",
    ];
    let plain = [
        "Edit",
        "List Only",
        "List Bool",
        "List (Option Int)",
        "Row",
        "Chain",
        "Edit × List Int",
    ];
    let types = "namespace Steps\n\n\
         inductive Edit where\n  | add (n : Nat)\n  | clear\n\n\
         inductive Only where\n  | one (n : Nat)\n\n\
         inductive Chain where\n  | done\n  | more (rest : List Chain)\n\n\
         abbrev Log := List Edit\n\n\
         structure Stamped where\n  time : Nat\n  edit : Edit\n\n\
         structure Input where\n  start : Nat\n  log : List Edit\n\n\
         structure Pair (α : Type) where\n  left : α\n  right : α\n\n\
         structure Row where\n  cells : List Nat\n  last : Edit\n\n\
         def zero : Prop := 0 = 0\n\n";
    let functions: Vec<String> = (0..on_steps.len() + plain.len())
        .map(|at| format!("Steps.f{at}"))
        .collect();
    let compared: Vec<String> = on_steps
        .iter()
        .chain(&plain)
        .enumerate()
        .map(|(at, input)| {
            format!(
                "/-- code: steps.rs f{at} -/\ndef f{at} (_ : {input}) : List Edit := []\n\n\
                 def f{at}.inputs : List ({input}) := []\n\n"
            )
        })
        .collect();
    let source = format!("{types}{}end Steps\n", compared.concat());
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Steps.lean");
    fs::write(&path, source).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    assert_eq!(spec.mutable(), functions);
    let result = runner.verify(
        &spec.mutation(&spec.mutable()),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let told: Vec<(String, String)> = read_mutation(&printed)
        .lints
        .into_iter()
        .map(|lint| (lint.subject, lint.said))
        .collect();
    let expected: Vec<(String, String)> = functions[..on_steps.len()]
        .iter()
        .map(|function| {
            (
                function.clone(),
                "the inputs hold a list of Edit: drawn lists can miss a fault that needs one \
                 order of steps (`formal guide machines`)"
                    .to_string(),
            )
        })
        .collect();
    assert_eq!(told, expected);
}
