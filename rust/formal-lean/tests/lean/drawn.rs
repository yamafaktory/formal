//! The constants of the code in the inputs that formal draws.

use std::collections::HashSet;

use super::*;

#[test]
fn a_constant_of_the_code_and_its_neighbours_join_the_drawn_inputs() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    fs::write(
        dir.path().join("small.py"),
        "def small(n):\n    return n < 60\n",
    )
    .expect("written");
    let path = dir.path().join("Threshold.lean");
    fs::write(&path, THRESHOLD).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let result = runner.verify(
        &spec.evaluation(&["Threshold.small"]),
        Some(Duration::from_mins(2)),
    );
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    let compared: Vec<_> = spec.compared.iter().collect();
    let evaluated = read_evaluation(&compared, &printed).expect("Lean printed the answers");
    for near in [59, 60, 61] {
        assert!(
            evaluated[0].inputs.contains(&serde_json::json!(near)),
            "{near}"
        );
    }
}

#[test]
fn each_recorded_input_is_still_drawn() {
    let Some(runner) = runner() else {
        return;
    };
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/drawn");
    let mut drawn = Vec::new();
    for evaluated in evaluated_at(&runner, &fixture.join("Drawn.lean")) {
        assert_eq!(evaluated.unseeded, Vec::<String>::new());
        for input in &evaluated.inputs {
            drawn.push(format!("{} {input}", evaluated.function));
        }
    }
    let recorded = fixture.join("inputs.txt");
    if std::env::var_os("FORMAL_RECORD_DRAWN").is_some() {
        fs::write(&recorded, drawn.join("\n") + "\n").expect("the inputs are recorded");
    }
    let recorded = fs::read_to_string(recorded).expect("the recorded inputs are readable");
    let drawn: HashSet<&str> = drawn.iter().map(String::as_str).collect();
    let lost: Vec<&str> = recorded
        .lines()
        .filter(|line| !drawn.contains(line))
        .collect();
    assert_ne!(recorded, "");
    assert!(
        lost.is_empty(),
        "formal no longer draws {} recorded inputs, such as {:#?}",
        lost.len(),
        &lost[..lost.len().min(10)]
    );
}

#[test]
fn a_structure_reaches_the_bounds_that_need_another_field_and_stays_small() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace S\n\nstructure Req where\n  index : Int\n  size : Int\n\nstructure Wide where\n  a : Int\n  b : Int\n  c : Int\n  d : Int\n\n/-- code: m.rs req -/\ndef req (r : Req) : Int := r.index % r.size\n\ndef req.valid (r : Req) : Bool := 0 < r.size && r.size < 100 && -2 ^ 63 ≤ r.index && r.index < 2 ^ 63\n\ndef req.inputs : List Req := []\n\n/-- code: m.rs wide -/\ndef wide (w : Wide × Wide × Wide) : Int := w.1.a\n\ndef wide.inputs : List (Wide × Wide × Wide) := []\n\n/-- code: m.rs far -/\ndef far (n : Nat) : Nat := n\n\ndef far.valid (n : Nat) : Bool := n < 2 ^ 128\n\ndef far.inputs : List Nat := []\n\n/-- code: m.rs near -/\ndef near (n : Nat) : Nat := n\n\ndef near.valid (n : Nat) : Bool := n < 2 ^ 128\n\ndef near.inputs : List Nat := []\n\n/-- code: m.rs ticks -/\ndef ticks (n : Nat) : Nat := n\n\ndef ticks.valid (n : Nat) : Bool := n < 2 ^ 128\n\ndef ticks.inputs : List Nat := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend S\n",
        "fn req(i: i64) -> i64 { i }\nfn wide(a: i64) -> i64 { a + 11 + 222 + 3333 + 44444 + 555555 }\nfn far(n: u128) -> u128 { n }\nfn near(n: u64) -> u64 { n }\nfn ticks(n: Ticks) -> Ticks { n }\n",
    );
    let [req, wide, far, near, ticks] = &inputs[..] else {
        panic!("five functions are evaluated");
    };
    assert!(req.iter().any(|r| r["index"] == i64::MIN));
    assert!(req.iter().any(|r| r["index"] == i64::MAX));
    assert!(wide.len() < 2500, "{}", wide.len());
    for part in 0..3 {
        let part = |w: &serde_json::Value| match part {
            0 => w[0].clone(),
            1 => w[1][0].clone(),
            _ => w[1][1].clone(),
        };
        for field in ["a", "b", "c", "d"] {
            assert!(wide.iter().any(|w| part(w)[field] == 555_555), "{field}");
        }
    }
    let largest: serde_json::Value =
        serde_json::from_str(&u128::MAX.to_string()).expect("a number");
    assert!(far.contains(&largest));
    assert!(near.iter().chain(ticks).all(|n| n.as_u64().is_some()));
}

#[test]
fn a_float_constant_is_drawn_below_zero_and_in_the_width_of_the_code() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace F\n\n/-- code: m.rs small -/\ndef small (x : Float) : Bool := x < -0.35\n\ndef small.inputs : List Float := []\n\n/-- code: m.rs full -/\ndef full (x : Float) : Bool := x < -0.35\n\ndef full.inputs : List Float := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend F\n",
        "fn small(x: f32) -> bool { x < -0.35 }\nfn full(x: f64) -> bool { x < -0.35 }\n",
    );
    let [small, full] = &inputs[..] else {
        panic!("two functions are evaluated");
    };
    let floats = |inputs: &[serde_json::Value]| -> Vec<f64> {
        inputs
            .iter()
            .map(|x| x.as_f64().expect("a float"))
            .collect()
    };
    for x in [0.35_f32.next_down(), 0.35, 0.35_f32.next_up()] {
        assert!(floats(small).contains(&f64::from(-x)), "{x}");
    }
    assert!(
        floats(small)
            .iter()
            .all(|x| x.to_bits().trailing_zeros() >= 29)
    );
    for x in [0.35_f64.next_down(), 0.35, 0.35_f64.next_up()] {
        assert!(floats(full).contains(&-x), "{x}");
    }
}

#[test]
fn each_constant_reaches_each_position_of_a_wide_input() {
    let Some(runner) = runner() else {
        return;
    };
    let constants: Vec<i64> = (1..=15).map(|n| n * 110).collect();
    let sum: Vec<String> = constants.iter().map(ToString::to_string).collect();
    let sum = sum.join(" + ");
    let inputs = inputs_of(
        &runner,
        "namespace W\n\nstructure P where\n  x : Int\n  y : Int\n  z : Int\n\nstructure D where\n  a : P\n  b : P\n  c : P\n\ninductive K where\n  | a (x y : Int)\n  | b (x y : Int)\n  | c (x y : Int)\n  | d (x y : Int)\n  | e (x y : Int)\n  | f (x y : Int)\n  | g (x y : Int)\n\n/-- code: m.rs five -/\ndef five (t : Int × Int × Int × Int × Int) : Int := t.1\n\ndef five.inputs : List (Int × Int × Int × Int × Int) := []\n\n/-- code: m.rs deep -/\ndef deep (d : D) : Int := d.a.x\n\ndef deep.inputs : List D := []\n\n/-- code: m.rs kind -/\ndef kind (k : K) : Int := match k with | .a x _ => x | _ => 0\n\ndef kind.inputs : List K := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend W\n",
        &format!(
            "fn five(a: i64) -> i64 {{ a + {sum} }}\nfn deep(a: i64) -> i64 {{ a + {sum} }}\nfn kind(a: i64) -> i64 {{ a + {sum} }}\n"
        ),
    );
    let [five, deep, kind] = &inputs[..] else {
        panic!("three functions are evaluated");
    };
    for inputs in &inputs {
        assert!(inputs.len() < 5000, "{}", inputs.len());
    }
    for constant in constants {
        let after = constant + 1;
        for at in ["/0", "/1/0", "/1/1/0", "/1/1/1/0", "/1/1/1/1"] {
            assert!(
                five.iter()
                    .any(|t| *t.pointer(at).expect("a position") == after),
                "{at} {after}"
            );
        }
        for part in ["a", "b", "c"] {
            for field in ["x", "y", "z"] {
                assert!(
                    deep.iter().any(|d| d[part][field] == after),
                    "{part}.{field} {after}"
                );
            }
        }
        for constructor in ["a", "b", "c", "d", "e", "f", "g"] {
            for field in ["x", "y"] {
                assert!(
                    kind.iter().any(|k| k[constructor][field] == after),
                    "{constructor} {field} {after}"
                );
            }
        }
    }
}

#[test]
fn a_constant_meets_a_neighbour_whose_fields_are_not_the_default() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace N\n\nstructure Range where\n  start : Int\n  step : Int\n\nstructure Req where\n  r : Range\n  x : Int\n\n/-- code: m.rs f -/\ndef f (q : Req) : Bool := q.x < 7000\n\ndef f.valid (q : Req) : Bool := q.r.step != 0 && q.r.start != 0\n\ndef f.inputs : List Req := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend N\n",
        "fn f(x: i64) -> bool { x < 7000 }\n",
    );
    assert!(inputs[0].iter().any(|q| q["x"] == 7000), "{:?}", inputs[0]);
}

#[test]
fn many_constructors_leave_room_for_a_constant_next_to_a_neighbour() {
    let Some(runner) = runner() else {
        return;
    };
    let constructors: Vec<String> = (1..=21).map(|k| format!("  | c{k} (x y : Int)")).collect();
    let constructors = constructors.join("\n");
    let sum: Vec<String> = (1..=16).map(|k| (k * 1100).to_string()).collect();
    let sum = sum.join(" + ");
    let inputs = inputs_of(
        &runner,
        &format!(
            "namespace C\n\ninductive K where\n{constructors}\n\n/-- code: m.rs f -/\ndef f (k : K) : Int := match k with | .c1 x _ => x | _ => 0\n\ndef f.inputs : List K := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend C\n"
        ),
        &format!("fn f(a: i64) -> i64 {{ a + {sum} }}\n"),
    );
    for k in 1..=21 {
        let name = format!("c{k}");
        assert!(
            inputs[0]
                .iter()
                .any(|i| i[&name]["x"] == 1100 && i[&name]["y"] == 1),
            "{name}"
        );
        assert!(
            inputs[0]
                .iter()
                .any(|i| i[&name]["y"] == 1100 && i[&name]["x"] == 1),
            "{name}"
        );
    }
}

#[test]
fn a_neighbour_has_no_default_part_whatever_the_types_of_its_fields() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace A\n\nstructure Range where\n  start : Int\n  tag : Array Int\n  step : Int\n\nstructure Req where\n  r : Range\n  x : Int\n\n/-- code: m.rs f -/\ndef f (q : Req) : Bool := q.x < 700\n\ndef f.valid (q : Req) : Bool := q.r.start != 0 && q.r.step != 0\n\ndef f.inputs : List Req := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend A\n",
        "fn f(x: i64) -> bool { x < 700 }\n",
    );
    assert!(inputs[0].iter().any(|q| q["x"] == 700));
    let pairs = inputs_of(
        &runner,
        "namespace B\n\n/-- code: m.rs f -/\ndef f (q : (Int × Int) × Int) : Bool := q.2 < 700\n\ndef f.valid (q : (Int × Int) × Int) : Bool := q.1.1 != 0 && q.1.2 != 0\n\ndef f.inputs : List ((Int × Int) × Int) := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend B\n",
        "fn f(x: i64) -> bool { x < 700 }\n",
    );
    assert!(
        pairs[0].iter().any(|q| q[1] == 700 || q[1][1] == 700),
        "{:?}",
        pairs[0]
    );
}

#[test]
fn a_constant_reaches_a_field_of_a_fixed_width_type() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace U\n\n/-- code: m.rs f -/\ndef f (q : UInt64 × Int) : Bool := q.1 != 0\n\ndef f.valid (q : UInt64 × Int) : Bool := q.1 != 0\n\ndef f.inputs : List (UInt64 × Int) := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend U\n",
        "fn f(a: u64, n: i64) -> bool { n == 5000 }\n",
    );
    let has = |at: usize| inputs[0].iter().any(|q| q[at] == 5000 || q[at] == "5000");
    assert!(has(0) && has(1), "{:?}", inputs[0]);
}

fn sign_missing(drawn: &[Vec<i64>], constants: &[i64]) -> Option<String> {
    let width = drawn[0].len();
    constants.iter().find_map(|constant| {
        (0..width).find_map(|at| {
            (0..width).filter(|other| *other != at).find_map(|other| {
                [-1, 0, 1].into_iter().find_map(|sign| {
                    (!drawn
                        .iter()
                        .any(|q| q[at] == *constant && q[other].signum() == sign))
                    .then(|| format!("{constant} at {at} with sign {sign} at {other}"))
                })
            })
        })
    })
}

fn leaves(value: &serde_json::Value) -> Vec<i64> {
    match value {
        serde_json::Value::Array(items) => items.iter().flat_map(leaves).collect(),
        serde_json::Value::Object(fields) => fields.values().flat_map(leaves).collect(),
        other => other.as_i64().into_iter().collect(),
    }
}

#[test]
fn each_constant_meets_each_sign_at_each_other_position() {
    let Some(runner) = runner() else {
        return;
    };
    let constants: Vec<i64> = (1..=16).map(|k| k * 100).collect();
    let shapes = [
        ("Int × Int × Int", 3),
        ("Int × Int × Int × Int", 4),
        ("Int × Int × Int × Int × Int", 5),
        ("(Int × Int) × Int × Int", 4),
        ("T", 3),
        ("S", 5),
        ("Outer", 3),
        ("Box (Box Int) × Int", 4),
        ("Two Int (Int × Int)", 4),
    ];
    let sum: Vec<String> = constants.iter().map(ToString::to_string).collect();
    let mut functions = Vec::new();
    let mut code = Vec::new();
    for (k, (shape, _)) in shapes.iter().enumerate() {
        functions.push(format!("/-- code: m.rs f{k} -/\ndef f{k} (_ : {shape}) : Int := 0\n\ndef f{k}.inputs : List ({shape}) := []\n"));
        code.push(format!(
            "fn f{k}(a: i64) -> i64 {{ a + {} }}\n",
            sum.join(" + ")
        ));
    }
    let inputs = inputs_of(
        &runner,
        &format!(
            "namespace N\n\nstructure T where\n  a : Int\n  b : Int\n  c : Int\n\nstructure P where\n  x : Int\n  y : Int\n\nstructure S where\n  p : P\n  q : Int × Int\n  c : Int\n\nstructure Outer where\n  t : P\n  k : Int\n\nstructure Box (α : Type) where\n  v : α\n  n : Int\n\nstructure Two (α β : Type) where\n  a : α\n  b : β\n  n : Int\n\n{}\ndef one : Prop := (0 : Nat) = 0\n\nend N\n",
            functions.join("\n")
        ),
        &code.concat(),
    );
    for (drawn, (shape, width)) in inputs.iter().zip(shapes) {
        let drawn: Vec<Vec<i64>> = drawn.iter().map(leaves).collect();
        assert_eq!(drawn[0].len(), width, "{shape}");
        assert_eq!(sign_missing(&drawn, &constants), None, "{shape}");
    }
}

#[test]
fn a_constant_meets_a_negative_value_inside_an_option_and_a_list() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace O\n\nstructure R where\n  r : Option Int\n  l : List Int\n  x : Int\n\n/-- code: m.rs f -/\ndef f (_ : R) : Int := 0\n\ndef f.inputs : List R := []\n\n/-- code: m.rs g -/\ndef g (_ : (Int × Int) × Int) : Int := 0\n\ndef g.inputs : List ((Int × Int) × Int) := []\n\nstructure Inner where\n  a : Int\n  b : Int\n\nstructure Outer where\n  t : Inner\n  k : Int\n\n/-- code: m.rs h -/\ndef h (_ : Outer) : Int := 0\n\ndef h.inputs : List Outer := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend O\n",
        "fn f(a: i64) -> i64 { a + 700 }\nfn g(a: i64) -> i64 { a + 700 }\nfn h(a: i64) -> i64 { a + 700 }\n",
    );
    assert!(inputs[0].iter().any(|r| r["x"] == 700 && r["r"] == -1));
    assert!(inputs[0].iter().any(|r| r["x"] == 700 && r["l"][0] == -1));
    assert!(inputs[1].iter().any(|q| {
        let q = leaves(q);
        q[0] == 700 && q[1] == 0 && q[2] < 0
    }));
    assert!(
        inputs[2].iter().any(|o| o["t"]["a"] == 700
            && o["t"]["b"] == 0
            && o["k"].as_i64().is_some_and(|k| k < 0))
    );
}

#[test]
fn a_constant_meets_each_constructor_and_bounds_in_order() {
    let Some(runner) = runner() else {
        return;
    };
    let constants: Vec<i64> = (1..=16).map(|k| k * 100).collect();
    let sum: Vec<String> = constants.iter().map(ToString::to_string).collect();
    let sum = sum.join(" + ");
    let inputs = inputs_of(
        &runner,
        "namespace K\n\ninductive Kind where\n  | a\n  | b\n  | c\n\ninductive Shape where\n  | dot\n  | box (w h : Int)\n  | tag (n : Int)\n\nstructure Q where\n  kind : Kind\n  shape : Shape\n  x : Int\n  r : Option Int\n\nstructure Req where\n  r : Int × Int\n  x : Int\n\nstructure Flat where\n  a : Int\n  b : Int\n  x : Int\n\n/-- code: m.rs f -/\ndef f (_ : Q) : Int := 0\n\ndef f.inputs : List Q := []\n\n/-- code: m.rs g -/\ndef g (_ : Req) : Int := 0\n\ndef g.inputs : List Req := []\n\n/-- code: m.rs h -/\ndef h (_ : Flat) : Int := 0\n\ndef h.inputs : List Flat := []\n\n/-- code: m.rs k -/\ndef k (_ : Int × Int × Int) : Int := 0\n\ndef k.inputs : List (Int × Int × Int) := []\n\ninductive Op where\n  | add\n  | sub\n  | mul\n  | div\n  | mod\n\ninductive Figure where\n  | dot\n  | box (k : Op) (w : Int)\n  | tag (n : Int)\n\nstructure R where\n  s : Figure\n  o : Option Op\n  x : Int\n\n/-- code: m.rs r -/\ndef r (_ : R) : Int := 0\n\ndef r.inputs : List R := []\n\ninductive Tree where\n  | tip\n  | node (l r : Tree) (k j : Int) (op : Op)\n\n/-- code: m.rs t -/\ndef t (_ : Tree) : Int := 0\n\ndef t.inputs : List Tree := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend K\n",
        &format!(
            "fn f(a: i64) -> i64 {{ a + {sum} }}\nfn g(a: i64) -> i64 {{ a + {sum} }}\nfn h(a: i64) -> i64 {{ a + {sum} }}\nfn k(a: i64) -> i64 {{ a + {sum} }}\nfn t(a: i64) -> i64 {{ a + {sum} }}\nfn r(a: i64) -> i64 {{ a + {sum} }}\n"
        ),
    );
    let [_, _, _, _, holders, trees] = &inputs[..] else {
        panic!("six functions are evaluated");
    };
    for constant in constants {
        let holds = |test: &dyn Fn(&serde_json::Value) -> bool| {
            inputs[0].iter().any(|q| q["x"] == constant && test(q))
        };
        for kind in ["a", "b", "c"] {
            assert!(holds(&|q| q["kind"] == kind), "{constant} {kind}");
        }
        for shape in ["box", "tag"] {
            assert!(
                holds(&|q| q["shape"][shape].is_object()),
                "{constant} {shape}"
            );
        }
        assert!(holds(&|q| q["shape"] == "dot"), "{constant} dot");
        assert!(holds(&|q| q["r"] == 0), "{constant} some 0");
        for sign in [-1, 0, 1] {
            let beside = |t: &serde_json::Value| {
                t["node"]["k"] == constant && t["node"]["j"].as_i64().map(i64::signum) == Some(sign)
            };
            assert!(
                trees.iter().any(beside),
                "{constant} in a tree next to {sign}"
            );
        }
        for op in ["add", "sub", "mul", "div", "mod"] {
            let beside =
                |t: &serde_json::Value| t["node"]["k"] == constant && t["node"]["op"] == op;
            assert!(
                trees.iter().any(beside),
                "{constant} in a tree next to {op}"
            );
            let holds = |test: &dyn Fn(&serde_json::Value) -> bool| {
                holders.iter().any(|r| r["x"] == constant && test(r))
            };
            assert!(
                holds(&|r| r["s"]["box"]["k"] == op),
                "{constant} next to a box of {op}"
            );
            assert!(holds(&|r| r["o"] == op), "{constant} next to some {op}");
            assert!(
                holds(&|r| r["s"]["tag"]["n"] == 0),
                "{constant} next to tag 0"
            );
        }
        for drawn in &inputs[1..4] {
            let ordered = drawn
                .iter()
                .map(leaves)
                .any(|q| q[2] == constant && q[0] < q[1]);
            assert!(ordered, "{constant}");
        }
    }
}

#[test]
fn a_constant_meets_each_relation_of_the_two_fields_beside_it() {
    let Some(runner) = runner() else {
        return;
    };
    let (constants, sum) = sixteen_constants();
    let names = ["s", "q5", "q6", "q7", "ps", "r", "far"];
    let code = names
        .map(|name| format!("fn {name}(n: i64) -> i64 {{ n + {sum} }}\n"))
        .concat();
    let enums: String = (5..=7)
        .map(|k| {
            let made: Vec<String> = (0..k).map(|c| format!("  | c{c}\n")).collect();
            format!(
                "inductive Op{k} where\n{}\nstructure Q{k} where\n  x : Int\n  y : Int\n  z : Int\n  op : Op{k}\n\n",
                made.concat()
            )
        })
        .collect::<Vec<_>>()
        .concat();
    let types = ["S", "Q5", "Q6", "Q7", "List P", "R", "Far"];
    let functions: String = names
        .iter()
        .zip(types)
        .map(|(name, of)| {
            format!(
                "/-- code: m.rs {name} -/\ndef {name} (_ : {of}) : Int := 0\n\ndef {name}.inputs : List ({of}) := []\n\n"
            )
        })
        .collect::<Vec<_>>()
        .concat();
    let inputs = inputs_of(
        &runner,
        &format!(
            "namespace W\n\ninductive E where\n  | num (n : Int)\n  | neg (e : E)\n  | add (l r : E)\n\nstructure S where\n  x : Int\n  a : E\n  b : E\n  c : E\n\n{enums}structure P where\n  x : Int\n  y : Int\n  z : Int\n\nstructure R where\n  x : Int\n  lo : Option P\n  hi : Option P\n\nstructure Far where\n  lo : Option Bool\n  x : Int\n  k : Bool\n  j : Bool\n  hi : Option Bool\n\n{functions}def one : Prop := (0 : Nat) = 0\n\nend W\n"
        ),
        &code,
    );
    let mut missing = Vec::new();
    let zero = |v: &serde_json::Value| {
        v.is_null() || *v == 0 || *v == serde_json::json!({ "num": { "n": 0 } })
    };
    for constant in &constants {
        for (name, drawn, fields) in [
            ("s", &inputs[0], vec!["a", "b", "c"]),
            ("q5", &inputs[1], vec!["y", "z"]),
            ("q6", &inputs[2], vec!["y", "z"]),
            ("q7", &inputs[3], vec!["y", "z"]),
            ("ps", &inputs[4], vec!["y", "z"]),
            ("r", &inputs[5], vec!["lo", "hi"]),
            ("far", &inputs[6], vec!["lo", "hi"]),
        ] {
            let found: Vec<&serde_json::Value> = drawn
                .iter()
                .map(|v| if name == "ps" { &v[0] } else { v })
                .filter(|v| v["x"] == *constant)
                .collect();
            for one in &fields {
                for other in fields.iter().filter(|other| *other != one) {
                    if !found.iter().any(|v| v[one] != v[other]) {
                        missing.push(format!("{name} {constant}: {one} != {other}"));
                    }
                    if matches!(name, "r" | "far")
                        && !found.iter().any(|v| !zero(&v[one]) && zero(&v[other]))
                    {
                        missing.push(format!("{name} {constant}: {one} alone"));
                    }
                }
            }
        }
    }
    assert!(
        missing.is_empty(),
        "{} missing, {:#?}",
        missing.len(),
        &missing[..missing.len().min(12)]
    );
}

#[test]
fn a_constant_meets_a_numeric_parameter_each_recursive_constructor_and_unequal_options() {
    let Some(runner) = runner() else {
        return;
    };
    let (constants, sum) = sixteen_constants();
    let code = ["vec", "q", "r"]
        .map(|name| format!("fn {name}(n: i64) -> i64 {{ n + {sum} }}\n"))
        .concat();
    let evaluated = evaluated_of(
        &runner,
        "namespace G\n\nstructure Vec (n : Nat) where\n  x : Int\n  y : Int\n\n/-- code: m.rs vec -/\ndef vec (_ : Vec 2) : Int := 0\n\ndef vec.inputs : List (Vec 2) := []\n\ninductive E where\n  | num (n : Int)\n  | neg (e : E)\n  | add (l r : E)\n\nstructure Q where\n  e : E\n  x : Int\n\n/-- code: m.rs q -/\ndef q (_ : Q) : Int := 0\n\ndef q.inputs : List Q := []\n\nstructure R where\n  lo : Option Int\n  hi : Option Int\n  x : Int\n\n/-- code: m.rs r -/\ndef r (_ : R) : Int := 0\n\ndef r.inputs : List R := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend G\n",
        &code,
    );
    let [vec, q, r] = &evaluated[..] else {
        panic!("three functions are evaluated");
    };
    assert_eq!(vec.unseeded, Vec::<String>::new());
    let mut missing = Vec::new();
    for constant in constants.iter().flat_map(|c| [*c, c - 1, c + 1, -c]) {
        let mut expect = |met: bool, what: &str| {
            if !met {
                missing.push(format!("{constant} {what}"));
            }
        };
        for sign in [-1, 0, 1] {
            let signed = |v: &serde_json::Value| v.as_i64().map(i64::signum) == Some(sign);
            expect(
                vec.inputs
                    .iter()
                    .any(|v| v["x"] == constant && signed(&v["y"])),
                &format!("in x of Vec next to {sign}"),
            );
        }
        for made in ["num", "neg", "add"] {
            expect(
                q.inputs
                    .iter()
                    .any(|q| q["x"] == constant && q["e"][made].is_object()),
                &format!("next to {made}"),
            );
        }
        let mut options = |lo: bool, hi: bool| {
            expect(
                r.inputs.iter().any(|r| {
                    r["x"] == constant && r["lo"].is_null() == lo && r["hi"].is_null() == hi
                }),
                &format!("next to lo none {lo}, hi none {hi}"),
            );
        };
        options(true, true);
        options(true, false);
        options(false, true);
        options(false, false);
    }
    assert!(
        missing.is_empty(),
        "{} missing, {:#?}",
        missing.len(),
        &missing[..missing.len().min(8)]
    );
}

#[test]
fn code_that_mixes_32_and_64_bit_floats_gets_the_neighbours_of_both() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace X\n\n/-- code: m.rs both -/\ndef both (x : Float) : Bool := x < 0.1\n\ndef both.inputs : List Float := []\n\n/-- code: m.rs big -/\ndef big (x : Float) : Bool := x > 16777216\n\ndef big.inputs : List Float := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend X\n",
        "fn both(x: f64) -> f64 { if x < 0.1 { 1.0 } else { f64::from(2.0f32) } }\nfn big(x: f32) -> bool { x > 16777216 as f32 }\n",
    );
    let [both, big] = &inputs[..] else {
        panic!("two functions are evaluated");
    };
    let floats = |inputs: &[serde_json::Value]| -> Vec<f64> {
        inputs
            .iter()
            .map(|x| x.as_f64().expect("a float"))
            .collect()
    };
    for x in [
        0.1_f64.next_down(),
        0.1,
        0.1_f64.next_up(),
        f64::from(0.1_f32),
    ] {
        assert!(floats(both).contains(&x), "{x}");
    }
    assert!(floats(big).contains(&16_777_216.0));
    assert!(
        floats(big)
            .iter()
            .all(|x| x.to_bits().trailing_zeros() >= 29)
    );
}
