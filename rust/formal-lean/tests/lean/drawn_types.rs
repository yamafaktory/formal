//! The inputs that formal draws for types that recurse, hold lists or have many fields.

use super::*;

#[test]
fn a_type_that_gets_no_seeds_is_named_and_default_arguments_lose_none() {
    let Some(runner) = runner() else {
        return;
    };
    let evaluated = evaluated_of(
        &runner,
        "namespace N\n\nstructure Vec (α : Type) (a : α) where\n  x : Int\n\ninductive P where\n  | mk (x : Int := 3) (y : Int := 4)\n  | hidden {x : Int} (y : Int)\n  | z\n\nstructure Box (α : Type) where\n  v : α\n  n : Int\n\n/-- code: m.rs vec -/\ndef vec (_ : Vec Nat 2) : Int := 0\n\ndef vec.inputs : List (Vec Nat 2) := [⟨1⟩]\n\n/-- code: m.rs p -/\ndef p (_ : P) : Int := 0\n\ndef p.inputs : List P := []\n\n/-- code: m.rs q -/\ndef q (_ : P × Box Int) : Vec Nat 2 := ⟨0⟩\n\ndef q.inputs : List (P × Box Int) := []\n\ninductive I (α : Type) where\n  | mk {x : α} (y : Int := 2)\n\n/-- code: m.rs i -/\ndef i (_ : I Int) : Int := 0\n\ndef i.inputs : List (I Int) := []\n\nprivate structure «odd v» (α : Type) (a : α) where\n  x : Int\n\nabbrev Fun := «odd v» Nat 2 → Int\n\n/-- code: m.rs al -/\ndef al : Fun := fun _ => 0\n\ndef al.inputs : List («odd v» Nat 2) := [⟨1⟩]\n\n/-- code: m.rs hid -/\nprivate def hid (_ : Vec Nat 2) : Int := 0\n\nprivate def hid.inputs : List (Vec Nat 2) := [⟨1⟩]\n\ndef one : Prop := (0 : Nat) = 0\n\nend N\n",
        "fn vec(n: i64) -> i64 { n + 700 }\nfn p(n: i64) -> i64 { n + 700 }\nfn q(n: i64) -> i64 { n + 700 }\nfn i(n: i64) -> i64 { n + 700 }\nfn al(n: i64) -> i64 { n + 700 }\nfn hid(n: i64) -> i64 { n + 700 }\n",
    );
    assert_eq!(evaluated[0].unseeded, ["N.Vec"]);
    assert_eq!(evaluated[1].unseeded, Vec::<String>::new());
    assert_eq!(evaluated[2].unseeded, Vec::<String>::new());
    let p = &evaluated[1].inputs;
    assert!(p.iter().any(|p| p["mk"]["x"] == 700), "{p:?}");
    assert!(p.iter().any(|p| p["mk"]["y"] == 700), "{p:?}");
    assert!(p.iter().any(|p| p["hidden"]["y"] == 700), "{p:?}");
    assert!(p.iter().any(|p| p["hidden"]["x"] == 700), "{p:?}");
    assert_eq!(evaluated[3].unseeded, Vec::<String>::new());
    assert!(evaluated[3].inputs.iter().any(|i| i["mk"]["x"] == 700));
    assert!(evaluated[3].inputs.iter().any(|i| i["mk"]["y"] == 700));
    assert_eq!(evaluated[4].unseeded, ["N.«odd v»"]);
    assert_eq!(evaluated[5].unseeded, ["N.Vec"]);
}

#[test]
fn recursive_types_get_the_constants_of_the_code_and_bounded_depth() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace R\n\ninductive Tree where\n  | leaf\n  | node (l : Tree) (n : Nat) (r : Tree)\n\ninductive Rose where\n  | tip (n : Nat)\n  | all (cs : List Rose)\n\ninductive Chain where\n  | on (n : Nat) (next : Option Chain)\n\ninductive Held : Prop where\n  | yes\n\n/-- code: m.rs tree -/\ndef tree (t : Tree) : Nat := match t with | .leaf => 0 | .node _ n _ => n\n\ndef tree.inputs : List Tree := []\n\n/-- code: m.rs rose -/\ndef rose (t : Rose) : Nat := match t with | .tip n => n | .all cs => cs.length\n\ndef rose.inputs : List Rose := []\n\n/-- code: m.rs chain -/\ndef chain (t : Chain) : Nat := match t with | .on n _ => n\n\ndef chain.inputs : List Chain := []\n\ndef held (_ : Held) : Nat := 0\n\ndef one : Prop := (0 : Nat) = 0\n\nend R\n",
        "fn tree(n: u64) -> u64 { if n > 700 { 1 } else { n } }\nfn rose(n: u64) -> u64 { if n > 700 { 1 } else { n } }\nfn chain(n: u64) -> u64 { if n > 700 { 1 } else { n } }\n",
    );
    let [tree, rose, chain] = &inputs[..] else {
        panic!("three functions are evaluated");
    };
    assert!(tree.iter().any(|t| t["node"]["n"] == 701));
    assert!(tree.iter().any(|t| t["node"]["l"]["node"]["l"].is_object()));
    assert!(
        tree.iter()
            .any(|t| t["node"]["n"].as_u64() > Some(10) && t["node"]["n"].as_u64() < Some(60))
    );
    assert!(rose.contains(&serde_json::json!({ "tip": { "n": 701 } })));
    assert!(rose.contains(&serde_json::json!({ "all": { "cs": [{ "tip": { "n": 1 } }] } })));
    assert!(chain.iter().any(|t| t["on"]["n"] == 701));
}

#[test]
fn a_type_with_a_parameter_and_a_mutual_type_get_the_constants_of_the_code() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace M\n\nstructure Box (α : Type) where\n  v : α\n\nmutual\ninductive Ev where\n  | z\n  | s (n : Nat) (o : Od)\ninductive Od where\n  | s (e : Ev)\nend\n\n/-- code: m.rs box -/\ndef box (b : Box Nat) : Nat := b.v\n\ndef box.inputs : List (Box Nat) := []\n\n/-- code: m.rs ev -/\ndef ev (e : Ev) : Nat := match e with | .z => 0 | .s n _ => n\n\ndef ev.inputs : List Ev := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend M\n",
        "fn box(n: u64) -> u64 { n + 700 }\nfn ev(n: u64) -> u64 { n + 700 }\n",
    );
    let [boxed, ev] = &inputs[..] else {
        panic!("two functions are evaluated");
    };
    assert!(boxed.iter().any(|b| b["v"] == 701), "{boxed:?}");
    assert!(ev.iter().any(|e| e["s"]["n"] == 701), "{ev:?}");
}

#[test]
fn a_type_that_holds_a_recursive_one_is_drawn_to_a_bounded_depth() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace T\n\ninductive Tree where\n  | leaf (n : Int)\n  | node (l r : Tree)\n\nstructure Req where\n  t : Tree\n  x : Int\n\ninductive Tr (α : Type) where\n  | leaf (a : α)\n  | node (l r : Tr α)\n\n/-- code: m.rs req -/\ndef req (q : Req) : Int := q.x\n\ndef req.inputs : List Req := []\n\n/-- code: m.rs tr -/\ndef tr (t : Tr Int) : Int := match t with | .leaf a => a | _ => 0\n\ndef tr.inputs : List (Tr Int) := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend T\n",
        "fn req(n: i64) -> i64 { n + 700 }\nfn tr(n: i64) -> i64 { n + 700 }\n",
    );
    let [req, tr] = &inputs[..] else {
        panic!("two functions are evaluated");
    };
    assert!(req.iter().any(|q| q["t"]["node"]["l"]["node"].is_object()));
    assert!(tr.iter().any(|t| t["node"]["l"]["node"].is_object()));
    assert!(tr.iter().any(|t| t["leaf"]["a"] == 701));
}

#[test]
fn a_mutual_type_and_one_with_its_own_generator_stay_finite() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "import Plausible\n\nnamespace G\n\nmutual\ninductive Ex where\n  | num (n : Int)\n  | call (g : Group)\ninductive Group where\n  | mk (a b c : Ex)\nend\n\ninductive Tree where\n  | leaf (n : Int)\n  | node (l r : Tree)\n  deriving Plausible.Arbitrary\n\n/-- code: m.rs ex -/\ndef ex (e : Ex) : Int := match e with | .num n => n | _ => 0\n\ndef ex.inputs : List Ex := []\n\n/-- code: m.rs tree -/\ndef tree (t : Tree) : Int := match t with | .leaf n => n | _ => 0\n\ndef tree.inputs : List Tree := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend G\n",
        "fn ex(n: i64) -> i64 { n + 700 }\nfn tree(n: i64) -> i64 { n + 700 }\n",
    );
    let [ex, tree] = &inputs[..] else {
        panic!("two functions are evaluated");
    };
    assert!(ex.iter().any(|e| e["num"]["n"] == 701));
    assert!(tree.iter().any(|t| t["leaf"]["n"] == 701));
    assert!(tree.iter().any(|t| t["node"]["l"]["node"].is_object()));
}

#[test]
fn a_constant_reaches_each_field_of_a_recursive_type() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace R\n\ninductive E where\n  | add (l r : E) (k : Int)\n  | lit (n : Int)\n  | neg (e : E)\n\ndef E.ok : E → Bool\n  | .lit n => n != 0\n  | .add l r _ => l.ok && r.ok\n  | .neg e => e.ok\n\n/-- code: m.rs f -/\ndef f (e : E) : Bool := e.ok\n\ndef f.valid (e : E) : Bool := e.ok\n\ndef f.inputs : List E := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend R\n",
        "fn f(n: i64) -> bool { n == 5000 }\n",
    );
    assert!(inputs[0].iter().any(|e| e["add"]["k"] == 5000));
    assert!(inputs[0].iter().any(|e| e["neg"]["e"]["lit"]["n"] == 5000));
}

#[test]
fn a_generator_the_spec_writes_for_a_mutual_type_is_kept() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "import Plausible\n\nnamespace W\n\nmutual\ninductive Ex where\n  | num (n : Int)\n  | call (g : Group)\ninductive Group where\n  | mk (a b : Ex)\nend\n\ninstance : Plausible.Arbitrary Ex := ⟨do\n  let a ← Plausible.Arbitrary.arbitrary\n  return .call (.mk (.num a) (.num 4321))⟩\n\n/-- code: m.rs f -/\ndef f (e : Ex) : Bool := match e with | .num _ => true | _ => false\n\ndef f.inputs : List Ex := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend W\n",
        "fn f(n: i64) -> bool { true }\n",
    );
    assert!(
        inputs[0]
            .iter()
            .any(|e| e["call"]["g"]["mk"]["b"]["num"]["n"] == 4321)
    );
}

#[test]
fn a_structure_of_many_fields_is_drawn_in_time() {
    let Some(runner) = runner() else {
        return;
    };
    let fields: Vec<String> = (0..100).map(|k| format!("  a{k} : Int")).collect();
    let fields = fields.join("\n");
    let inputs = inputs_of(
        &runner,
        &format!(
            "namespace L\n\nstructure S where\n{fields}\n\n/-- code: m.rs f -/\ndef f (s : S) : Int := s.a0\n\ndef f.inputs : List S := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend L\n"
        ),
        "fn f(a: i64) -> i64 { a + 5000 }\n",
    );
    for k in 0..100 {
        let field = format!("a{k}");
        assert!(inputs[0].iter().any(|s| s[&field] == 5000), "{field}");
    }
}

#[test]
fn a_recursive_type_with_many_constructors_is_drawn_and_stays_small() {
    let Some(runner) = runner() else {
        return;
    };
    let constructors: Vec<String> = (0..20)
        .map(|k| format!("  | b{k} (l r : S) (k : Int)"))
        .collect();
    let sum: Vec<String> = (1..=16).map(|k| (k * 100).to_string()).collect();
    let inputs = inputs_of(
        &runner,
        &format!(
            "namespace B\n\ninductive S where\n  | num (n : Int)\n{}\n\nmutual\ninductive X where\n  | num (n : Int)\n  | var (n : Nat)\n  | bin (l r : X) (k : Int)\n  | cal (a : Args)\n  | blk (b : Blk)\ninductive Args where\n  | none\n  | one (a : X)\n  | two (a b : X)\ninductive Stm where\n  | set (n : Nat) (e : X)\n  | iff (c : X) (t e : Blk)\n  | whl (c : X) (b : Blk)\n  | ret (e : X)\ninductive Blk where\n  | nil\n  | seq (s : Stm)\nend\n\n/-- code: m.rs f -/\ndef f (s : S) : Int := match s with | .num n => n | _ => 0\n\ndef f.inputs : List S := []\n\n/-- code: m.rs g -/\ndef g (x : X) : Int := match x with | .num n => n | _ => 0\n\ndef g.inputs : List X := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend B\n",
            constructors.join("\n")
        ),
        &format!(
            "fn f(n: i64) -> i64 {{ n + {} }}\nfn g(n: i64) -> i64 {{ n + 700 }}\n",
            sum.join(" + ")
        ),
    );
    assert!(inputs[0].len() < 20_000, "{}", inputs[0].len());
    for k in 0..20 {
        let name = format!("b{k}");
        assert!(inputs[0].iter().any(|s| s[&name]["k"] == 1600), "{name}");
        for seed in 1..=16 {
            let nested = |s: &serde_json::Value| {
                s.as_object().is_some_and(|made| {
                    made.values()
                        .any(|b| ["l", "r"].iter().any(|at| b[at][&name]["k"] == seed * 100))
                })
            };
            assert!(inputs[0].iter().any(nested), "{name} holds {}", seed * 100);
        }
    }
    assert!(
        inputs[1]
            .iter()
            .any(|x| x["cal"]["a"]["one"]["a"]["num"]["n"] == 700)
    );
}

#[test]
fn chained_recursive_types_are_drawn_in_time_and_stay_small() {
    let Some(runner) = runner() else {
        return;
    };
    let constants: Vec<String> = (1..=16).map(|k| (k * 100).to_string()).collect();
    let inputs = inputs_of(
        &runner,
        "namespace C\n\nmutual\ninductive M0 where\n  | lit (k : Int) (j : Int)\n  | back (z : M2) (k : Int)\ninductive M1 where\n  | lit (k : Int) (j : Int)\n  | c0 (a : M0) (l : List M0) (o : Option M0)\n  | back (z : M2) (k : Int)\ninductive M2 where\n  | lit (k : Int) (j : Int)\n  | c0 (a : M0) (l : List M0) (o : Option M0)\n  | c1 (a : M1) (l : List M1) (o : Option M1)\nend\n\ninductive H0 where\n  | lit (k : Int)\n  | add (l r : H0)\n\ninductive H1 where\n  | w (l : List H0) (a : H0) (o : Option H0)\n  | seq (x y : H1)\n\ninductive H2 where\n  | w (l : List H1) (a : H1) (o : Option H1)\n  | seq (x y : H2)\n\n/-- code: m.rs f -/\ndef f (_ : M2) : Int := 0\n\ndef f.inputs : List M2 := []\n\n/-- code: m.rs g -/\ndef g (_ : H2) : Int := 0\n\ndef g.inputs : List H2 := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend C\n",
        &format!(
            "fn f(a: i64) -> i64 {{ a + {0} }}\nfn g(a: i64) -> i64 {{ a + {0} }}\n",
            constants.join(" + ")
        ),
    );
    for drawn in &inputs {
        assert!(drawn.len() < 60_000, "{}", drawn.len());
    }
    assert!(inputs[0].iter().any(|m| m["c1"]["a"]["lit"]["k"] == 1600));
    assert!(
        inputs[1]
            .iter()
            .any(|h| h["w"]["a"]["w"]["a"]["lit"]["k"] == 1600)
    );
}

#[test]
fn an_evaluator_with_a_power_and_types_behind_a_structure_end_in_time() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace V\n\ninductive E where\n  | num (n : Nat)\n  | add (a b : E)\n  | pow (b : E) (n : Nat)\n\n/-- code: m.rs eval -/\ndef eval : E → Nat\n  | .num n => n\n  | .add a b => eval a + eval b\n  | .pow b n => eval b ^ n % 1000003\n\ndef eval.inputs : List E := []\n\ninductive Ex where\n  | lit (k : Int)\n  | add (l r : Ex)\n\nstructure Args where\n  es : List Ex\n  k : Int\n\ninductive Stmt where\n  | call (a : Args)\n  | seq (x y : Stmt)\n\nstructure Body where\n  ss : List Stmt\n  k : Int\n\ninductive Module where\n  | fn (b : Body)\n  | both (x y : Module)\n\n/-- code: m.rs g -/\ndef g (_ : Module) : Int := 0\n\ndef g.inputs : List Module := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend V\n",
        "fn eval(n: u64) -> u64 { n + 7 }\nfn g(n: i64) -> i64 { n + 700 }\n",
    );
    assert!(inputs[0].iter().any(|e| e["pow"]["n"] == 7));
    let printed = serde_json::to_string(&inputs[1]).expect("it prints");
    assert!(printed.len() < 10_000_000, "{}", printed.len());
}

#[test]
fn a_constant_in_a_tree_meets_each_sign_and_a_wide_sum_meets_each_operand() {
    let Some(runner) = runner() else {
        return;
    };
    let inputs = inputs_of(
        &runner,
        "namespace W\n\ninductive E where\n  | num (n : Int)\n  | var (s : String)\n  | bool (b : Bool)\n  | div (l r : E)\n\n/-- code: m.rs eval -/\ndef eval (_ : E) : Int := 0\n\ndef eval.inputs : List E := []\n\ninductive Reg where\n  | a\n  | b\n  | c\n  | d\n  | e\n\ninductive Instr where\n  | push (r : Reg)\n  | pop (r : Reg)\n  | mov (r s : Reg)\n  | inc (r : Reg) (n : Int)\n  | jmp (n : Int)\n\nstructure Q where\n  s : Instr\n  x : Int\n\n/-- code: m.rs run -/\ndef run (_ : Q) : Int := 0\n\ndef run.inputs : List Q := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend W\n",
        "fn eval(n: i64) -> i64 { n + 100 + 300 + 5000 }\nfn run(n: i64) -> i64 { n + 100 + 300 + 5000 }\n",
    );
    for constant in [100, 300, 5000, -100, 5001] {
        for sign in [-1, 0, 1] {
            let apart = |e: &serde_json::Value| {
                let (l, r) = (&e["div"]["l"]["num"]["n"], &e["div"]["r"]["num"]["n"]);
                *l == constant && r != l && r.as_i64().map(i64::signum) == Some(sign)
            };
            assert!(inputs[0].iter().any(apart), "{constant} over {sign}");
        }
        for (made, field) in [
            ("push", "r"),
            ("pop", "r"),
            ("mov", "r"),
            ("mov", "s"),
            ("inc", "r"),
        ] {
            for reg in ["a", "b", "c", "d", "e"] {
                let beside =
                    |q: &serde_json::Value| q["x"] == constant && q["s"][made][field] == reg;
                assert!(
                    inputs[1].iter().any(beside),
                    "{constant} next to {made} {reg}"
                );
            }
        }
    }
}

#[test]
fn a_constant_in_a_large_tree_meets_the_default_of_each_leaf() {
    let Some(runner) = runner() else {
        return;
    };
    let (constants, sum) = sixteen_constants();
    let inputs = inputs_of(
        &runner,
        "namespace L\n\ninductive E where\n  | var (s : String)\n  | num (n : Int)\n  | add (l r : E)\n  | sub (l r : E)\n  | mul (l r : E)\n  | div (l r : E)\n  | lt (l r : E)\n  | letE (s : String) (v b : E)\n  | ite (c t e : E)\n\n/-- code: m.rs eval -/\ndef eval (_ : E) : Int := 0\n\ndef eval.inputs : List E := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend L\n",
        &format!("fn eval(n: i64) -> i64 {{ n + {sum} }}\n"),
    );
    for constant in constants {
        for sibling in [
            serde_json::json!({"num": {"n": 0}}),
            serde_json::json!({"var": {"s": ""}}),
        ] {
            let beside = |e: &serde_json::Value| {
                e.as_object().is_some_and(|e| {
                    e.values()
                        .any(|made| made["l"]["num"]["n"] == constant && made["r"] == sibling)
                })
            };
            assert!(inputs[0].iter().any(beside), "{constant} next to {sibling}");
        }
    }
}

#[test]
fn a_constant_in_a_recursive_type_meets_each_shape_beside_it() {
    let Some(runner) = runner() else {
        return;
    };
    let (constants, sum) = sixteen_constants();
    let code = ["a", "t", "o", "l", "r", "p"]
        .map(|name| format!("fn {name}(n: i64) -> i64 {{ n + {sum} }}\n"))
        .concat();
    let inputs = inputs_of(
        &runner,
        "namespace M\n\nmutual\ninductive A where\n  | stop\n  | mk (x : Int) (b : B)\ninductive B where\n  | b1\n  | b2\n  | b3\n  | b4\n  | b5\n  | b6\n  | more (a : A)\nend\n\ninductive T where\n  | t1\n  | t2\n  | t3\n  | t4\n  | t5\n  | t6\n  | node (x : Int) (cs : List T)\n\ninductive O where\n  | k1\n  | k2\n  | k3\n  | k4\n  | k5\n  | opt (o : Option O) (x : Int)\n\ninductive L where\n  | num (n : Int)\n  | lim (x : Int) (lo hi : L)\n\ninductive P where\n  | p1\n  | p2\n  | both (x : Int) (lo hi : List P)\n\nabbrev OI := Option Int\n\nstructure R where\n  x : Int\n  lo : OI\n  hi : OI\n\n/-- code: m.rs a -/\ndef a (_ : A) : Int := 0\n\ndef a.inputs : List A := []\n\n/-- code: m.rs t -/\ndef t (_ : T) : Int := 0\n\ndef t.inputs : List T := []\n\n/-- code: m.rs o -/\ndef o (_ : O) : Int := 0\n\ndef o.inputs : List O := []\n\n/-- code: m.rs l -/\ndef l (_ : L) : Int := 0\n\ndef l.inputs : List L := []\n\n/-- code: m.rs r -/\ndef r (_ : R) : Int := 0\n\ndef r.inputs : List R := []\n\n/-- code: m.rs p -/\ndef p (_ : P) : Int := 0\n\ndef p.inputs : List P := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend M\n",
        &code,
    );
    let [mutual, listed, optional, twice, pairs, lists] = &inputs[..] else {
        panic!("six functions are evaluated");
    };
    let mut missing = Vec::new();
    for constant in constants {
        let mut expect = |inputs: &[serde_json::Value], shape: serde_json::Value| {
            if !inputs.contains(&shape) {
                missing.push(shape.to_string());
            }
        };
        for k in 1..=6 {
            expect(
                mutual,
                serde_json::json!({"mk": {"x": constant, "b": format!("b{k}")}}),
            );
            expect(
                listed,
                serde_json::json!({"node": {"x": constant, "cs": [format!("t{k}")]}}),
            );
        }
        for k in 1..=5 {
            expect(
                optional,
                serde_json::json!({"opt": {"o": format!("k{k}"), "x": constant}}),
            );
        }
        let mut differs = |met: bool, what: &str| {
            if !met {
                missing.push(format!("{constant} {what}"));
            }
        };
        let lims = || twice.iter().map(|l| &l["lim"]).filter(|l| l.is_object());
        differs(
            lims().any(|l| l["x"] == constant && l["lo"] != l["hi"]),
            "in x next to unequal subtrees",
        );
        differs(
            lists
                .iter()
                .map(|p| &p["both"])
                .any(|p| p["x"] == constant && p["lo"] != p["hi"]),
            "in x next to unequal lists",
        );
        for (one, other) in [("lo", "hi"), ("hi", "lo")] {
            differs(
                lims().any(|l| l[one]["num"]["n"] == constant && l[other]["num"]["n"] == -1),
                &format!("in {one} next to -1"),
            );
            differs(
                pairs
                    .iter()
                    .any(|r| r["x"] == constant && r[one].is_null() && !r[other].is_null()),
                &format!("next to only {other}"),
            );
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
fn a_constant_in_a_heavy_tree_meets_a_negative_number_near_it() {
    let Some(runner) = runner() else {
        return;
    };
    let (constants, sum) = sixteen_constants();
    let inputs = inputs_of(
        &runner,
        "namespace L\n\ninductive E where\n  | var (s : String)\n  | num (n : Int)\n  | bool (b : Bool)\n  | add (l r : E)\n  | sub (l r : E)\n  | mul (l r : E)\n  | div (l r : E)\n  | lt (l r : E)\n  | letE (s : String) (v b : E)\n  | ite (c t e : E)\n\n/-- code: m.rs eval -/\ndef eval (_ : E) : Int := 0\n\ndef eval.inputs : List E := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend L\n",
        &format!("fn eval(n: i64) -> i64 {{ n + {sum} }}\n"),
    );
    let near = |value: &serde_json::Value, constant: i64| {
        value
            .as_i64()
            .is_some_and(|n| (n.abs() - constant).abs() <= 1)
    };
    let missing: Vec<i64> = constants
        .into_iter()
        .filter(|constant| {
            !inputs[0].iter().any(|e| {
                e.as_object().is_some_and(|e| {
                    e.values().any(|made| {
                        let (l, r) = (&made["l"]["num"]["n"], &made["r"]["num"]["n"]);
                        near(l, *constant) && r.as_i64().is_some_and(|r| (-2..0).contains(&r))
                    })
                })
            })
        })
        .collect();
    assert!(missing.is_empty(), "{missing:?}");
    assert!(inputs[0].len() < 12_000, "{}", inputs[0].len());
}

#[test]
fn a_type_that_holds_large_types_keeps_each_pair_and_its_random_draws() {
    let Some(runner) = runner() else {
        return;
    };
    let (constants, sum) = sixteen_constants();
    let colors: Vec<String> = (0..24).map(|k| format!("  | c{k}\n")).collect();
    let inputs = inputs_of(
        &runner,
        &format!(
            "namespace K\n\ninductive E where\n  | var (s : String)\n  | num (n : Int)\n  | add (l r : E)\n  | mul (l r : E)\n  | neg (e : E)\n\ninductive S where\n  | e (e : E)\n  | seq (a b : S)\n\ninductive Q where\n  | s (s : S)\n  | par (a b : Q)\n  | n (k : Int)\n\n/-- code: m.rs q -/\ndef q (_ : Q) : Int := 0\n\ndef q.inputs : List Q := []\n\ninductive Color where\n{}\nstructure I where\n  c : Color\n  w : Int\n  x : Int\n  y : Int\n  z : Int\n\ninductive P where\n  | done\n  | step (i : I) (rest : P)\n\n/-- code: m.rs p -/\ndef p (_ : P) : Int := 0\n\ndef p.inputs : List P := []\n\ninductive T where\n  | l (n : Int)\n  | n (a b : T)\n\ninductive R where\n  | t (ts : List T)\n  | r (a b : R)\n\nstructure G where\n  rs : List R\n  m : Int\n\n/-- code: m.rs g -/\ndef g (_ : G) : Int := 0\n\ndef g.inputs : List G := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend K\n",
            colors.concat()
        ),
        &format!(
            "fn q(n: i64) -> i64 {{ n + {sum} }}\nfn p(n: i64) -> i64 {{ n + 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8 + 100 }}\nfn g(n: i64) -> i64 {{ n + {sum} }}\n"
        ),
    );
    let mut missing = Vec::new();
    for constant in constants.iter().flat_map(|c| [c - 1, *c, c + 1]) {
        for (a, b) in [(constant, -1), (-1, constant)] {
            let pair = serde_json::json!({"par": {"a": {"n": {"k": a}}, "b": {"n": {"k": b}}}});
            if !inputs[0].contains(&pair) {
                missing.push(pair.to_string());
            }
        }
    }
    assert!(
        missing.is_empty(),
        "{} missing, {missing:#?}",
        missing.len()
    );
    for near in [1, 3, 4, -99, -101] {
        let held = |w: i64| serde_json::json!({"c": "c20", "w": w, "x": -1, "y": -1, "z": -1});
        let step = serde_json::json!({
            "step": {"i": held(-1), "rest": {"step": {"i": held(near), "rest": "done"}}}
        });
        assert!(inputs[1].contains(&step), "{step}");
    }
    assert!(inputs[2].contains(&serde_json::json!({"m": -6, "rs": []})));
}

#[test]
fn the_later_passes_reach_recursive_fields_parameters_and_a_long_list_of_inputs() {
    let Some(runner) = runner() else {
        return;
    };
    let (constants, sum) = sixteen_constants();
    let names = ["s", "o", "v", "b"];
    let code = names
        .map(|name| format!("fn {name}(n: i64) -> i64 {{ n + {sum} }}\n"))
        .concat();
    let inputs = inputs_of(
        &runner,
        "namespace N\n\ninductive E where\n  | num (n : Int)\n  | neg (e : E)\n  | add (l r : E)\n\nstructure S where\n  a : E\n  b : E\n\nstructure O where\n  e : E\n  lo : Option Int\n  hi : Option Int\n\ninductive Env (α : Type) where\n  | nil\n  | bind (k : Int) (v : α) (rest : Env α)\n\n/-- code: m.rs s -/\ndef s (_ : S) : Int := 0\n\ndef s.inputs : List S := []\n\n/-- code: m.rs o -/\ndef o (_ : O) : Int := 0\n\ndef o.inputs : List O := []\n\n/-- code: m.rs v -/\ndef v (_ : Env E) : Int := 0\n\ndef v.inputs : List (Env E) := []\n\n/-- code: m.rs b -/\ndef b (_ : Int × Int × Int) : Int := 0\n\ndef b.inputs : List (Int × Int × Int) := (List.range 61000).map fun k => (Int.ofNat k, 5, 5)\n\ndef one : Prop := (0 : Nat) = 0\n\nend N\n",
        &code,
    );
    let [s, o, v, b] = &inputs[..] else {
        panic!("four functions are evaluated");
    };
    let mut missing = Vec::new();
    for constant in constants {
        for made in ["neg", "add"] {
            for (one, other) in [("a", "b"), ("b", "a")] {
                if !s
                    .iter()
                    .any(|s| s[one]["num"]["n"] == constant && s[other][made].is_object())
                {
                    missing.push(format!("{constant} in {one} next to {made}"));
                }
            }
            if !v
                .iter()
                .any(|v| v["bind"]["k"] == constant && v["bind"]["v"][made].is_object())
            {
                missing.push(format!("{constant} in a list of {made}"));
            }
        }
        for (one, other) in [("lo", "hi"), ("hi", "lo")] {
            if !o
                .iter()
                .any(|o| o["e"]["num"]["n"] == constant && o[one].is_null() && !o[other].is_null())
            {
                missing.push(format!("{constant} in e next to only {other}"));
            }
        }
        if !b.contains(&serde_json::json!([constant, [1, 1]])) {
            missing.push(format!("{constant} after a long list"));
        }
    }
    assert!(
        missing.is_empty(),
        "{} missing, {missing:#?}",
        missing.len()
    );
}

#[test]
fn a_long_chain_of_types_gets_the_constants_and_stays_small() {
    let Some(runner) = runner() else {
        return;
    };
    let chain = |name: &str, held: &str, length: usize| -> String {
        (1..length)
            .map(|k| {
                format!(
                    "inductive {name}{k} where\n  | t (k : Int)\n  | o (a : Option {name}{0}) (b : {1})\n\n",
                    k - 1,
                    held.replace('_', &format!("{name}{}", k - 1))
                )
            })
            .collect::<Vec<_>>()
            .concat()
    };
    let evaluated = evaluated_of(
        &runner,
        &format!(
            "namespace H\n\nstructure C0 where\n  k : Int\n\nstructure D0 where\n  k : Int\n\n{}{}/-- code: m.rs f -/\ndef f (_ : C9) : Int := 0\n\ndef f.inputs : List C9 := []\n\n/-- code: m.rs g -/\ndef g (_ : D5) : Int := 0\n\ndef g.inputs : List D5 := []\n\ndef one : Prop := (0 : Nat) = 0\n\nend H\n",
            chain("C", "_", 10),
            chain("D", "List _", 6)
        ),
        "fn f(n: i64) -> i64 { n + 700 }\nfn g(n: i64) -> i64 { n + 700 }\n",
    );
    for function in &evaluated {
        assert_eq!(function.unseeded, Vec::<String>::new());
        assert!(function.inputs.iter().any(|c| c["t"]["k"] == 700));
        assert!(
            function
                .inputs
                .iter()
                .any(|c| c["o"]["a"]["o"]["a"]["t"]["k"] == 700)
        );
        let size = serde_json::Value::from(function.inputs.clone())
            .to_string()
            .len();
        assert!(size < 60_000_000, "{size}");
    }
}
