//! The search for a counterexample.

use formal_core::lean_spec::{
    Answer,
    read_search,
};

use super::*;

#[test]
fn a_search_decides_a_split_of_a_list_and_a_list_that_does_not_start_with_a_value() {
    let Some(runner) = runner() else {
        return;
    };
    let text = "namespace Cut\n\ndef all (l : List Nat) : Prop := ∀ x ∈ l, x < 1000000\n\ndef suffix : Prop := ∀ s : List Nat, ∃ z, s = s.take 1 ++ z ∧ all z\n\ndef suffix_wrong : Prop := ∀ s : List Nat, ∃ z, s = s.take 1 ++ z ∧ z = []\n\ndef around : Prop := ∀ s : List Nat, ∃ x z, s = x ++ (s.drop 1).take 1 ++ z ∧ x.length ≤ 1 ∧ all z\n\ndef around_wrong : Prop := ∀ s : List Nat, ∃ x z, s = x ++ s.take 1 ++ z ∧ z = []\n\ndef start : Prop := ∀ b : List Nat, (∀ t, b ≠ 0 :: t) → b.head? ≠ some 0\n\ndef start_wrong : Prop := ∀ b : List Nat, (∀ t, b ≠ 0 :: t) → b = []\n\nend Cut\n";
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Cut.lean");
    fs::write(&path, text).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let ids: Vec<&str> = spec.properties.iter().map(String::as_str).collect();
    let search = spec.search(&ids);
    let result = runner.verify(&search.lean_code, None);
    for (id, answer) in ids.iter().zip(read_search(&search, &result.said())) {
        let refuted = matches!(answer, Answer::Refuted(_));
        assert!(
            refuted == id.ends_with("_wrong") && (refuted || answer == Answer::Unrefuted),
            "{id}: {answer:?}"
        );
    }
}

fn refuted_by_the_search(runner: &Runner, text: &str) -> Vec<String> {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Spec.lean");
    fs::write(&path, text).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let ids: Vec<&str> = spec.properties.iter().map(String::as_str).collect();
    let search = spec.search(&ids);
    let result = runner.verify(&search.lean_code, None);
    ids.iter()
        .zip(read_search(&search, &result.said()))
        .filter(|(_, answer)| matches!(answer, Answer::Refuted(_)))
        .map(|(id, _)| (*id).to_string())
        .collect()
}

#[test]
fn a_recursive_type_costs_no_other_property_its_counterexample() {
    let Some(runner) = runner() else {
        return;
    };
    let nested = "namespace NestTrue\n\ninductive Value where\n  | num (n : Nat)\n  | arr (l : List Value)\n\ndef Value.flag : Value → Bool\n  | .num _ => true\n  | .arr _ => true\n\ndef small : Prop := ∀ n : Nat, n < 2\n\ndef flagged : Prop := ∀ v w : Value, v.flag = w.flag\n\nend NestTrue\n";
    assert_eq!(refuted_by_the_search(&runner, nested), ["NestTrue.small"]);
    let tree = "namespace Tree\n\ninductive Tree where\n  | leaf (n : Nat)\n  | node (l r : Tree)\n\ndef Tree.size : Tree → Nat\n  | .leaf _ => 1\n  | .node l r => l.size + r.size\n\ndef sized : Prop := ∀ t : Tree, 0 < t.size\n\ndef small : Prop := ∀ n : Nat, n < 5\n\nend Tree\n";
    assert_eq!(refuted_by_the_search(&runner, tree), ["Tree.small"]);
}

#[test]
fn a_search_keeps_the_generators_of_the_spec_and_ends_on_each_recursion() {
    let Some(runner) = runner() else {
        return;
    };
    for (text, wrong) in [
        (
            "namespace Plain\n\nstructure Req where\n  path : Nat\n  body : Nat\n\ndef Req.samples : List Req := [⟨7, 9⟩, ⟨1, 2⟩]\n\ndef wrong : Prop := ∀ r : Req, r.path = 7 → r.body < 9\n\nstructure Other where\n  path : Nat\n\ndef other_wrong : Prop := ∀ r : Other, r.path < 5\n\nend Plain\n",
            "Plain.wrong",
        ),
        (
            "namespace Mach\n\nstructure State where\n  held : Nat → Bool\n  count : Nat\n\ninductive Action where\n  | take (n : Nat)\n  | drop\n\ndef init : State := ⟨fun _ => false, 0⟩\n\ndef step (s : State) : Action → State\n  | .take n => { s with held := fun m => if m = n then true else s.held m, count := s.count + 1 }\n  | .drop => init\n\ndef pos (s : State) : Prop := 0 ≤ s.count\n\ndef grows : Prop := ∀ (s : State) (n : Nat), (step s (.take n)).count < 3\n\nend Mach\n",
            "Mach.grows",
        ),
        (
            "namespace Mfn\n\nstructure State where\n  held : Nat → Bool\n\n\ndef quiet : Prop := ∀ s : State, s.held (15 + 15) = true → s.held 0 = true\n\ninductive Action where\n  | set (f : Nat → Bool)\n\n\ndef init : State := ⟨fun _ => false⟩\n\ndef step (_ : State) : Action → State\n  | .set f => ⟨f⟩\n\ndef low (s : State) : Prop := s.held 1 = s.held 0\n\nend Mfn\n",
            "Mfn.quiet",
        ),
        (
            "namespace Crowd3\n\nstructure State where\n  n : Nat\n  bb : Nat\n  ccc : Nat\n  dddd : Nat\n  eeeee : Nat\n  ffffff : Nat\n  ggggggg : Nat\n  hhhhhhhh : Nat\n  iiiiiiiii : Nat\n\ninductive Action where\n  | tick\n  | add (n : Nat)\n\ndef init : State := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩\n\ndef step (s : State) : Action → State\n  | .tick => { s with n := s.n + 1 }\n  | .add k => { s with bb := k }\n\ndef pos (s : State) : Prop := 0 ≤ s.n\n\nstructure Store where\n  held : Nat → Bool\n\ndef Store.owner (s : Store) : Bool := s.held 77\n\ndef Store.other (s : Store) : Bool := s.held 78\n\ndef wrong : Prop := ∀ s : Store, s.owner = s.other\n\nend Crowd3\n",
            "Crowd3.wrong",
        ),
        (
            "import Plausible\n\nnamespace Mut2\n\nmutual\ninductive Even where\n  | zero\n  | succ (n : Nat) (o : Odd)\ninductive Odd where\n  | succ (n : Nat) (e : Even)\nend\n\nderiving instance Repr for Even, Odd\n\ninstance : Plausible.Shrinkable Even := ⟨fun _ => []⟩\n\ndef Even.tag : Even → Nat\n  | .zero => 0\n  | .succ n _ => n\n\ninstance : Plausible.Arbitrary Even := ⟨pure (.succ 5000 (.succ 1 .zero))⟩\n\ndef odd_true : Prop := ∀ o : Odd, o = o\ndef wrong : Prop := ∀ e : Even, e.tag = 5000 → e.tag < 10\n\nend Mut2\n",
            "Mut2.wrong",
        ),
        (
            "namespace Hand2\n\nstructure Hand2ler (α : Type) where\n  run : Nat → α\n\ninductive Go where\n  | stop\n  | go (f : Option (Nat → Nat → Go))\n\ninductive Big where\n  | stop\n  | go (f g : Nat → Nat → Nat → Big)\n\ndef Go.stops : Go → Bool\n  | .stop => true\n  | .go _ => false\n\ndef Big.stops : Big → Bool\n  | .stop => true\n  | .go .. => false\n\ndef near (n : Nat) : Prop := n ∈ [10, 20, 30, 40, 50, 60, 70, 80, 90]\n\ndef go_true : Prop := ∀ n : Big, n.stops = n.stops\n\ndef small : Prop := ∀ n : Nat, n < 5\n\nend Hand2\n",
            "Hand2.small",
        ),
        (
            "namespace OptTrue\n\nstructure Node where\n  val : Nat\n  next : Option Node\n\ndef Node.len : Node → Nat\n  | ⟨_, none⟩ => 1\n  | ⟨_, some n⟩ => n.len + 1\n\ndef positive : Prop := ∀ n : Node, 0 < n.len\ndef rare : Prop := ∀ n : Node, n.len = 3 → n.val < 9\n\nend OptTrue\n",
            "OptTrue.rare",
        ),
        (
            "namespace Eq2\n\nstructure Pair where\n  a : Nat\n  b : Nat\n\ndef Pair.swap (p : Pair) : Pair := ⟨p.b, p.a⟩\n\ndef swap_same : Prop := ∀ p : Pair, p.swap = p\n\ninductive Tree where\n  | leaf\n  | node (l : Tree) (n : Nat) (r : Tree)\n\ndef Tree.mirror : Tree → Tree\n  | .leaf => .leaf\n  | .node l n r => .node r.mirror n l.mirror\n\ndef mirror_same : Prop := ∀ t : Tree, t.mirror = t\n\nend Eq2\n",
            "Eq2.swap_same",
        ),
        (
            "namespace Eq2\n\nstructure Pair where\n  a : Nat\n  b : Nat\n\ndef Pair.swap (p : Pair) : Pair := ⟨p.b, p.a⟩\n\ndef swap_same : Prop := ∀ p : Pair, p.swap = p\n\ninductive Tree where\n  | leaf\n  | node (l : Tree) (n : Nat) (r : Tree)\n\ndef Tree.mirror : Tree → Tree\n  | .leaf => .leaf\n  | .node l n r => .node r.mirror n l.mirror\n\ndef mirror_same : Prop := ∀ t : Tree, t.mirror = t\n\nend Eq2\n",
            "Eq2.mirror_same",
        ),
        (
            "namespace Enumb\n\ninductive Action where\n  | c0\n  | c1\n  | c2\n  | c3\n  | c4\n  | c5\n  | c6\n  | c7\n  | c8\n  | c9\n  | c10\n  | c11\n  | c12\n  | c13\n\nstructure Store where\n  held : Nat → Bool\n\ndef Store.owner (s : Store) : Bool := s.held 77\n\ndef Store.other (s : Store) : Bool := s.held 78\n\ndef wrong : Prop := ∀ s : Store, s.owner = s.other\n\nend Enumb\n",
            "Enumb.wrong",
        ),
        (
            "namespace Big4\n\ninductive Go where\n  | stop\n  | go (f g : Nat → Nat → Nat → Go)\n\ndef Go.stops : Go → Bool\n  | .stop => true\n  | .go .. => false\n\ndef near (n : Nat) : Bool := n ∈ [10, 20, 30, 40]\n\ndef wrong : Prop := ∀ g : Go, g.stops = true\n\nend Big4\n",
            "Big4.wrong",
        ),
        (
            "namespace Abbr\n\nabbrev Table (α : Type) := Nat → Nat → α\n\ninductive Go where\n  | stop\n  | go (f : Table Go)\n\ndef Go.stops : Go → Bool\n  | .stop => true\n  | .go .. => false\n\ndef wrong : Prop := ∀ g : Go, g.stops = true\n\ndef other : Prop := ∀ g : Go, g.stops = g.stops\n\ndef small : Prop := ∀ n : Nat, n < 5\n\nend Abbr\n",
            "Abbr.wrong",
        ),
        (
            "namespace Call\n\ndef a1 (n : Nat) : Prop := n < 5\ndef e (n : Nat) : Prop := a1 n\ndef d (n : Nat) : Prop := e n\ndef c (n : Nat) : Prop := d n\ndef b (n : Nat) : Prop := c n\ndef a (n : Nat) : Prop := b n\n\ndef wrong : Prop := ∀ n : Nat, a n\n\nend Call\n",
            "Call.wrong",
        ),
        (
            "namespace Samp\n\nstructure Req where\n  path : Nat\n  body : Nat\n\ndef Req.samples : List Req := [⟨7123, 9456⟩]\n\nstructure Box where\n  req : Req\n  tag : Nat\n\ndef direct : Prop := ∀ r : Req, r.path ≠ 7000 + 123\n\ndef boxed : Prop := ∀ b : Box, b.req.path ≠ 7000 + 123\n\nend Samp\n",
            "Samp.boxed",
        ),
    ] {
        let refuted = refuted_by_the_search(&runner, text);
        assert!(refuted.contains(&wrong.to_string()), "{wrong}: {refuted:?}");
    }
}

#[test]
fn a_function_in_a_counterexample_claims_a_value_only_where_it_was_read() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Own3.lean");
    fs::write(&path, "import Plausible\n\nnamespace Own3\n\nstructure State where\n  held : Nat → Bool\n\n\n\ninstance : Plausible.Arbitrary State := ⟨pure ⟨fun n => decide (n > 20)⟩⟩\n\ndef wrong : Prop := ∀ s : State, s.held (3 * 3) = true\n\nend Own3\n").expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let search = spec.search(&["Own3.wrong"]);
    let said = runner.verify(&search.lean_code, None).said();
    let found = read_search(&search, &said);
    let Answer::Refuted(refutation) = &found[0] else {
        panic!("{found:?}");
    };
    let shown = refutation.counterexample.join(" ");
    assert!(
        shown.contains("| 21 => true | …") && !shown.contains("| _"),
        "{shown}"
    );
}

#[test]
fn a_property_that_reaches_the_function_through_a_condition_is_not_called_weak() {
    let Some(runner) = runner() else {
        return;
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Weak.lean");
    fs::write(&path, "namespace Weak\n\n/-- code: x.py f -/\ndef f (n : Nat) : Nat := n + 1\n\ndef f.inputs : List Nat := [0, 1, 2, 7]\n\ndef exact (n : Nat) : Prop := f n = n + 1\n\ndef direct : Prop := ∀ n : Nat, 0 ≤ f n\n\ndef pinned : Prop := ∀ n : Nat, 0 ≤ f n ∧ exact n\n\nend Weak\n").expect("the spec is written");
    fs::write(dir.path().join("x.py"), "def f(n):\n    return n + 1\n")
        .expect("the code is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let search = spec.weak_search(&[("Weak.f", 0)], &["Weak.direct", "Weak.pinned"]);
    let result = runner.verify(&search.lean_code, None);
    let found = read_search(&search, &result.said());
    assert_eq!(found[0], Answer::Unrefuted, "{}", result.output);
    assert!(
        matches!(&found[1], Answer::Untested { said } if said.contains("also reaches Weak.f")),
        "{}",
        result.output
    );
}

/// Every property of `text` gets an answer, and the search refutes those whose name ends in `_wrong`
/// and no other.
fn holds_to_its_names(runner: &Runner, text: &str) {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Kinds.lean");
    fs::write(&path, text).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let ids: Vec<&str> = spec.properties.iter().map(String::as_str).collect();
    let search = spec.search(&ids);
    let result = runner.verify(&search.lean_code, None);
    let wrong: Vec<String> = ids
        .iter()
        .zip(read_search(&search, &result.said()))
        .filter(|(id, answer)| match answer {
            Answer::Refuted(_) => !id.ends_with("_wrong"),
            Answer::Unrefuted => id.ends_with("_wrong"),
            _ => true,
        })
        .map(|(id, answer)| format!("{id}: {answer:?}"))
        .collect();
    assert!(wrong.is_empty(), "{}\n{}", wrong.join("\n"), result.output);
}

#[test]
fn a_search_draws_each_kind_of_type_a_spec_can_define() {
    let Some(runner) = runner() else {
        return;
    };
    let text = "namespace Kinds\n\ninductive Tree where\n  | leaf (n : Nat)\n  | node (l r : Tree)\n\ndef Tree.size : Tree → Nat\n  | .leaf _ => 1\n  | .node l r => l.size + r.size\n\ninductive Value where\n  | num (n : Nat)\n  | arr (l : List Value)\n\ndef Value.width : Value → Nat\n  | .num _ => 0\n  | .arr l => l.length\n\nmutual\ninductive Even where\n  | zero\n  | succ (o : Odd)\ninductive Odd where\n  | succ (e : Even)\nend\n\nmutual\ndef Even.count : Even → Nat\n  | .zero => 0\n  | .succ o => o.count + 1\ndef Odd.count : Odd → Nat\n  | .succ e => e.count + 1\nend\n\ninductive Fn where\n  | stop\n  | go (f : Nat → Fn)\n\ndef Fn.depth : Nat → Fn → Nat\n  | 0, _ => 0\n  | _, .stop => 0\n  | n + 1, .go f => (f n).depth n + 1\n\ninductive Color where\n  | red\n  | green\n\n@[ext] structure Store where\n  held : Nat → Bool\n  paint : Color → Nat\n\nprivate structure Cell where\n  runs : List (List Char)\n\nstructure Row where\n  cells : List Cell\n\nstructure Table where\n  rows : List Row\n\ndef near (a : Nat) := a < 3\n\ndef tree : Prop := ∀ t : Tree, 0 < t.size\ndef tree_wrong : Prop := ∀ t : Tree, t.size < 3\ndef value : Prop := ∀ v : Value, 0 ≤ v.width\ndef value_wrong : Prop := ∀ v : Value, v.width < 2\ndef mutual_ : Prop := ∀ o : Odd, o.count % 2 = 1\ndef mutual_wrong : Prop := ∀ e : Even, e.count = 0\ndef function : Prop := ∀ f : Fn, f.depth 3 ≤ 3\ndef function_wrong : Prop := ∀ f : Fn, f.depth 3 < 2\ndef store : Prop := ∀ s : Store, s.held 2 = s.held 2 ∧ s.paint .red = s.paint .red\ndef store_wrong : Prop := ∀ s : Store, s.paint .red = s.paint .green\ndef numeral_wrong : Prop := ∀ s : Store, s.held 77 = s.held 78\ndef table : Prop := ∀ t : Table, t.rows.length = t.rows.length\ndef inferred_wrong : Prop := ∀ a : Nat, near a\n\nend Kinds\n";
    holds_to_its_names(&runner, text);
}

#[test]
fn a_search_decides_a_condition_that_calls_itself() {
    let Some(runner) = runner() else {
        return;
    };
    holds_to_its_names(
        &runner,
        include_str!("../../../../tests/fixtures/search/Recursive.lean"),
    );
}

#[test]
fn a_search_draws_a_type_at_each_of_its_parameters() {
    let Some(runner) = runner() else {
        return;
    };
    holds_to_its_names(
        &runner,
        include_str!("../../../../tests/fixtures/search/Parameters.lean"),
    );
}

#[test]
fn a_search_decides_whether_an_integer_exists_between_two_bounds() {
    let Some(runner) = runner() else {
        return;
    };
    holds_to_its_names(
        &runner,
        include_str!("../../../../tests/fixtures/search/Bounded.lean"),
    );
}

#[test]
fn a_search_keeps_the_instances_a_spec_writes() {
    let Some(runner) = runner() else {
        return;
    };
    holds_to_its_names(
        &runner,
        include_str!("../../../../tests/fixtures/search/Instances.lean"),
    );
}

#[test]
fn a_search_ends_when_a_type_hides_its_lists_and_still_draws_large_numbers() {
    let Some(runner) = runner() else {
        return;
    };
    holds_to_its_names(
        &runner,
        include_str!("../../../../tests/fixtures/search/Hidden.lean"),
    );
}

#[test]
fn a_condition_that_calls_itself_too_often_costs_no_other_property_its_search() {
    let Some(runner) = runner() else {
        return;
    };
    let text = "namespace Fib\n\ndef fib : Nat → Prop\n  | 0 => True\n  | 1 => True\n  | n + 2 => fib n ∧ fib (n + 1)\n\ndef noDup : List Nat → Prop\n  | [] => True\n  | a :: rest => (∀ b ∈ rest, a ≠ b ∨ a = b) ∧ noDup rest\n\ndef pairs (l : List Nat) : Prop := ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, a + b + c < 9999 ∧ noDup l\n\ndef fib_right : Prop := ∀ n : Nat, fib n\ndef pairs_right : Prop := ∀ l : List Nat, pairs l\ndef sum_wrong : Prop := ∀ a b : Nat, a + b < 9\ndef len_wrong : Prop := ∀ l : List Nat, l.length < 3\ndef low_wrong : Prop := ∀ n : Nat, n < 60\n\nend Fib\n";
    let dir = tempfile::tempdir().expect("a temporary directory");
    let path = dir.path().join("Fib.lean");
    fs::write(&path, text).expect("the spec is written");
    let spec = LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
    let ids: Vec<&str> = spec.properties.iter().map(String::as_str).collect();
    let search = spec.search(&ids);
    let answers = read_search(&search, &runner.verify(&search.lean_code, None).said());
    assert!(
        answers[..2].iter().all(
            |answer| matches!(answer, Answer::Untested { said } if said.contains("too often"))
        ),
        "{answers:?}"
    );
    assert!(
        answers[2..]
            .iter()
            .all(|answer| matches!(answer, Answer::Refuted(_))),
        "{answers:?}"
    );
}

#[test]
fn a_search_decides_a_match_and_the_equality_of_a_type_that_lists_itself() {
    let Some(runner) = runner() else {
        return;
    };
    holds_to_its_names(
        &runner,
        include_str!("../../../../tests/fixtures/search/Matches.lean"),
    );
}

#[test]
fn a_condition_keeps_the_instance_its_spec_writes_and_gets_one_otherwise() {
    let Some(runner) = runner() else {
        return;
    };
    let own = "namespace Own\n\ndef covers (a b : Nat) : Prop := ∃ k, b = a + k\n\ninstance (a b : Nat) : Decidable (covers a b) :=\n  decidable_of_iff (a ≤ b) ⟨fun h => ⟨b - a, by omega⟩, fun ⟨_, h⟩ => by omega⟩\n\ndef total : Prop := ∀ a b : Nat, covers a b\n\ndef self : Prop := ∀ a : Nat, covers a a\n\nend Own\n";
    assert_eq!(refuted_by_the_search(&runner, own), ["Own.total"]);
    let live = "import Formal.Temporal\n\nnamespace Live\n\nstructure State where\n  n : Nat\n\ninductive Action where\n  | tick\n  | reset\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .tick => ⟨min 3 (s.n + 1)⟩\n  | .reset => ⟨0⟩\n\ndef fills : Prop := Temporal.reachable init step (fun s => s.n = 3)\n\ndef kept : Prop := ∀ s : State, (step s .tick).n = s.n + 1\n\nend Live\n";
    assert_eq!(refuted_by_the_search(&runner, live), ["Live.kept"]);
    let shapes = "namespace Shapes\n\nstructure Pair where\n  a : Nat\n  b : Nat\n\ndef Pair.ok (p : Pair) : Prop := p.a ≤ p.b\n\ndef near (a : Nat) (gap : Nat := 3) : Prop := a < gap\n\nprivate def hidden (a : Nat) : Prop := a < 4\n\ndef multi\n    (a : Nat)\n    (b : Nat) :\n    Prop :=\n  a < b\n\ndef byMatch : List Nat → Prop\n  | [] => True\n  | x :: xs => x < 5 ∧ byMatch xs\n\ndef arrow : Nat → Prop := fun n => n < 9\n\ndef dotted : Prop := ∀ p : Pair, p.ok\n\ndef defaulted : Prop := ∀ a : Nat, near a\n\ndef privately : Prop := ∀ a : Nat, hidden a\n\ndef lines : Prop := ∀ a b : Nat, multi a b\n\ndef recursion : Prop := ∀ l : List Nat, byMatch l\n\ndef arrowed : Prop := ∀ a : Nat, arrow a\n\nend Shapes\n";
    assert_eq!(
        refuted_by_the_search(&runner, shapes),
        [
            "dotted",
            "defaulted",
            "privately",
            "lines",
            "recursion",
            "arrowed"
        ]
        .map(|name| format!("Shapes.{name}"))
    );
}

const TICKS: &str = "namespace Ticks\n\ninductive Node where\n  | a\n  | b\n  deriving DecidableEq\n\nstructure State where\n  clock : Node → Nat\n\ninductive Action where\n  | send (i j : Node)\n\ndef init : State := ⟨fun _ => 0⟩\n\ndef step (s : State) : Action → State\n  | .send i j => { s with clock := fun m => if m == i then max (s.clock i) (s.clock j) + 1 else s.clock m }\n\ndef same (s : State) : Prop := s.clock .a = s.clock .a\n\ndef small (s : State) : Prop := s.clock .a < 3\n\nend Ticks\n";

#[test]
fn a_search_ends_on_a_state_that_holds_a_function_which_reads_itself_twice() {
    let Some(runner) = runner() else {
        return;
    };
    let state = "structure State where\n  clock : Node → Nat\n";
    let init = "⟨fun _ => 0⟩";
    let wrapped = TICKS
        .replace("{ s with clock := fun m =>", ".mk (fun m =>")
        .replace(" }\n", ")\n");
    let shapes = [
        ("a structure", TICKS.to_string()),
        (
            "an abbreviation",
            TICKS.replace(state, "structure Core where\n  clock : Node → Nat\n\nabbrev State := Core\n"),
        ),
        (
            "a definition",
            TICKS
                .replace(state, "def State := Node → Nat\n\ndef State.clock (s : State) : Node → Nat := s\n")
                .replace(init, "fun _ => 0")
                .replace("{ s with clock := fun m =>", "fun m =>")
                .replace(" }\n", "\n"),
        ),
        ("a type with `BEq` only", TICKS.replace("deriving DecidableEq", "deriving BEq, Repr")),
        (
            "a field that needs another field",
            TICKS
                .replace(state, "structure State where\n  n : Nat\n  f : Fin (n + 1) → Nat\n  clock : Node → Nat\n")
                .replace(init, "⟨1, fun _ => 0, fun _ => 0⟩"),
        ),
        (
            "a proof about another field",
            TICKS
                .replace(state, "structure State where\n  up : Node → Nat\n  ok : up .a = 0\n  clock : Node → Nat\n")
                .replace(init, "⟨fun _ => 0, rfl, fun _ => 0⟩"),
        ),
        (
            "an inductive type",
            wrapped
                .replace(state, "inductive State where\n  | off\n  | mk (clock : Node → Nat)\n\ndef State.clock : State → Node → Nat\n  | .off => fun _ => 0\n  | .mk f => f\n")
                .replace(init, ".off"),
        ),
        (
            "an option",
            TICKS
                .replace(state, "structure State where\n  row : Option (Node → Nat)\n\ndef State.clock (s : State) : Node → Nat := match s.row with | some f => f | none => fun _ => 0\n")
                .replace(init, "⟨some (fun _ => 0)⟩")
                .replace("{ s with clock := fun m =>", "⟨some (fun m =>")
                .replace(" }\n", ")⟩\n"),
        ),
        (
            "a list",
            TICKS
                .replace(state, "structure State where\n  row : List (Node → Nat)\n\ndef State.clock (s : State) : Node → Nat := s.row.headD (fun _ => 0)\n")
                .replace(init, "⟨[fun _ => 0]⟩")
                .replace("{ s with clock := fun m =>", "⟨[fun m =>")
                .replace(" }\n", "]⟩\n"),
        ),
        (
            "a sum",
            TICKS
                .replace(state, "structure State where\n  row : Sum (Node → Nat) Nat\n\ndef State.clock (s : State) : Node → Nat := match s.row with | .inl f => f | .inr n => fun _ => n\n")
                .replace(init, "⟨.inl (fun _ => 0)⟩")
                .replace("{ s with clock := fun m =>", "⟨.inl (fun m =>")
                .replace(" }\n", ")⟩\n"),
        ),
        (
            "an equality that Lean cannot run",
            TICKS
                .replace("namespace Ticks", "open Classical\n\nnamespace Ticks")
                .replace(state, "structure Id where\n  f : Nat → Nat\n\ninstance : BEq Id := ⟨fun x y => x.f 0 == y.f 0⟩\n\nstructure State where\n  held : Id → Nat\n\ndef State.clock (s : State) (n : Node) : Nat := s.held ⟨fun _ => match n with | .a => 0 | .b => 1⟩\n")
                .replace("def step (s : State) : Action → State\n  | .send i j => { s with clock := fun m => if m == i then max (s.clock i) (s.clock j) + 1 else s.clock m }", "def step (s : State) : Action → State\n  | .send _ _ => ⟨fun m => if m == ⟨fun _ => 0⟩ then s.held m + 1 else s.held m⟩"),
        ),
        (
            "a spec that takes the name",
            TICKS.replace("def same", "def run.formal_kept (_ : List Action) : State := ⟨fun _ => 9⟩\n\ndef same"),
        ),
    ];
    let dir = tempfile::tempdir().expect("a temporary directory");
    for (at, (shape, text)) in shapes.iter().enumerate() {
        let path = dir.path().join(format!("Ticks{at}.lean"));
        fs::write(&path, text).expect("the spec is written");
        let spec =
            LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads");
        let search = spec.search(&["Ticks.same.always", "Ticks.small.always"]);
        let result = runner.verify(&search.lean_code, Some(Duration::from_secs(20)));
        let answers = read_search(&search, &result.said());
        assert!(
            matches!(&answers[..], [Answer::Unrefuted, Answer::Refuted(found)] if !found.counterexample.concat().contains(":= []")),
            "{shape}: {answers:?}: {}",
            result.output
        );
    }
}
