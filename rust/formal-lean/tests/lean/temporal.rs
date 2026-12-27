//! The library of temporal properties, and the loops and ranks behind it.

use super::*;

#[test]
fn the_search_for_a_fair_loop_agrees_with_each_set_of_states_tried_in_turn() {
    let Some(runner) = runner() else { return };
    let loops = include_str!("../../../../tests/fixtures/fairness/loops.lean");
    let result = runner.verify(loops, Some(Duration::from_mins(1)));
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed().concat();
    assert!(printed.ends_with(", wrong 0\n"), "{printed}");
    assert!(
        !printed.contains("found 0,") && !printed.contains("none 0,"),
        "{printed}"
    );
}

#[test]
fn the_temporal_library_holds_beside_mathlib() {
    let Some(runner) = runner() else { return };
    let code = concat!(
        "import Mathlib\n",
        include_str!("../../../formal-core/lean/Temporal.lean"),
        include_str!("../../../formal-core/lean/Table.lean"),
        include_str!("../../../formal-core/lean/Ranked.lean"),
        include_str!("../../../formal-core/lean/Closed.lean")
    );
    let result = runner.verify(code, Some(Duration::from_mins(1)));
    assert!(result.success, "{:?}", result.errors);
}

#[test]
fn a_table_closes_a_machine_only_when_it_holds_every_step_and_the_invariant() {
    let Some(runner) = runner() else { return };
    let code = concat!(
        include_str!("../../../formal-core/lean/Table.lean"),
        include_str!("../../../formal-core/lean/Closed.lean"),
        "open Temporal\n",
        "def step (s : Nat) (up : Bool) : Nat := if up && s != 2 then s + 1 else s\n",
        "def table (rows : List (Nat × List Nat)) : Table (Nat × List Nat) :=\n",
        "  match rows with\n",
        "  | [a, b, c] => .node (.node .leaf b .leaf) a (.node .leaf c .leaf)\n",
        "  | [a, b] => .node (.node .leaf b .leaf) a .leaf\n",
        "  | _ => .leaf\n",
        "def closes (p : Nat → Prop) [DecidablePred p] (rows : List (Nat × List Nat)) : Bool :=\n",
        "  Temporal.closed 0 step p [true, false] (table rows)\n",
        "example : closes (· < 3) [(0, [1, 0]), (1, [2, 1]), (2, [2, 2])] = true := by decide\n",
        "example : closes (· < 2) [(0, [1, 0]), (1, [2, 1]), (2, [2, 2])] = false := by decide\n",
        "example : closes (· < 3) [(1, [1, 0]), (1, [2, 1]), (2, [2, 2])] = false := by decide\n",
        "example : closes (· < 2) [(0, [1, 0]), (1, [1, 1])] = false := by decide\n",
        "example : closes (· < 2) [(0, [1, 0]), (1, [2, 1])] = false := by decide\n",
        "example : closes (· < 1) [(0, [0, 0]), (0, [0, 0])] = false := by decide\n",
        "example : closes (· < 2) [(0, [1, 0]), (1, [])] = false := by decide\n",
        "example : closes (· < 3) [] = false := by decide\n",
    );
    let result = runner.verify(code, Some(Duration::from_mins(1)));
    assert!(result.success, "{:?}", result.errors);
}

#[test]
fn each_random_graph_has_a_fair_loop_or_ranks_that_the_checker_accepts() {
    let Some(runner) = runner() else { return };
    let graphs = include_str!("../../../../tests/fixtures/fairness/ranks.lean");
    let code = graphs.replacen(
        "import FormalWalk\n",
        concat!(
            "import FormalWalk\n",
            include_str!("../../../formal-core/lean/Temporal.lean"),
            include_str!("../../../formal-core/lean/Table.lean"),
            include_str!("../../../formal-core/lean/Ranked.lean")
        ),
        1,
    );
    let result = runner.verify(&code, Some(Duration::from_mins(1)));
    assert!(result.success, "{:?}", result.errors);
    let printed = result.printed().concat();
    assert!(printed.ends_with(", wrong 0\n"), "{printed}");
    for none in ["ranked 0,", "nested 0,", "deeper 0,", "looping 0,"] {
        assert!(!printed.contains(none), "{printed}");
    }
}
