//! The export of a proof, and its replay in con-ron.

use formal_lean::{
    env::Env,
    paths::Paths,
    run::{
        Answer,
        Doppio,
    },
};

use super::*;

#[test]
fn the_full_export_is_the_one_lean_s_exporter_writes() {
    let Some(runner) = runner() else {
        return;
    };
    let compared = runner.verify(
        "import FormalCheck\n\n\
         theorem Small.two : 2 + 2 = 4 := rfl\n\
         theorem Small.quot : Nonempty (Quot (fun (_ _ : Nat) => True)) := ⟨Quot.mk _ 3⟩\n\
         theorem Small.text : \"ab\".length = 2 := by decide\n\
         open Lean Elab Command in\n\
         #eval show CommandElabM Unit from do\n  \
           let env ← getEnv\n  \
           for root in [`Small.two, `Small.quot, `Small.text] do\n    \
             let ours ← FormalCheck.fullExport env.toKernelEnv [root]\n    \
             let buffer ← IO.mkRef {}\n    \
             IO.withStdout (IO.FS.Stream.ofBuffer buffer) (LeanExport.dumpEnv env (some [root]))\n    \
             unless ours == String.fromUTF8! (← buffer.get).data do\n      \
               throwError s!\"{root} differs\"\n",
        None,
    );
    assert!(compared.success, "{:?}", compared.errors);
}

#[test]
fn con_ron_accepts_a_true_export_and_refuses_a_changed_one() {
    let Some(runner) = runner() else {
        return;
    };
    let replay = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/replay");
    let read = |name: &str| fs::read_to_string(replay.join(name)).expect("the fixture is readable");
    let timeout = Duration::from_secs(30);
    for (true_export, changed, at) in [
        ("two.ndjson", "five.ndjson", "Small.two"),
        ("projection.ndjson", "other.ndjson", "Other.n"),
    ] {
        assert_eq!(runner.independent(&read(true_export), timeout), None);
        let refused = runner
            .independent(&read(changed), timeout)
            .expect("con-ron refuses the changed export");
        assert!(
            refused.starts_with("con-ron, a kernel written apart from Lean's, refuses it: ")
                && refused.contains(at),
            "{refused}"
        );
    }
}

#[test]
fn con_ron_replays_a_proof_about_each_built_in_operation_on_nat() {
    let Some(runner) = runner() else {
        return;
    };
    for operation in [
        "add",
        "sub",
        "mul",
        "pow",
        "gcd",
        "div",
        "mod",
        "beq",
        "ble",
        "land",
        "lor",
        "xor",
        "shiftLeft",
        "shiftRight",
        "log2",
    ] {
        let passed = runner.check(
            &format!("theorem t : Nat.{operation} = Nat.{operation} := rfl\n"),
            None,
        );
        assert!(passed.success, "{operation}: {passed:?}");
        let rechecked = runner.recheck(passed, None, None);
        assert!(rechecked.success, "{operation}: {:?}", rechecked.errors);
    }
}

fn doppio() -> Option<Doppio> {
    let env = Env::process();
    Doppio::resolve(&env, &Paths::resolve(&env))
}

#[test]
fn doppio_accepts_a_true_export_and_refuses_a_changed_one() {
    let (Some(runner), Some(doppio)) = (runner(), doppio()) else {
        return;
    };
    let replay = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/replay");
    for (name, answer) in [
        ("two.ndjson", Answer::Accepted),
        ("five.ndjson", Answer::Refused),
        ("projection.ndjson", Answer::Accepted),
        ("other.ndjson", Answer::Refused),
    ] {
        let export = fs::read_to_string(replay.join(name)).expect("the fixture is readable");
        let said = runner.doppio_answer(&doppio, &export, Duration::from_secs(30));
        assert_eq!(said, answer, "{name}");
    }
}

#[test]
fn doppio_accepts_a_proof_that_uses_mathlib() {
    let (Some(runner), Some(_)) = (runner(), doppio()) else {
        return;
    };
    let passed = runner.check(
        "import Mathlib\n\ntheorem t (a b : ℤ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring\n",
        None,
    );
    assert!(passed.success, "{passed:?}");
    let rechecked = runner.recheck(passed, None, None);
    assert!(rechecked.success, "{:?}", rechecked.errors);
    assert_eq!(runner.undecided(), Vec::<String>::new());
}
