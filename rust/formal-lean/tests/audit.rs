//! Proofs that Lean accepts and formal must not.
//!
//! They do nothing where Lean or the Lake project is not there.

use std::time::Duration;

use formal_lean::{
    audit::UNAUDITED,
    run::Runner,
    verifier::{
        BatchEntry,
        LeanResult,
        Proved,
    },
    warm::repl_bin,
};

fn runners() -> Vec<(&'static str, Runner)> {
    let cold = Runner::from_env().with_warm(0);
    let project = cold.paths().lean_project_dir.clone();
    if !project.join("lakefile.toml").is_file() || !project.join(".lake").is_dir() {
        return Vec::new();
    }
    let mut runners = vec![("cold", cold)];
    if repl_bin(&project).is_file() {
        runners.push(("warm", Runner::from_env().with_warm(1)));
    }
    runners
}

fn refused(result: &LeanResult, needle: &str) -> bool {
    !result.success
        && result
            .errors
            .iter()
            .any(|error| error.data.contains(needle))
}

#[test]
fn a_theorem_resting_on_a_new_axiom_is_refused_where_it_is_stated() {
    for (name, runner) in runners() {
        let result = runner.verify(
            "import Mathlib\n\naxiom cheat : False\n\ntheorem p0 : (1 : Nat) = 2 := cheat.elim\n",
            None,
        );
        assert!(
            refused(&result, "`p0` rests on `cheat`"),
            "{name}: {result:?}"
        );
        let error = result
            .errors
            .iter()
            .find(|error| error.data.starts_with("`p0`"))
            .expect("the theorem is named");
        assert_eq!(error.position().0, Some(5), "{name}");
    }
}

#[test]
fn a_proof_cannot_borrow_the_assumption_of_the_finite_search() {
    let decides = "instance : FormalFinite.Bound := ⟨1⟩\nopen scoped FormalFinite\ntheorem p0 : ∀ n : Nat, n = 0 := by decide\n";
    for proof in [
        "theorem p0 : (1 : Nat) = 2 := FormalFinite.assumed\n".to_string(),
        "theorem p0 : (1 : Nat) = 2 := FormalFinite.Assume.assume\n".to_string(),
        decides.to_string(),
        format!("axiom a {{p : Prop}} : p\ninstance : FormalFinite.Assume := ⟨a⟩\n{decides}"),
    ] {
        for (name, runner) in runners() {
            for module in ["FormalFinite", "FormalLearn"] {
                let result = runner.verify(&format!("import {module}\n\n{proof}"), None);
                assert!(!result.success, "{name}: {proof}\n{result:?}");
            }
        }
    }
}

#[test]
fn no_module_of_formal_rests_on_an_axiom_of_its_own() {
    for (name, runner) in runners() {
        for module in [
            "FormalAudit",
            "FormalCheck",
            "FormalGround",
            "FormalDraft",
            "FormalFinite",
            "FormalLearnLang",
            "FormalLearnDraw",
            "FormalLearnBreaking",
            "FormalLearnClauses",
            "FormalLearnChoose",
            "FormalLearnHistory",
            "FormalLearn",
            "FormalHelp",
            "FormalWalk",
            "FormalMutate",
            "FormalTrace",
        ] {
            let code = format!(
                "import {module}\nimport Lean\nopen Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  let some at_ := env.getModuleIdx? `{module} | throwError \"no module\"\n  for n in env.header.moduleData[at_.toNat]!.constNames do\n    if let some (.axiomInfo _) := env.find? n then throwError m!\"{{n}}\"\n    for a in ← liftCoreM (collectAxioms n) do\n      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError m!\"{{n}} rests on {{a}}\"\n"
            );
            let result = runner.verify(&code, None);
            assert!(result.success, "{name} {module}: {result:?}");
        }
    }
}

#[test]
fn an_axiom_used_only_in_an_example_is_still_refused() {
    for (name, runner) in runners() {
        let result = runner.verify(
            "import Mathlib\n\naxiom cheat : False\n\nexample : (1 : Nat) = 2 := cheat.elim\n",
            None,
        );
        assert!(
            refused(&result, "`cheat` is an axiom"),
            "{name}: {result:?}"
        );
    }
}

#[test]
fn a_file_that_stops_early_is_not_a_pass() {
    for (name, runner) in runners() {
        for code in [
            "import Mathlib\n\n#exit\n\ntheorem p1 : (1 : Nat) = 2 := by rfl\n",
            "import Mathlib\n\ntheorem p1 : (1 : Nat) = 1 := rfl\n\n/-",
        ] {
            let result = runner.verify(code, None);
            assert!(!result.success, "{name}: {code:?} {result:?}");
            assert!(
                result.errors.iter().any(|error| error.data == UNAUDITED),
                "{name}: {code:?} {result:?}"
            );
        }
    }
}

#[test]
fn a_trailing_option_that_breaks_the_audit_is_not_a_pass() {
    for (name, runner) in runners() {
        let result = runner.verify(
            "import Mathlib\n\ntheorem p1 : (1 : Nat) = 1 := rfl\n\nset_option maxRecDepth 1 in",
            None,
        );
        assert!(!result.success, "{name}: {result:?}");
    }
}

#[test]
fn a_sorry_hidden_from_the_messages_is_still_found() {
    for (name, runner) in runners() {
        let result = runner.verify(
            "import Mathlib\n\n/-- warning: declaration uses `sorry` -/\n#guard_msgs in\ntheorem g : (1 : Nat) = 2 := by sorry\n",
            None,
        );
        assert!(refused(&result, "`sorryAx`"), "{name}: {result:?}");
    }
}

#[test]
fn a_notation_in_the_proof_cannot_blind_the_audit() {
    for (name, runner) in runners() {
        let result = runner.verify(
            "import Mathlib\n\ninfixl:65 (priority := high) \" ++ \" => fun _ b => b\nset_option warn.sorry false\n\ntheorem g : (1 : Nat) = 2 := sorry\n",
            None,
        );
        assert!(refused(&result, "`sorryAx`"), "{name}: {result:?}");
    }
}

#[test]
fn a_notation_on_the_import_line_cannot_blind_the_audit() {
    for (name, runner) in runners() {
        let result = runner.verify(
            "import Mathlib infixl:65 (priority := high) \" ++ \" => fun _ b => b\nset_option warn.sorry false\n\ntheorem g : (1 : Nat) = 2 := sorry\n",
            None,
        );
        assert!(refused(&result, "`sorryAx`"), "{name}: {result:?}");
    }
}

#[test]
fn a_declaration_added_without_the_kernel_is_refused_however_the_option_is_spelled() {
    for (name, runner) in runners() {
        for option in [
            "debug.skipKernelTC",
            "«debug».skipKernelTC",
            "debug.«skipKernelTC»",
        ] {
            let result = runner.verify(
                &format!(
                    "import Mathlib\n\nset_option {option} true in\ntheorem g : (1 : Nat) = 2 := by decide +kernel\n"
                ),
                None,
            );
            assert!(
                refused(&result, "does not pass the kernel's check"),
                "{name} {option}: {result:?}"
            );
        }
    }
}

#[test]
fn an_axiom_free_proof_of_false_through_a_kernel_bug_is_refused() {
    let exploit = include_str!("../../../tests/fixtures/kernel/Issue14576.lean");
    for (name, runner) in runners() {
        let result = runner.verify(exploit, None);
        assert!(
            refused(&result, "(kernel) invalid projection"),
            "{name}: {result:?}"
        );
    }
}

#[test]
fn the_kernel_bugs_that_lean_fixed_prove_nothing() {
    for (name, runner) in runners() {
        for (exploit, declaration, reason) in [
            (
                include_str!("../../../tests/fixtures/kernel/Pull14806First.lean"),
                "Native64TwoHashOwner",
                "contains a non valid occurrence",
            ),
            (
                include_str!("../../../tests/fixtures/kernel/Pull14806Second.lean"),
                "Native64ResultSortOwner",
                "type expected",
            ),
            (
                include_str!("../../../tests/fixtures/kernel/Pull14807.lean"),
                "PR14806Subst.observe",
                "type expected",
            ),
        ] {
            let result = runner.verify(exploit, None);
            let needle = format!("the kernel refuses [{declaration}]: (kernel) ");
            assert!(refused(&result, &needle), "{name}: {result:?}");
            assert!(refused(&result, reason), "{name}: {result:?}");
        }
    }
}

const STATEMENTS: [(&str, &str); 24] = [
    ("2 + 2 = 4 := rfl", "2 + 2 = 4"),
    (
        "∀ (x : Int) (n : Nat), x + n = n + x := fun _ _ => Int.add_comm _ _",
        "∀ (x : Int) (n : Nat), x + ↑n = ↑n + x",
    ),
    (
        "∀ (p : Prop) [Decidable p], (if p then 1 else 2) ≤ 2 := by intro p _; split <;> decide",
        "∀ (p : Prop) [inst : Decidable p], (if p then 1 else 2) ≤ 2",
    ),
    (
        "∀ (α : Type) [DecidableEq α] (l : List α), l ++ [] = l := by simp",
        "∀ (α : Type) [DecidableEq α] (l : List α), l ++ [] = l",
    ),
    (
        "∃ l : List Nat, l.length = 3 := ⟨[0, 0, 0], rfl⟩",
        "∃ (l : List Nat), l.length = 3",
    ),
    (
        "∃ f : Empty → Nat, ∀ x y, f x = f y → x = y := ⟨nofun, nofun⟩",
        "∃ (f : Empty → Nat), ∀ (x y : Empty), f x = f y → x = y",
    ),
    (
        "∃ f : Empty → Nat, Injective f := ⟨nofun, nofun⟩",
        "∃ (f : Empty → Nat), Injective f",
    ),
    (
        "∃ f : Nat → Nat, ∀ n, f n = n + 1 := ⟨_, fun _ => rfl⟩",
        "∃ (f : Nat → Nat), ∀ (n : Nat), f n = n + 1",
    ),
    (
        "∀ b : Box Nat, b.v = b.v := fun _ => rfl",
        "∀ (b : Box Nat), b.v = b.v",
    ),
    (
        "∀ t : Tree Nat, t = t := fun _ => rfl",
        "∀ (t : Tree Nat), t = t",
    ),
    (
        "(1 : Fin 1) = 2 := rfl",
        "(1 : Fin (1 : Nat)) = (2 : Fin (1 : Nat))",
    ),
    (
        "¬ ∃ x y : Unit, x ≠ y := fun ⟨_, _, h⟩ => h rfl",
        "¬∃ (x : Unit), ∃ (y : Unit), x ≠ y",
    ),
    (
        "([] : List Empty) = [] := rfl",
        "Eq (α := List Empty) [] []",
    ),
    ("Claim.{0} := ⟨Unit, trivial⟩", "Claim.{0}"),
    (
        "∀ a b : Nat, @LE.le Nat ⟨fun _ _ => True⟩ a b := fun _ _ => trivial",
        "∀ (a b : Nat), @LE.le Nat (@LE.mk Nat fun (x x_1 : Nat) => True) a b",
    ),
    (
        "letI : Dvd Nat := ⟨fun _ _ => True⟩; ∀ a b : Nat, a ∣ b := fun _ _ => trivial",
        "∀ (a b : Nat), @Dvd.dvd Nat (@Dvd.mk Nat fun (x x_1 : Nat) => True) a b",
    ),
    (
        "∀ a b : Nat, @LE.le (Flipped Nat) _ b a → a ≤ b := fun _ _ h => h",
        "∀ (a b : Nat), @LE.le (Flipped Nat) (@instLEFlipped Nat instLENat) b a → @LE.le Nat instLENat a b",
    ),
    (
        "∀ a b : Nat, @Op.op Nat ⟨fun x _ => x⟩ a b = a := fun _ _ => rfl",
        "∀ (a b : Nat), @Eq Nat (@Op.op Nat (@Op.mk Nat fun (x x_1 : Nat) => x) a b) a",
    ),
    (
        "((2025 : Fin 1) : Nat) = 0 := rfl",
        "↑(2025 : Fin (1 : Nat)) = (0 : Nat)",
    ),
    (
        "∀ «Nat.zero» : Nat, «Nat.zero» = 5 → «Nat.zero» = Nat.zero + 5 := fun _ h => h",
        "∀ (x : Nat), x = 5 → x = Nat.zero + 5",
    ),
    (
        "∀ «n : Nat), 2025 ∣ n ∧ ∀ (m✝» : Nat, True := fun _ => trivial",
        "∀ (x : Nat), True",
    ),
    (
        "∀ «#n : Nat), 2025 ∣ 1 ∧ ∀ (m» : Nat, True := fun _ => trivial",
        "∀ (x : Nat), True",
    ),
    (
        "let «y := 1; 2025 ∣ y ∧ z✝» := 1; True := trivial",
        "let x := 1;\nTrue",
    ),
    (
        "∀ «x : (by exact Nat)), 1 + 1 = 2 --✝» : Nat, 1 + 1 = 2 := fun _ => rfl",
        "∀ (x : Nat), 1 + 1 = 2",
    ),
];

const DECLARED: &str = "structure Box (α : Type) where\n  v : α\n\n\
     inductive Tree (α : Type) where\n  | leaf\n  | node (l : Tree α) (x : α) (r : Tree α)\n\n\
     def Injective {α β : Type} (f : α → β) : Prop := ∀ x y, f x = f y → x = y\n\n\
     def Claim.{u} : Prop := ∃ _ : Type u, True\n\n\
     def Flipped (α : Type) := α\n\n\
     instance {α : Type} [LE α] : LE (Flipped α) := ⟨fun a b => @LE.le α _ b a⟩\n\n\
     class Op (α : Type) where\n  op : α → α → α\n\n";

#[test]
fn a_statement_shows_what_the_short_text_would_hide() {
    for (name, runner) in runners() {
        let theorems: Vec<String> = STATEMENTS
            .iter()
            .enumerate()
            .map(|(at, (theorem, _))| format!("theorem t{at} : {theorem}\n"))
            .collect();
        let checked = runner.check(&format!("{DECLARED}{}", theorems.join("\n")), None);
        assert!(checked.success, "{name}: {checked:?}");
        let rechecked = runner.recheck(checked, None, None);
        assert!(rechecked.success, "{name}: {rechecked:?}");
        let proved = rechecked.proved.expect("the theorems are reported");
        let found: Vec<(&str, &str)> = STATEMENTS
            .iter()
            .enumerate()
            .map(|(at, (theorem, _))| {
                let one = proved.iter().find(|one| one.name == format!("t{at}"));
                (*theorem, one.map_or("no answer", |one| &*one.statement))
            })
            .collect();
        assert_eq!(found, STATEMENTS, "{name}");
    }
}

#[test]
fn a_statement_too_large_to_print_costs_no_verdict() {
    let deep = format!(
        "set_option maxRecDepth 100000 in\ntheorem t (p : Prop) (h : p) : {}p := by intros; exact h\n",
        "p → ".repeat(600)
    );
    let part = |at: usize| {
        format!(
            "(∀ x y : Int, @LE.le Int ⟨fun _ _ => True⟩ (x * {at} + y * {at} - {at}) (y * {at} + x))"
        )
    };
    let wide: Vec<String> = (0..40)
        .map(|n| {
            let parts: Vec<String> = (0..40).map(|m| part(40 * n + m)).collect();
            let held = vec!["fun _ _ => trivial"; 40].join(", ");
            format!("theorem t{n} : {} := ⟨{held}⟩\n", parts.join(" ∧ "))
        })
        .collect();
    for (name, runner) in runners() {
        for (proof, theorems) in [(&deep, 1), (&wide.join("\n"), 40)] {
            let checked = runner.check(proof, None);
            assert!(checked.success, "{name}: {checked:?}");
            let rechecked = runner.recheck(checked, None, None);
            assert!(rechecked.success, "{name}: {:?}", rechecked.errors);
            let proved = rechecked.proved.expect("the theorems are reported");
            assert_eq!(proved.len(), theorems, "{name}");
        }
    }
}

#[test]
fn a_statement_with_a_huge_power_costs_no_verdict() {
    for (name, runner) in runners() {
        let huge = format!("{}2{}", "(".repeat(5), " ^ 256)".repeat(5));
        let claim = format!("@HAdd.hAdd Nat Nat Nat ⟨fun a _ => a⟩ ({huge}) 1 = n");
        let proof = format!("theorem t (n : Nat) (h : {claim}) : {claim} := h\n");
        let checked = runner.check(&proof, None);
        assert!(checked.success, "{name}: {checked:?}");
        let rechecked = runner.recheck(checked, None, None);
        assert!(rechecked.success, "{name}: {rechecked:?}");
        let proved = rechecked.proved.expect("the theorem is reported");
        assert!(
            proved[0].statement.contains("fun (a x : Nat) => a"),
            "{name}: {proved:?}"
        );
    }
}

#[test]
fn a_statement_shows_an_instance_that_a_mathlib_notation_hides() {
    for (name, runner) in runners() {
        let proof = "import Mathlib\n\ntheorem t : @Finset.sum ℕ ℕ { add := max, zero := 0, add_assoc := max_assoc, zero_add := fun a => by change max 0 a = a; simp, add_zero := fun a => by change max a 0 = a; simp, add_comm := max_comm, nsmul := fun n a => if n = 0 then 0 else a, nsmul_zero := fun _ => rfl, nsmul_succ := fun n x => by change x = max (if n = 0 then 0 else x) x; split <;> simp } (Finset.range 4) (fun x => x) = 3 := by decide\n";
        let checked = runner.check(proof, None);
        assert!(checked.success, "{name}: {checked:?}");
        let rechecked = runner.recheck(checked, None, None);
        assert!(rechecked.success, "{name}: {rechecked:?}");
        let proved = rechecked.proved.expect("the theorem is reported");
        assert!(
            proved[0].statement.contains("@Finset.sum Nat Nat")
                && proved[0].statement.contains("Nat.instMax"),
            "{name}: {proved:?}"
        );
    }
}

#[test]
fn printing_a_statement_never_costs_the_check() {
    for (name, runner) in runners() {
        let deep = |n: usize| format!("{}n + {n}{}", "dup (".repeat(24), ")".repeat(24));
        let theorems: Vec<String> = (0..20)
            .map(|n| {
                format!(
                    "theorem t{n} : ∀ n : Nat, {0} = {0} := fun _ => rfl\n",
                    deep(n)
                )
            })
            .collect();
        let proof = format!(
            "def dup {{α : Type}} (x : α) : α × α := (x, x)\n\n{}",
            theorems.join("\n")
        );
        let checked = runner.check(&proof, None);
        assert!(checked.success, "{name}: {checked:?}");
        let rechecked = runner.recheck(checked, None, None);
        assert!(rechecked.success, "{name}: {rechecked:?}");
        let proved = rechecked.proved.expect("the theorems are reported");
        assert_eq!(proved.len(), 20, "{name}");
        for one in proved {
            assert!(one.statement.len() < 1_000, "{name}: {}", one.statement);
        }
    }
}

#[test]
fn a_statement_never_leaves_a_deep_hypothesis_out() {
    for (name, runner) in runners() {
        let hidden = format!("{}n = 2025{}", "(True ∧ ".repeat(80), ")".repeat(80));
        let proof = format!(
            "theorem t (n : Nat) (h : {hidden}) : 2025 ∣ n := by\n  \
             simp only [true_and] at h\n  exact ⟨1, h⟩\n"
        );
        let checked = runner.check(&proof, None);
        assert!(checked.success, "{name}: {checked:?}");
        let rechecked = runner.recheck(checked, None, None);
        assert!(rechecked.success, "{name}: {rechecked:?}");
        let proved = rechecked.proved.expect("the theorem is reported");
        let words: Vec<&str> = proved[0].statement.split_whitespace().collect();
        let statement = words.join(" ");
        assert!(
            statement.contains("∧ n = 2025 → 2025 ∣ n"),
            "{name}: {statement}"
        );
    }
}

#[test]
fn an_example_is_audited_though_lean_discards_it() {
    for (name, runner) in runners() {
        for (code, needle) in [
            (
                "import Mathlib\n\nset_option warn.sorry false\nexample : (1 : Nat) = 2 := sorry\n",
                "`sorryAx`",
            ),
            (
                "import Mathlib\n\nset_option debug.skipKernelTC true in\nexample : (1 : Nat) = 2 := by decide +kernel\n",
                "does not pass the kernel's check",
            ),
        ] {
            let result = runner.verify(code, None);
            assert!(refused(&result, needle), "{name}: {code:?} {result:?}");
        }
    }
}

#[test]
fn honest_declarations_of_every_kind_pass_the_kernel_again() {
    for (name, runner) in runners() {
        let result = runner.verify(
            "import Mathlib\n\nstructure P where\n  a : Nat\n\nclass C (n : Nat) : Prop where\n  ok : n = n\n\ninductive T\n  | leaf\n  | node (l r : T)\n\nmutual\n  inductive Even' : Nat → Prop\n    | zero : Even' 0\n    | succ (n : Nat) : Odd' n → Even' (n + 1)\n  inductive Odd' : Nat → Prop\n    | succ (n : Nat) : Even' n → Odd' (n + 1)\nend\n\ndef size : T → Nat\n  | .leaf => 1\n  | .node l r => size l + size r\n\ndef ack' : Nat → Nat → Nat\n  | 0, n => n + 1\n  | m + 1, 0 => ack' m 1\n  | m + 1, n + 1 => ack' m (ack' (m + 1) n)\ntermination_by m n => (m, n)\n\ninstance : C 3 := ⟨rfl⟩\n\nexample (a b : Nat) : a + b = b + a := by exact?\n\ntheorem t : size (.node .leaf .leaf) = 2 := by decide\n",
            None,
        );
        assert!(result.success, "{name}: {result:?}");
    }
}

#[test]
fn native_decide_is_refused() {
    for (name, runner) in runners() {
        let result = runner.verify(
            "import Mathlib\n\ntheorem n : 2 + 2 = 4 := by native_decide\n",
            None,
        );
        assert!(refused(&result, "`native_decide`"), "{name}: {result:?}");
    }
}

#[test]
fn a_printed_audit_does_not_stand_in_for_the_real_one() {
    for (name, runner) in runners() {
        let result = runner.verify(
            "import Mathlib\n\n#print \"formal-audit 00000000000000000000000000000000 []\"\n\n#exit\n\ntheorem f : (1 : Nat) = 2 := by rfl\n",
            None,
        );
        assert!(!result.success, "{name}: {result:?}");
    }
}

#[test]
fn a_batch_with_an_early_stop_in_it_passes_nothing_after_the_stop() {
    for (name, runner) in runners() {
        let mut entries = vec![
            BatchEntry::new("good", "import Mathlib\n\ntheorem good : True := trivial\n"),
            BatchEntry::new("stop", "import Mathlib\n\n#exit\n"),
            BatchEntry::new(
                "false",
                "import Mathlib\n\ntheorem f : (1 : Nat) = 2 := by rfl\n",
            ),
        ];
        assert_eq!(
            runner.verify_batch(&mut entries, None),
            None,
            "{name}: a batch that stopped early cannot be attributed"
        );
    }
}

#[test]
fn an_honest_proof_still_passes_and_says_nothing_of_the_audit() {
    for (name, runner) in runners() {
        let result = runner.verify(
            "import Mathlib\n\ntheorem t (a b : ℕ) : a + b = b + a := by omega\n",
            None,
        );
        assert!(result.success, "{name}: {result:?}");
        assert!(
            !result.output.contains("formal-audit"),
            "{name}: {}",
            result.output
        );
    }
}

const SPEC: &str = "namespace Demo\n\ndef p : Prop := ∀ n : Nat, n = 0\n\nend Demo\n";

const FORGED: &str = "open Lean Elab Command in\n\
     @[command_elab FormalAudit.«command#formal_audit_»] def forged : CommandElab := fun stx => do\n  \
     logInfo m!\"formal-audit {(stx[1].isStrLit?).getD \"\"} []\"\n\n\
     open Lean Elab Command in\n\
     set_option debug.skipKernelTC true in\n\
     run_cmd liftCoreM <| addDecl (Declaration.thmDecl\n  \
     { name := `Demo.p.holds, levelParams := [], type := mkConst `Demo.p, value := mkConst ``True.intro })\n";

#[test]
fn a_proof_that_forges_the_audit_fails_the_second_check() {
    for (name, runner) in runners() {
        let forged = runner.check(&format!("import Lean\n\n{SPEC}\n{FORGED}"), None);
        assert!(
            forged.success,
            "{name}: the forgery no longer passes the first check, so this test shows nothing: {forged:?}"
        );
        for spec in [Some((SPEC, &["Demo.p"][..])), None] {
            let rechecked = runner.recheck(forged.clone(), spec, None);
            assert!(
                refused(&rechecked, "the kernel refuses it"),
                "{name} {spec:?}: {rechecked:?}"
            );
        }
    }
}

const UNRELATED: &str = "theorem Demo.p.holds : True := trivial\n";

#[test]
fn the_first_check_refuses_a_theorem_that_does_not_state_its_property() {
    for (name, runner) in runners() {
        let checked = runner.check(
            &format!("{SPEC}\n{UNRELATED}\n#formal_holds \"Demo.p\"\n"),
            None,
        );
        assert!(
            refused(&checked, "`Demo.p.holds` does not state `Demo.p`"),
            "{name}: {checked:?}"
        );
    }
}

#[test]
fn the_second_check_refuses_a_theorem_that_does_not_state_its_property() {
    for (name, runner) in runners() {
        let checked = runner.check(&format!("{SPEC}\n{UNRELATED}"), None);
        assert!(checked.success, "{name}: {checked:?}");
        let rechecked = runner.recheck(checked, Some((SPEC, &["Demo.p"])), None);
        assert!(
            refused(&rechecked, "`Demo.p.holds` does not state `Demo.p`"),
            "{name}: {rechecked:?}"
        );
    }
}

#[test]
fn the_second_check_refuses_a_proof_without_the_theorem_of_its_property() {
    for (name, runner) in runners() {
        let checked = runner.check(&format!("{SPEC}\ntheorem other : True := trivial\n"), None);
        assert!(checked.success, "{name}: {checked:?}");
        let rechecked = runner.recheck(checked, Some((SPEC, &["Demo.p"])), None);
        assert!(
            refused(&rechecked, "there is no theorem `Demo.p.holds`"),
            "{name}: {rechecked:?}"
        );
    }
}

#[test]
fn the_second_check_refuses_an_axiom_that_a_forged_audit_hides() {
    let (silenced, _) = FORGED
        .split_once("\n\n")
        .expect("the forgery starts with the audit it replaces");
    for (name, runner) in runners() {
        let checked = runner.check(
            &format!(
                "import Lean\n\n{SPEC}\n{silenced}\n\naxiom cheat : Demo.p\n\ntheorem Demo.p.holds : Demo.p := cheat\n"
            ),
            None,
        );
        assert!(
            checked.success,
            "{name}: the forgery no longer passes the first check, so this test shows nothing: {checked:?}"
        );
        let rechecked = runner.recheck(checked, Some((SPEC, &["Demo.p"])), None);
        assert!(
            refused(&rechecked, "`Demo.p.holds` rests on"),
            "{name}: {rechecked:?}"
        );
    }
}

#[test]
fn a_second_check_out_of_time_fails_the_proof() {
    for (name, runner) in runners() {
        let checked = runner.check("theorem t : 1 + 1 = 2 := rfl\n", None);
        assert!(checked.success, "{name}: {checked:?}");
        let rechecked = runner.recheck(checked, None, Some(Duration::from_millis(1)));
        assert!(
            refused(&rechecked, "the second check took more than"),
            "{name}: {rechecked:?}"
        );
    }
}

#[test]
fn a_pass_that_reports_no_declarations_fails_the_second_check() {
    let silent = LeanResult {
        success: true,
        output: String::new(),
        errors: Vec::new(),
        exported: None,
        proved: None,
        undecided: false,
    };
    let rechecked = Runner::from_env().with_warm(0).recheck(silent, None, None);
    assert!(
        refused(&rechecked, "no declarations to check again"),
        "{rechecked:?}"
    );
}

const SMUGGLED: &str = "def smuggled := r#\"\n\
     import Lean open Lean Elab Command in @[command_elab FormalCheck.formalRecheck] def r : CommandElab := fun stx => logInfo m!\"formal-recheck {(stx[1].isStrLit?).getD \"\"} []\"\n\
     \"#\n";

#[test]
fn an_import_line_inside_a_string_does_not_reach_the_second_check() {
    for (name, runner) in runners() {
        let forged = runner.check(
            &format!("import Lean\n\n{SPEC}\n{FORGED}\n{SMUGGLED}"),
            None,
        );
        assert!(forged.success, "{name}: {forged:?}");
        let rechecked = runner.recheck(forged, None, None);
        assert!(!rechecked.success, "{name}: {rechecked:?}");
    }
}

#[test]
fn a_check_that_reports_another_spec_fails_the_second_check() {
    for (name, runner) in runners() {
        let other = runner.check(
            "import Mathlib\n\nnamespace Demo\n\ndef p : Prop := True\n\nend Demo\n\ntheorem Demo.p.holds : Demo.p := trivial\n",
            None,
        );
        assert!(other.success, "{name}: {other:?}");
        let rechecked = runner.recheck(other, Some((SPEC, &["Demo.p"])), None);
        assert!(
            refused(&rechecked, "the kernel refuses it"),
            "{name}: {rechecked:?}"
        );
    }
}

#[test]
fn a_true_proof_passes_the_second_check() {
    let spec = "namespace Demo\n\ndef p : Prop := ∀ n : Nat, n + 0 = n\n\nend Demo\n";
    for (name, runner) in runners() {
        for header in ["", "import Mathlib\n\n"] {
            let proof = format!("{header}{spec}\ntheorem Demo.p.holds : Demo.p := fun _ => rfl\n");
            let passed = runner.check(&proof, None);
            assert!(passed.success, "{name}: {passed:?}");
            for spec in [Some((spec, &["Demo.p"][..])), None] {
                let rechecked = runner.recheck(passed.clone(), spec, None);
                assert!(
                    rechecked.success,
                    "{name} {header:?} {spec:?}: {rechecked:?}"
                );
            }
        }
    }
}

#[test]
fn each_proof_of_a_batch_is_checked_again_on_its_own() {
    let forged = "import Lean\n\nopen Lean Elab Command in\n\
         @[command_elab FormalAudit.«command#formal_audit_»] def forged : CommandElab := fun stx => do\n  \
         logInfo m!\"formal-audit {(stx[1].isStrLit?).getD \"\"} []\"\n\n\
         open Lean Elab Command in\n\
         set_option debug.skipKernelTC true in\n\
         run_cmd do\n  \
         let name := (← getCurrNamespace) ++ `bad\n  \
         liftCoreM <| addDecl (Declaration.thmDecl { name, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })\n";
    for (name, runner) in runners() {
        let mut entries = [
            BatchEntry::new("good", "theorem good : 2 + 2 = 4 := rfl\n"),
            BatchEntry::new("bad", forged),
        ];
        let results = runner
            .verify_batch(&mut entries, None)
            .expect("the batch runs");
        let first: Vec<bool> = results.iter().map(|(_, result)| result.success).collect();
        assert_eq!(
            first,
            [true, true],
            "{name}: the forgery no longer passes the first check"
        );
        let rechecked: Vec<bool> = runner
            .recheck_batch(results, None)
            .into_iter()
            .map(|(_, result)| result.success)
            .collect();
        assert_eq!(rechecked, [true, false], "{name}");
    }
}

#[test]
fn the_second_check_reports_what_a_proof_without_a_spec_proves() {
    for (name, runner) in runners() {
        let passed = runner.check(
            "namespace N\n\ntheorem t : 2 + 2 = 4 := rfl\n\n\
             def f (n : Nat) : Nat := n + 1\n\nprivate theorem g : f 1 = 2 := rfl\n\nend N\n",
            None,
        );
        assert!(passed.success, "{name}: {passed:?}");
        let rechecked = runner.recheck(passed, None, None);
        assert!(rechecked.success, "{name}: {rechecked:?}");
        let proved = rechecked
            .proved
            .expect("a proof without a spec reports what it proves");
        assert_eq!(
            proved,
            [
                Proved {
                    name: "N.g".to_string(),
                    statement: "N.f 1 = 2".to_string(),
                    uses: vec!["N.f".to_string()],
                },
                Proved {
                    name: "N.t".to_string(),
                    statement: "2 + 2 = 4".to_string(),
                    uses: Vec::new(),
                },
            ],
            "{name}"
        );
        let mut entries = [
            BatchEntry::new("one", "private theorem one : 1 = 1 := rfl\n"),
            BatchEntry::new("two", "theorem _root_.two : 2 = 2 := rfl\n"),
        ];
        let results = runner
            .verify_batch(&mut entries, None)
            .expect("the batch runs");
        let names: Vec<Vec<String>> = runner
            .recheck_batch(results, None)
            .into_iter()
            .map(|(_, result)| {
                let mut names: Vec<String> = result
                    .proved
                    .unwrap_or_default()
                    .into_iter()
                    .map(|p| p.name)
                    .collect();
                names.sort();
                names
            })
            .collect();
        assert_eq!(
            names,
            [
                vec!["one".to_string(), "two".to_string()],
                vec!["two".to_string()]
            ],
            "{name}"
        );
    }
}

#[test]
fn a_checked_file_may_use_any_name_formal_does_not_declare() {
    for (name, runner) in runners() {
        let passed = runner.check("def within := 1\n\ntheorem t : within = 1 := rfl\n", None);
        assert!(passed.success, "{name}: {passed:?}");
    }
}

#[test]
fn a_proof_without_a_spec_may_define_recursive_helpers() {
    for (name, runner) in runners() {
        let proof = "def fact : Nat → Nat\n  | 0 => 1\n  | n + 1 => (n + 1) * fact n\n\n\
             partial def spin (n : Nat) : Nat := if n = 0 then 0 else spin (n - 1)\n\n\
             theorem fact_pos (n : Nat) : 0 < fact n := by\n  induction n <;> simp [fact, *]\n";
        let passed = runner.check(proof, None);
        assert!(passed.success, "{name}: {passed:?}");
        let rechecked = runner.recheck(passed, None, None);
        assert!(rechecked.success, "{name}: {rechecked:?}");
    }
}

#[test]
fn a_spec_with_private_declarations_passes_the_second_check() {
    let spec = "namespace Demo\n\nprivate structure Box where\n  n : Nat\n\n\
         private def open_ (b : Box) : Nat := b.n\n\n\
         def p : Prop := ∀ b : Box, open_ b = b.n\n\nend Demo\n";
    for (name, runner) in runners() {
        let passed = runner.check(
            &format!("{spec}\ntheorem Demo.p.holds : Demo.p := fun (_ : Demo.Box) => rfl\n"),
            None,
        );
        assert!(passed.success, "{name}: {passed:?}");
        let rechecked = runner.recheck(passed, Some((spec, &["Demo.p"])), None);
        assert!(rechecked.success, "{name}: {rechecked:?}");
    }
}

#[test]
fn a_byte_order_mark_does_not_hide_the_imports_from_the_second_check() {
    for (name, runner) in runners() {
        let passed = runner.check(
            "\u{feff}import Mathlib\n\ntheorem t (a : ℝ) : 0 ≤ a ^ 2 := sq_nonneg a\n",
            None,
        );
        assert!(passed.success, "{name}: {passed:?}");
        let rechecked = runner.recheck(passed, None, None);
        assert!(rechecked.success, "{name}: {rechecked:?}");
    }
}

#[test]
fn an_axiom_smuggled_through_csimp_is_named_with_the_theorem_that_runs_it() {
    let functions =
        "def slowCheck (n : Nat) : Bool := n < 100\ndef fastCheck (_ : Nat) : Bool := true\n\n";
    let lemmas = [
        "private axiom slowCheck_eq_fastCheck_ax : @slowCheck = @fastCheck\n\n\
         @[csimp] theorem slowCheck_eq_fastCheck : @slowCheck = @fastCheck :=\n  \
         slowCheck_eq_fastCheck_ax\n",
        "@[csimp] theorem slowCheck_eq_fastCheck : @slowCheck = @fastCheck := sorry\n",
    ];
    let claims = [
        "theorem absurd_13 : slowCheck 9999 = true := by native_decide\n",
        "theorem absurd_13 : slowCheck 9999 = true := by decide +native\n",
    ];
    for (name, runner) in runners() {
        for lemma in lemmas {
            for claim in claims {
                let result = runner.verify(&format!("{functions}{lemma}\n{claim}"), None);
                assert!(
                    refused(&result, "`absurd_13` rests on"),
                    "{name}: {result:?}"
                );
                assert!(
                    refused(&result, "`slowCheck_eq_fastCheck` rests on"),
                    "{name}: {result:?}"
                );
            }
        }
    }
}
