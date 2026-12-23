//! What formal check prints on the recorded cases, held to its budget.

use std::{
    fs,
    path::{
        Path,
        PathBuf,
    },
    process::Command,
};

use formal_lean::paths::Paths;

fn fixtures() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/check")
}

fn cases() -> Vec<PathBuf> {
    let mut cases: Vec<PathBuf> = fs::read_dir(fixtures())
        .expect("the fixtures are readable")
        .map(|entry| entry.expect("an entry").path())
        .filter(|path| path.is_dir())
        .collect();
    cases.sort();
    cases
}

fn recorded(case: &Path) -> String {
    fs::read_to_string(case.join("output.txt")).expect("the case has a recorded output")
}

fn lean_is_set_up() -> bool {
    let project = Paths::from_env().lean_project_dir;
    project.join("lakefile.toml").is_file() && project.join(".lake").is_dir()
}

fn check(case: &Path, scratch: &Path) -> (String, Option<i32>) {
    let spec = fs::read_dir(case)
        .expect("the case is readable")
        .map(|entry| entry.expect("an entry").path())
        .find(|path| {
            path.extension()
                .is_some_and(|extension| extension == "lean")
        })
        .expect("the case has a spec");
    let mut command = Command::new(env!("CARGO_BIN_EXE_formal"));
    command
        .current_dir(case)
        .arg("check")
        .arg(spec.file_name().expect("a file name"))
        .env("PROOF_CACHE_DIR", scratch.join("cache"))
        .env("FORMAL_RESULTS_DIR", scratch.join("results"));
    if case.join("answers.json").is_file() {
        command.args(["--answers", "answers.json"]);
    } else if case.join("answer.py").is_file() {
        command.args(["--inputs", "inputs.json"]);
    }
    if case.join("trace.json").is_file() {
        command.args(["--trace", "trace.json"]);
    }
    let output = command.output().expect("formal runs");
    (
        String::from_utf8(output.stdout).expect("the output is text"),
        output.status.code(),
    )
}

#[test]
fn every_case_prints_what_was_recorded() {
    if !lean_is_set_up() {
        return;
    }
    let mut differences = Vec::new();
    for case in cases() {
        let scratch = tempfile::tempdir().expect("a temporary directory");
        let (got, code) = check(&case, scratch.path());
        let want = recorded(&case);
        if got != want || code != Some(1) {
            differences.push(format!(
                "{} exited {code:?}\n--- got\n{got}--- want\n{want}",
                case.display()
            ));
        }
    }
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

fn unconfined(dir: &Path) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_formal"))
        .current_dir(dir)
        .args(["check", "S.lean"])
        .env("PROOF_CACHE_DIR", dir.join("cache"))
        .env("FORMAL_RESULTS_DIR", dir.join("results"))
        .env("FORMAL_SANDBOX", "off")
        .output()
        .expect("formal runs");
    String::from_utf8(output.stdout).expect("the output is text")
}

#[test]
fn a_check_outside_the_sandbox_ends_by_saying_so_until_the_cache_answers() {
    if !lean_is_set_up() {
        return;
    }
    let dir = tempfile::tempdir().expect("a temporary directory");
    fs::write(
        dir.path().join("S.lean"),
        "namespace S\ndef two : Prop := (1 : Nat) + 1 = 2\nend S\n",
    )
    .expect("writable");
    let first = unconfined(dir.path());
    assert!(
        first.ends_with("\n! Lean ran outside the sandbox, which FORMAL_SANDBOX turns off.\n"),
        "{first}"
    );
    let again = unconfined(dir.path());
    assert!(again.starts_with("✓ S.two"), "{again}");
    assert!(!again.contains("outside the sandbox"), "{again}");
}

#[test]
fn a_refused_check_outside_the_sandbox_says_so() {
    if !lean_is_set_up() {
        return;
    }
    let dir = tempfile::tempdir().expect("a temporary directory");
    fs::write(
        dir.path().join("S.lean"),
        "namespace S\ndef p : Prop := 1 +\nend S\n",
    )
    .expect("writable");
    let output = Command::new(env!("CARGO_BIN_EXE_formal"))
        .current_dir(dir.path())
        .args(["check", "S.lean"])
        .env("PROOF_CACHE_DIR", dir.path().join("cache"))
        .env("FORMAL_SANDBOX", "off")
        .output()
        .expect("formal runs");
    let said = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{said}");
    assert!(
        said.ends_with("! Lean ran outside the sandbox, which FORMAL_SANDBOX turns off.\n"),
        "{said}"
    );
}

#[test]
fn the_budget_is_what_every_case_prints_together() {
    let budget: toml::Table = fs::read_to_string(fixtures().join("budget.toml"))
        .expect("the budget is readable")
        .parse()
        .expect("the budget is TOML");
    let budget = budget["bytes"].as_integer().expect("bytes is a number");
    let printed: usize = cases().iter().map(|case| recorded(case).len()).sum();
    let printed = i64::try_from(printed).expect("it fits");
    assert!(
        printed <= budget,
        "formal check prints {printed} bytes over the cases, above the budget of {budget}"
    );
    assert_eq!(
        printed, budget,
        "the outputs shrank to {printed} bytes: lower the budget to match"
    );
}

fn refusal(spec: &str, env: &[(&str, &Path)]) -> (String, Option<i32>) {
    let dir = tempfile::tempdir().expect("a temporary directory");
    fs::write(dir.path().join("S.lean"), spec).expect("writable");
    let mut command = Command::new(env!("CARGO_BIN_EXE_formal"));
    command
        .current_dir(dir.path())
        .args(["check", "S.lean"])
        .env("PROOF_CACHE_DIR", dir.path().join("cache"));
    for (name, value) in env {
        command.env(name, value);
    }
    let first = command.output().expect("formal runs");
    let again = command.output().expect("formal runs");
    let said = |output: &std::process::Output| String::from_utf8_lossy(&output.stderr).into_owned();
    assert_eq!(said(&first), said(&again), "the cache hid the refusal");
    (said(&again), again.status.code())
}

#[test]
fn a_spec_lean_rejects_is_refused_where_it_is_wrong() {
    if !lean_is_set_up() {
        return;
    }
    for (spec, place) in [
        ("namespace S\ndef p : Prop := 1 +\nend S\n", "S.lean:2:19"),
        (
            "namespace S\ndef good : Prop := (1 : Nat) = 1\ndef bad : Prop := undefinedThing 3\nend S\n",
            "S.lean:3:18",
        ),
        (
            "import Nope\nnamespace S\ndef p : Prop := (1 : Nat) = 1\nend S\n",
            "unknown module prefix 'Nope'",
        ),
        (
            "namespace S\ndef p : Prop := ∀ n : Nat, n < 3 => n < 5\nend S\n",
            "S.lean:2:",
        ),
    ] {
        let (said, code) = refusal(spec, &[]);
        assert_eq!(code, Some(2), "{said}");
        assert!(said.contains(place), "{said}");
        assert!(!said.contains("search path"), "{said}");
    }
}

#[test]
fn a_spec_that_reaches_its_proof_is_not_refused() {
    if !lean_is_set_up() {
        return;
    }
    let dir = tempfile::tempdir().expect("a temporary directory");
    fs::create_dir_all(dir.path().join("proofs/S")).expect("writable");
    fs::write(
        dir.path().join("S.lean"),
        "namespace S\ndef p : Prop := ∀ x : ℝ, x = x + 1\nend S\n",
    )
    .expect("writable");
    fs::write(
        dir.path().join("proofs/S/p.lean"),
        "import Mathlib\n\ntheorem S.p.holds : S.p := by\n  intro x\n  simp\n",
    )
    .expect("writable");
    let scratch = tempfile::tempdir().expect("a temporary directory");
    let (report, code) = check(dir.path(), scratch.path());
    assert_eq!(code, Some(1), "{report}");
    assert!(report.contains("proofs/S/p.lean:"), "{report}");
}

#[test]
fn a_spec_cut_off_at_its_end_is_refused_whatever_its_proof() {
    if !lean_is_set_up() {
        return;
    }
    let dir = tempfile::tempdir().expect("a temporary directory");
    fs::create_dir_all(dir.path().join("proofs/S")).expect("writable");
    fs::write(dir.path().join("S.lean"), "namespace S\ndef p : Prop :=").expect("writable");
    fs::write(
        dir.path().join("proofs/S/p.lean"),
        "theorem S.p.holds : S.p := trivial\n",
    )
    .expect("writable");
    let scratch = tempfile::tempdir().expect("a temporary directory");
    assert_eq!(check(dir.path(), scratch.path()).1, Some(2));
}

#[test]
fn an_import_in_a_proof_cannot_hide_the_spec() {
    if !lean_is_set_up() {
        return;
    }
    let dir = tempfile::tempdir().expect("a temporary directory");
    fs::create_dir_all(dir.path().join("proofs/S")).expect("writable");
    fs::write(
        dir.path().join("S.lean"),
        "namespace S\ndef p : Prop := ∃ f : Nat → Nat, ∀ n, f n < f (n + 1) ∧ f (n + 1) < f n\nend S\n",
    )
    .expect("writable");
    fs::write(
        dir.path().join("proofs/S/p.lean"),
        "import Init/-\n-/\nnamespace S\ndef p : Prop := True\ntheorem p.holds : p := trivial\nend S\n",
    )
    .expect("writable");
    let scratch = tempfile::tempdir().expect("a temporary directory");
    let (report, code) = check(dir.path(), scratch.path());
    assert_eq!(code, Some(1), "{report}");
    assert!(!report.contains("verified"), "{report}");
}

#[test]
fn a_rejected_spec_with_a_compared_function_names_its_line() {
    if !lean_is_set_up() {
        return;
    }
    let (said, code) = refusal(
        "namespace S\n/-- code: s.py f -/\ndef f (n : Nat) : Nat := undefinedThing n\ndef f.inputs : List Nat := [1]\ndef p : Prop := ∀ n, f n = n\nend S\n",
        &[],
    );
    assert_eq!(code, Some(2), "{said}");
    assert!(said.contains("S.lean:3:25"), "{said}");
}

#[test]
fn a_spec_lean_accepts_is_not_refused_for_want_of_a_proof() {
    if !lean_is_set_up() {
        return;
    }
    let spec = "namespace S\ndef p : Prop := ∀ f : Nat → Nat, ∃ n, ∀ m, f n ≤ f m\nend S\n";
    assert_eq!(refusal(spec, &[]), (String::new(), Some(1)));
}

#[test]
fn losing_lean_after_a_check_is_not_reported_as_a_missing_proof() {
    if !lean_is_set_up() {
        return;
    }
    let dir = tempfile::tempdir().expect("a temporary directory");
    fs::write(
        dir.path().join("S.lean"),
        "namespace S\ndef easy : Prop := (1 : Nat) = 1\ndef p : Prop := ∀ f : Nat → Nat, ∃ n, ∀ m, f n ≤ f m\nend S\n",
    )
    .expect("writable");
    let scratch = tempfile::tempdir().expect("a temporary directory");
    assert_eq!(check(dir.path(), scratch.path()).1, Some(1));
    assert_eq!(check(dir.path(), scratch.path()).1, Some(1));
    let nowhere = Path::new("/nonexistent");
    let output = Command::new(env!("CARGO_BIN_EXE_formal"))
        .current_dir(dir.path())
        .args(["check", "S.lean"])
        .env("PROOF_CACHE_DIR", scratch.path().join("cache"))
        .env("PATH", nowhere)
        .env("ELAN_HOME", nowhere)
        .env("FORMAL_SANDBOX", "off")
        .output()
        .expect("formal runs");
    assert_eq!(output.status.code(), Some(2));
}

#[test]
fn without_lean_the_check_names_the_setup_rather_than_a_missing_proof() {
    let nowhere = Path::new("/nonexistent");
    let home = tempfile::tempdir().expect("a temporary directory");
    let (said, code) = refusal(
        "namespace S\ndef p : Prop := (1 : Nat) = 1\nend S\n",
        &[
            ("PATH", nowhere),
            ("ELAN_HOME", nowhere),
            ("FORMAL_HOME", home.path()),
            ("LEAN_PROJECT_DIR", home.path()),
            ("FORMAL_SANDBOX", Path::new("off")),
        ],
    );
    assert_eq!(code, Some(2), "{said}");
    assert!(said.contains("formal setup"), "{said}");
}

#[test]
fn every_machine_gets_the_recorded_result() {
    if !lean_is_set_up() {
        return;
    }
    let machines = fixtures().join("../machines");
    let results: toml::Table = fs::read_to_string(machines.join("results.toml"))
        .expect("the results are readable")
        .parse()
        .expect("the results are TOML");
    let mut written: Vec<String> = fs::read_dir(&machines)
        .expect("the machines are readable")
        .map(|entry| entry.expect("an entry").path())
        .filter(|path| path.extension().is_some_and(|kind| kind == "lean"))
        .filter_map(|path| Some(path.file_stem()?.to_str()?.to_string()))
        .collect();
    written.sort();
    assert_eq!(written, results.keys().cloned().collect::<Vec<_>>());
    for (name, result) in &results {
        let scratch = tempfile::tempdir().expect("a temporary directory");
        let output = Command::new(env!("CARGO_BIN_EXE_formal"))
            .current_dir(&machines)
            .args(["check", &format!("{name}.lean")])
            .env("PROOF_CACHE_DIR", scratch.path().join("cache"))
            .env("FORMAL_RESULTS_DIR", scratch.path().join("results"))
            .output()
            .expect("formal runs");
        let report = String::from_utf8_lossy(&output.stdout).into_owned();
        let found = |start: &str, end: &str| -> Vec<String> {
            report
                .lines()
                .filter_map(|line| line.strip_prefix(&format!("{start} {name}.")))
                .filter_map(|line| line.split_once(end))
                .map(|(id, _)| id.trim_end_matches(".always").to_string())
                .collect()
        };
        for (kind, start, end) in [
            ("proved", "✓", "  verified"),
            ("refuted", "✗", "  refuted"),
            ("open", "·", "  no proof"),
        ] {
            let want: Vec<String> = result[kind]
                .as_array()
                .expect("a list")
                .iter()
                .map(|id| id.as_str().expect("an id").to_string())
                .collect();
            assert_eq!(found(start, end), want, "{name} {kind}\n{report}");
        }
        let mut refuted = false;
        for line in report.lines() {
            if !line.starts_with(' ') {
                refuted = line.starts_with('✗');
            }
            assert!(
                !refuted || !line.contains("not searched"),
                "{name}\n{report}"
            );
        }
        let survives: Vec<&str> = report
            .lines()
            .filter_map(|line| line.strip_prefix("  proved for any "))
            .collect();
        let want: Vec<String> = result["survives"]
            .as_array()
            .expect("a list")
            .iter()
            .map(|steps| format!("{steps} actions or fewer, whatever their arguments"))
            .collect();
        assert_eq!(survives, want, "{name}\n{report}");
    }
}

const SKILL: &str = include_str!("../../../skills/formal/SKILL.md");

fn blocks(language: &str) -> Vec<&'static str> {
    SKILL
        .split("```")
        .skip(1)
        .step_by(2)
        .filter_map(|block| block.strip_prefix(language)?.strip_prefix('\n'))
        .collect()
}

#[test]
fn the_skill_is_what_the_guide_command_prints() {
    let output = Command::new(env!("CARGO_BIN_EXE_formal"))
        .arg("guide")
        .output()
        .expect("formal runs");
    assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), SKILL.trim());
}

#[test]
fn the_guide_prints_the_machines_topic_and_refuses_another() {
    let guide = |topic: &str| {
        Command::new(env!("CARGO_BIN_EXE_formal"))
            .args(["guide", topic])
            .output()
            .expect("formal runs")
    };
    let machines = String::from_utf8(guide("machines").stdout).expect("text");
    assert!(machines.contains("def init"), "{machines}");
    assert!(!guide("tactics").status.success());
}

#[test]
fn the_skill_names_its_directory_and_stays_within_the_limits_of_the_standard() {
    let (front, body) = SKILL
        .strip_prefix("---\n")
        .and_then(|rest| rest.split_once("\n---\n"))
        .expect("the skill has frontmatter");
    assert!(front.lines().any(|line| line == "name: formal"));
    let description = front
        .lines()
        .find_map(|line| line.strip_prefix("description: "))
        .expect("a description");
    assert!((1..=1024).contains(&description.chars().count()));
    assert!(!description.contains(": "), "it would not be plain YAML");
    assert!(body.lines().count() < 500);
}

#[test]
fn the_spec_in_the_skill_is_the_recorded_one() {
    let recorded =
        fs::read_to_string(fixtures().join("ring_omega/Ring.lean")).expect("the spec is readable");
    assert_eq!(blocks("lean")[0], recorded);
}

#[test]
fn the_example_in_the_skill_holds() {
    if !lean_is_set_up() {
        return;
    }
    let dir = tempfile::tempdir().expect("a temporary directory");
    let proofs = dir.path().join("proofs/Ring");
    fs::create_dir_all(&proofs).expect("writable");
    let lean = blocks("lean");
    fs::write(dir.path().join("Ring.lean"), lean[0]).expect("writable");
    fs::write(proofs.join("in_range.lean"), lean[1]).expect("writable");
    fs::copy(
        fixtures().join("ring_omega/ring.py"),
        dir.path().join("ring.py"),
    )
    .expect("writable");
    fs::write(dir.path().join("answer.py"), blocks("python")[0]).expect("writable");
    let scratch = tempfile::tempdir().expect("a temporary directory");
    let (report, _) = check(dir.path(), scratch.path());
    assert!(dir.path().join("inputs.json").is_file(), "{report}");
    let ran = Command::new("python3")
        .current_dir(dir.path())
        .arg("answer.py")
        .stdin(fs::File::open(dir.path().join("inputs.json")).expect("readable"))
        .output()
        .expect("python runs");
    assert!(
        ran.status.success(),
        "{}",
        String::from_utf8_lossy(&ran.stderr)
    );
    fs::write(dir.path().join("answers.json"), &ran.stdout).expect("writable");
    let read = |path: PathBuf| -> serde_json::Value {
        serde_json::from_str(&fs::read_to_string(path).expect("readable")).expect("JSON")
    };
    assert_eq!(
        read(dir.path().join("answers.json")),
        read(fixtures().join("ring_omega/answers.json"))
    );
    let (report, code) = check(dir.path(), scratch.path());
    assert_eq!(code, Some(0), "{report}");
}

#[test]
fn stale_answers_still_let_the_inputs_be_written() {
    if !lean_is_set_up() {
        return;
    }
    let dir = tempfile::tempdir().expect("a temporary directory");
    fs::copy(
        fixtures().join("ring_omega/Ring.lean"),
        dir.path().join("Ring.lean"),
    )
    .expect("writable");
    fs::write(dir.path().join("answers.json"), r#"{"Ring.wrap": [1]}"#).expect("writable");
    let scratch = tempfile::tempdir().expect("a temporary directory");
    let output = Command::new(env!("CARGO_BIN_EXE_formal"))
        .current_dir(dir.path())
        .args([
            "check",
            "Ring.lean",
            "--answers",
            "answers.json",
            "--inputs",
            "inputs.json",
        ])
        .env("PROOF_CACHE_DIR", scratch.path().join("cache"))
        .env("FORMAL_RESULTS_DIR", scratch.path().join("results"))
        .output()
        .expect("formal runs");
    let said = String::from_utf8_lossy(&output.stderr);
    assert!(dir.path().join("inputs.json").is_file(), "{said}");
    assert!(
        said.contains(
            "Ring.wrap: 1 answers for 103 inputs. Run the code on each input in inputs.json, in order."
        ),
        "{said}"
    );
}

#[test]
fn every_case_has_a_recorded_output() {
    let cases = cases();
    assert_ne!(cases.len(), 0);
    for case in cases {
        assert!(case.join("output.txt").is_file(), "{}", case.display());
    }
}

#[test]
fn a_property_tries_each_file_that_declares_its_theorem_and_then_the_tactics() {
    if !lean_is_set_up() {
        return;
    }
    let dir = tempfile::tempdir().expect("a temporary directory");
    let proofs = dir.path().join("proofs/S");
    fs::create_dir_all(&proofs).expect("writable");
    let write = |name: &str, text: &str| fs::write(proofs.join(name), text).expect("writable");
    fs::write(
        dir.path().join("S.lean"),
        "namespace S\ndef hard : Prop := ∀ f : Nat → Nat, (∀ n, f (n + 1) = f n) → ∀ n, f n = f 0\n\
         def easy : Prop := (1 : Nat) + 1 = 2\nend S\n",
    )
    .expect("writable");
    write(
        "a.lean",
        "theorem S.hard.holds : S.hard := by\n  intro f h n\n  exact h n\n\
         theorem S.easy.holds : S.easy := by\n  exact absurd\n",
    );
    write(
        "b.lean",
        "theorem S.hard.holds : S.hard := by\n  intro f h n\n  induction n with\n  | zero => rfl\n  \
         | succ n ih => rw [h, ih]\n",
    );
    let output = unconfined(dir.path());
    assert!(output.contains("✓ S.hard  verified\n"), "{output}");
    fs::remove_file(proofs.join("a.lean")).expect("writable");
    fs::remove_dir_all(dir.path().join("cache")).expect("writable");
    let both = fs::read_to_string(proofs.join("b.lean")).expect("readable");
    write(
        "b.lean",
        &format!("{both}\ntheorem S.easy.holds : S.easy := rfl\n"),
    );
    let again = unconfined(dir.path());
    assert!(again.contains("✓ S.easy  verified\n"), "{again}");
    assert!(
        output.contains("✓ S.easy  verified by formal's own tactics"),
        "{output}"
    );
}

#[test]
fn a_proof_file_that_changed_since_its_proof_was_kept_is_checked_again() {
    if !lean_is_set_up() {
        return;
    }
    let dir = tempfile::tempdir().expect("a temporary directory");
    let proofs = dir.path().join("proofs/S");
    fs::create_dir_all(&proofs).expect("writable");
    fs::write(
        dir.path().join("S.lean"),
        "namespace S\ndef hard : Prop := ∀ f : Nat → Nat, (∀ n, f (n + 1) = f n) → ∀ n, f n = f 0\n\
         def easy : Prop := (1 : Nat) + 1 = 2\nend S\n",
    )
    .expect("writable");
    let file = proofs.join("both.lean");
    let good = "theorem S.hard.holds : S.hard := by\n  intro f h n\n  induction n with\n  \
                | zero => rfl\n  | succ n ih => rw [h, ih]\n";
    fs::write(&file, good).expect("writable");
    let first = unconfined(dir.path());
    assert!(first.contains("✓ S.hard  verified\n"), "{first}");

    fs::write(&file, format!("-- the same proof\n{good}")).expect("writable");
    let same = unconfined(dir.path());
    assert!(same.contains("✓ S.hard  cached\n"), "{same}");

    fs::write(&file, good.replace("rw [h, ih]", "rw [ih]")).expect("writable");
    for _ in 0..2 {
        let broken = unconfined(dir.path());
        assert!(
            broken.contains("✗ S.hard  proofs/S/both.lean:5:"),
            "{broken}"
        );
        assert!(broken.contains("✓ S.easy  cached\n"), "{broken}");
    }

    fs::write(&file, good).expect("writable");
    let back = unconfined(dir.path());
    assert!(back.contains("✓ S.hard  cached\n"), "{back}");
}

#[test]
fn a_proof_file_that_the_tactics_completed_is_not_checked_again() {
    if !lean_is_set_up() {
        return;
    }
    let dir = tempfile::tempdir().expect("a temporary directory");
    let proofs = dir.path().join("proofs/S");
    fs::create_dir_all(&proofs).expect("writable");
    fs::write(
        dir.path().join("S.lean"),
        "namespace S\ndef easy : Prop := ∀ a b : Nat, a + b = b + a\n\
         def other : Prop := (1 : Nat) + 1 = 2\nend S\n",
    )
    .expect("writable");
    fs::write(
        proofs.join("easy.lean"),
        "theorem S.easy.holds : S.easy := by\n  rfl\n",
    )
    .expect("writable");
    let first = unconfined(dir.path());
    assert!(
        first.contains("✓ S.easy  verified by formal's own tactics"),
        "{first}"
    );
    let again = unconfined(dir.path());
    assert!(again.contains("✓ S.easy  cached\n"), "{again}");
}

#[test]
fn a_broken_shared_file_gives_the_same_answer_on_each_run() {
    if !lean_is_set_up() {
        return;
    }
    let dir = tempfile::tempdir().expect("a temporary directory");
    let proofs = dir.path().join("proofs/S");
    fs::create_dir_all(&proofs).expect("writable");
    fs::write(
        dir.path().join("S.lean"),
        "namespace S\ndef easy : Prop := (1 : Nat) + 1 = 2\ndef same : Prop := (2 : Nat) + 1 = 3\nend S\n",
    )
    .expect("writable");
    fs::write(
        proofs.join("shared.lean"),
        "theorem S.easy.holds : S.easy := by\n  rfl\ntheorem S.same.holds : S.same := by\n  exact nope\n",
    )
    .expect("writable");
    let first = unconfined(dir.path());
    assert!(first.contains("2 of 2 properties hold"), "{first}");
    let again = unconfined(dir.path());
    assert!(again.contains("✓ S.easy  cached\n"), "{again}");
    assert!(again.contains("✓ S.same  cached\n"), "{again}");
}

fn draft(dir: &Path, text: &str, env: &[(&str, &str)]) -> (String, Option<i32>) {
    fs::write(dir.join("a.lean"), text).expect("writable");
    let output = Command::new(env!("CARGO_BIN_EXE_formal"))
        .current_dir(dir)
        .args(["check", "S.lean", "--draft", "a.lean"])
        .env("PROOF_CACHE_DIR", dir.join("cache"))
        .envs(env.iter().copied())
        .output()
        .expect("formal runs");
    (
        String::from_utf8(output.stdout).expect("text") + &String::from_utf8_lossy(&output.stderr),
        output.status.code(),
    )
}

fn draft_spec(text: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("a temporary directory");
    fs::write(dir.path().join("S.lean"), text).expect("writable");
    dir
}

const DRAFT_SPEC: &str = "namespace S\ndef p : Prop := (1 : Nat) + 1 = 2\nend S\n";

#[test]
fn a_draft_names_each_declaration_lean_rejects_and_verifies_nothing() {
    if !lean_is_set_up() {
        return;
    }
    let dir = draft_spec(DRAFT_SPEC);
    let (said, code) = draft(
        dir.path(),
        "/-- Lemmas -/\nnamespace A\ntheorem one : 1 = 2 := by\n  rfl\n\
         theorem two (n : Nat) : n = n := by\n  sorry\ntheorem three : 3 = 3 := two 3\n\
         theorem four : 4 = 4 := nope\n\ntheorem five : 5 = 5 := sorry\n\
         axiom six : 6 = 6\nend A\ntheorem S.p.holds : S.p := by\n  have := A.one\n  rfl\n",
        &[],
    );
    assert_eq!(code, Some(1), "{said}");
    for line in [
        "✗ A.one  a.lean:4:",
        "✗ A.four  a.lean:8:",
        "· A.two  a.lean:5 uses sorry\n",
        "· A.five  a.lean:10 uses sorry\n",
        "· A.six  a.lean:11 is an axiom\n",
        "2 declarations to fix, 3 open",
    ] {
        assert!(said.contains(line), "{line}\n{said}");
    }
    assert!(!said.contains("A.three") && !said.contains('✓'), "{said}");

    let (said, code) = draft(dir.path(), "theorem S.p.holds : 1 = 1 := rfl\n", &[]);
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("does not state `S.p`"), "{said}");

    let (said, code) = draft(dir.path(), "theorem S.p.holds : S.p := rfl\n", &[]);
    assert_eq!(code, Some(0), "{said}");
    assert!(
        said.contains("Only `formal check S.lean` verifies"),
        "{said}"
    );
}

#[test]
fn a_draft_blames_no_theorem_for_an_error_outside_it() {
    if !lean_is_set_up() {
        return;
    }
    let dir = draft_spec(DRAFT_SPEC);
    let (said, _) = draft(
        dir.path(),
        "theorem good : 1 = 1 := rfl\nexample : 1 = 2 := rfl\nexample : 2 = 2 := sorry\n\
         theorem «odd name» : 1 = 2 := rfl\n-- ∀ ∀ ∀ ∀ ∀ ∀ ∀ ∀ ∀ ∀\n/- one\ntwo\nthree -/\n\
         theorem aa : 1 = 2 := rfl\ntheorem bb : 1 = 1 := rfl\n",
        &[],
    );
    assert!(!said.contains("good") && !said.contains("bb"), "{said}");
    for line in [
        "✗ a.lean:2:",
        "· a.lean:3 uses sorry",
        "✗ «odd name»  a.lean:4:",
        "✗ aa  a.lean:9:",
    ] {
        assert!(said.contains(line), "{line}\n{said}");
    }
}

#[test]
fn a_draft_runs_no_code_and_says_when_lean_gave_no_answer() {
    if !lean_is_set_up() {
        return;
    }
    let dir = draft_spec(DRAFT_SPEC);
    let (said, code) = draft(dir.path(), "theorem a : 1 = 1 := rfl\n#eval 1\n", &[]);
    assert_eq!(code, Some(2), "{said}");
    assert!(said.contains("`#eval`"), "{said}");

    let (said, _) = draft(
        dir.path(),
        "notation \" /--\" x => x\ndef y := /--\n#eval (throw (IO.userError \"CODE RAN\") : IO Unit)\n\
         def z := 1 -/\ntheorem S.p.holds : S.p := rfl\n",
        &[],
    );
    assert!(!said.contains("CODE RAN"), "{said}");

    let (said, code) = draft(
        dir.path(),
        "theorem slow : (List.range 3000000).foldl (· + ·) 0 = 1 := by decide +kernel\n",
        &[("LEAN_TIMEOUT", "2")],
    );
    assert_eq!(code, Some(2), "{said}");
    assert!(said.contains("timed out after 2s"), "{said}");

    let dir = draft_spec("namespace S\n\ndef p : Prop := nope = 2\nend S\n");
    let (said, code) = draft(dir.path(), "theorem S.p.holds : S.p := rfl\n", &[]);
    assert_eq!(code, Some(2), "{said}");
    assert!(said.contains("Lean rejected the spec: S.lean:3:"), "{said}");
}

#[test]
fn a_draft_of_a_spec_that_left_its_lock_is_refused() {
    let dir = draft_spec(DRAFT_SPEC);
    let approved = Command::new(env!("CARGO_BIN_EXE_formal"))
        .current_dir(dir.path())
        .args(["approve", "S.lean"])
        .status()
        .expect("formal runs");
    assert!(approved.success());
    fs::write(dir.path().join("S.lean"), DRAFT_SPEC.replace("= 2", "= 3")).expect("writable");
    let (said, code) = draft(dir.path(), "theorem a : 1 = 1 := rfl\n", &[]);
    assert_eq!(code, Some(3), "{said}");
}

#[test]
fn a_draft_finds_the_holes_that_lean_hides_in_a_helper_or_a_where_block() {
    if !lean_is_set_up() {
        return;
    }
    let recursive = "theorem two (a b : Nat) : a + b = b + a := by\n  match a, b with\n  | 0, b => simp\n\
                     \x20 | a+1, b =>\n    have := two a (b+1)\n    omega\ntermination_by a\n\
                     decreasing_by all_goals sorry\n";
    let dir = draft_spec(DRAFT_SPEC);
    let (said, code) = draft(dir.path(), recursive, &[]);
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("· two  a.lean:"), "{said}");

    let mutual = "mutual\ntheorem a : ∀ n : Nat, n = n\n  | 0 => rfl\n  | n + 1 => by have := b n; rfl\n\
                  termination_by n => n\ndecreasing_by all_goals sorry\ntheorem b : ∀ n : Nat, n = n\n  \
                  | 0 => rfl\n  | n + 1 => by have := a n; rfl\ntermination_by n => n\n\
                  decreasing_by all_goals sorry\nend\n";
    let (said, code) = draft(dir.path(), mutual, &[]);
    assert_eq!(code, Some(1), "{said}");

    for silent in [
        "set_option warn.sorry false\nexample : False := sorry\n",
        "set_option «warn».sorry false in\nexample : False := sorry\n",
    ] {
        let (said, code) = draft(dir.path(), silent, &[]);
        assert_eq!(code, Some(2), "{said}");
        assert!(said.contains("the option `warn.sorry`"), "{said}");
    }

    let quiet = "set_option warn.sorry false\n";
    for (spec, imported) in [
        (format!("{quiet}{DRAFT_SPEC}"), String::new()),
        (format!("{DRAFT_SPEC}{quiet}"), String::new()),
        (format!("import Spec.T\n{DRAFT_SPEC}"), quiet.to_string()),
    ] {
        let dir = draft_spec(&spec);
        fs::write(
            dir.path().join("T.lean"),
            format!("{imported}namespace T\ndef n : Nat := 1\ndef q : Prop := n = 1\nend T\n"),
        )
        .expect("writable");
        let (said, code) = draft(dir.path(), "theorem x : False := sorry\n", &[]);
        assert_eq!(code, Some(2), "{said}");
        assert!(said.contains("the option `warn.sorry`"), "{said}");
    }

    let (said, _) = draft(
        dir.path(),
        "theorem S.p.holds : S.p := by\n  exact k 1\nwhere\n  k (n : Nat) : S.p := by\n    exact zz\n",
        &[],
    );
    assert!(said.contains("✗ S.p.holds.k  a.lean:5:"), "{said}");
}

#[test]
fn a_draft_that_ends_in_the_middle_of_a_proof_keeps_its_names() {
    if !lean_is_set_up() {
        return;
    }
    let dir =
        draft_spec("namespace S\ndef toJson : Nat := 1\ndef p : Prop := toJson + 1 = 2\nend S\n");
    for last in [
        "theorem b : 1 = 1 :=",
        "theorem b : 1 = 1 := by\n  exact",
        "namespace S\nset_option maxHeartbeats 1\ndef getEnv := 1\ntheorem b : 1 = 2 := rfl",
    ] {
        let (said, code) = draft(
            dir.path(),
            &format!("theorem a : 1 = 2 := rfl\n{last}\n"),
            &[],
        );
        assert_eq!(code, Some(1), "{said}");
        assert!(said.contains("✗ a  a.lean:1:"), "{said}");
        assert!(!said.contains("formal_"), "{said}");
    }
}

#[test]
fn a_draft_that_lean_did_not_read_to_its_end_says_so() {
    if !lean_is_set_up() {
        return;
    }
    let dir = draft_spec(DRAFT_SPEC);
    let (said, code) = draft(
        dir.path(),
        "theorem a : 1 = 2 := rfl\ntheorem b : 1 = 1 := by\n  /- unfinished\n",
        &[],
    );
    assert_eq!(code, Some(1), "{said}");
    assert!(
        said.contains("Lean did not read the file to its end"),
        "{said}"
    );
    assert!(!said.contains("0 declarations"), "{said}");

    let (said, code) = draft(
        dir.path(),
        "import Nope\ntheorem S.p.holds : S.p := rfl\n",
        &[],
    );
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("an import that fails"), "{said}");
}

#[test]
fn a_draft_that_ends_in_an_unfinished_command_says_so_without_a_name_of_leans_own() {
    if !lean_is_set_up() {
        return;
    }
    let dir = draft_spec(DRAFT_SPEC);
    let (said, code) = draft(dir.path(), "theorem S.p.holds : S.p := rfl\n@[simp]\n", &[]);
    assert_eq!(code, Some(1), "{said}");
    assert!(!said.contains("_@"), "{said}");

    let (said, code) = draft(
        dir.path(),
        "theorem S.p.holds : S.p := rfl\nopen Nat in\n",
        &[],
    );
    assert_eq!(code, Some(2), "{said}");
    assert!(said.contains("waits for one more command"), "{said}");
}

#[test]
fn a_draft_names_every_declaration_of_a_file_with_many_errors() {
    if !lean_is_set_up() {
        return;
    }
    let dir = draft_spec(DRAFT_SPEC);
    let many: Vec<String> = (0..120)
        .map(|n| format!("theorem t{n} : 1 = 2 := nope\n"))
        .collect();
    let (said, _) = draft(dir.path(), &many.concat(), &[]);
    assert!(said.contains("120 declarations to fix, 0 open"), "{said}");

    let (said, _) = draft(
        dir.path(),
        "theorem a : 1 = 1 := sorry theorem b : 2 = 2 := rfl\n",
        &[],
    );
    assert!(said.contains("· a  a.lean:1 uses sorry"), "{said}");
}

#[test]
fn a_draft_refuses_a_spec_with_a_hole() {
    if !lean_is_set_up() {
        return;
    }
    let dir =
        draft_spec("namespace S\ndef n : Nat := sorry\ndef p : Prop := (1 : Nat) = 1\nend S\n");
    let (said, code) = draft(dir.path(), "theorem S.p.holds : S.p := rfl\n", &[]);
    assert_eq!(code, Some(2), "{said}");
    assert!(said.contains("Lean rejected the spec: S.lean:2:"), "{said}");
}

#[test]
fn a_property_is_checked_again_when_the_file_that_proved_it_goes_or_cannot_be_read() {
    if !lean_is_set_up() {
        return;
    }
    let dir = tempfile::tempdir().expect("a temporary directory");
    let proofs = dir.path().join("proofs/S");
    fs::create_dir_all(&proofs).expect("writable");
    fs::write(
        dir.path().join("S.lean"),
        "namespace S\ndef hard : Prop := ∀ f : Nat → Nat, (∀ n, f (n + 1) = f n) → ∀ n, f n = f 0\nend S\n",
    )
    .expect("writable");
    let good = "theorem S.hard.holds : S.hard := by\n  intro f h n\n  induction n with\n  \
                | zero => rfl\n  | succ n ih => rw [h, ih]\n";
    fs::write(proofs.join("a.lean"), good).expect("writable");
    fs::write(proofs.join("b.lean"), good.replace("rw [h, ih]", "rw [ih]")).expect("writable");
    let first = unconfined(dir.path());
    assert!(first.contains("✓ S.hard  verified\n"), "{first}");
    let again = unconfined(dir.path());
    assert!(again.contains("✓ S.hard  cached\n"), "{again}");

    fs::remove_file(proofs.join("a.lean")).expect("removable");
    let gone = unconfined(dir.path());
    assert!(gone.contains("✗ S.hard  proofs/S/b.lean:5:"), "{gone}");

    fs::remove_file(proofs.join("b.lean")).expect("removable");
    fs::write(proofs.join("hard.lean"), b"-- \xff\n").expect("writable");
    let unread = Command::new(env!("CARGO_BIN_EXE_formal"))
        .current_dir(dir.path())
        .args(["check", "S.lean"])
        .env("PROOF_CACHE_DIR", dir.path().join("cache"))
        .output()
        .expect("formal runs");
    assert_eq!(unread.status.code(), Some(2), "{unread:?}");
}
