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
    let answers = fs::read_to_string(fixtures().join("ring_omega/answers.json"))
        .expect("the answers are readable");
    assert!(SKILL.contains(answers.trim()));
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
        fixtures().join("ring_omega/answers.json"),
        dir.path().join("answers.json"),
    )
    .expect("writable");
    let scratch = tempfile::tempdir().expect("a temporary directory");
    let (report, code) = check(dir.path(), scratch.path());
    assert_eq!(code, Some(0), "{report}");
}

#[test]
fn every_case_has_a_recorded_output() {
    let cases = cases();
    assert_ne!(cases.len(), 0);
    for case in cases {
        assert!(case.join("output.txt").is_file(), "{}", case.display());
    }
}
