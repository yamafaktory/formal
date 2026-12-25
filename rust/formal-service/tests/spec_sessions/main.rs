//! Sessions on a Lean spec, checked by a real Lean.

mod cached;
mod comparison;
mod imports;
mod learner;
mod liveness;
mod machines;
mod our_specs;
mod reachable;
mod refused;
mod steps;
mod tactics;
mod traces;

use std::{
    fs,
    path::{
        Path,
        PathBuf,
    },
    time::Duration,
};

use formal_core::{
    hints::Table,
    lean_spec::LeanSpec,
};
use formal_lean::run::Runner;
use formal_service::{
    cache::ProofCache,
    checker::{
        Checker,
        Outcome,
    },
    session::{
        MeasureStop,
        Sessions,
        Step,
    },
};
use tempfile::TempDir;

const DEMO: &str = include_str!("../../../../tests/fixtures/lean_spec/Demo.lean");

fn runner() -> Option<Runner> {
    let runner = Runner::from_env();
    let project = &runner.paths().lean_project_dir;
    (project.join("lakefile.toml").is_file() && project.join(".lake").is_dir()).then_some(runner)
}

fn repository() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn load(path: &Path) -> LeanSpec {
    LeanSpec::load(&path.to_string_lossy()).expect("the spec loads")
}

fn demo_with(dir: &TempDir, extra: &str) -> LeanSpec {
    let path = dir.path().join("Demo.lean");
    fs::write(
        &path,
        DEMO.replace("end Demo", &format!("{extra}\n\nend Demo")),
    )
    .expect("written");
    load(&path)
}

struct Checked {
    outcomes: Vec<Outcome>,
    accepted: Vec<(String, String)>,
}

fn check(runner: &Runner, dir: &TempDir, spec: LeanSpec, proofs: &[(String, String)]) -> Checked {
    let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
        Some("Lean".to_string())
    });
    let table = Table::shipped().expect("the shipped table is valid");
    let session = Sessions::default()
        .open_spec(runner, &cache, spec)
        .expect("Lean evaluates the spec");
    let mut session = session.lock().expect("a fresh session");
    let outcomes = session
        .check(&Checker::new(runner, table), &cache, proofs)
        .expect("every property is registered");
    let mut accepted: Vec<(String, String)> = session.verified.clone().into_iter().collect();
    accepted.sort();
    Checked { outcomes, accepted }
}

fn proof(id: &str, lean: &str) -> Vec<(String, String)> {
    vec![(id.to_string(), lean.to_string())]
}

const BOUNDED: &str = "namespace Bounded\n\ninductive Action where\n  | inc\n  | reset\n\nstructure State where\n  count : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨min (s.count + 1) 2⟩\n  | .reset => ⟨0⟩\n\ndef count_at_most_two : State → Prop := fun s => s.count ≤ 2\n\ndef count_below_two : State → Prop := fun s => s.count < 2\n\nend Bounded\n";
