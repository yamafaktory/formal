//! The proofs of formal's own specs, and those that agents wrote.

use super::*;

fn proof_path(spec: &LeanSpec, id: &str) -> PathBuf {
    spec.proof_path(&repository().join("proofs"), id)
}

fn name<'a>(spec: &LeanSpec, id: &'a str) -> &'a str {
    id.strip_prefix(&format!("{}.", spec.namespace))
        .expect("an id is under the spec's namespace")
}

fn specs() -> Vec<LeanSpec> {
    let mut paths: Vec<PathBuf> = fs::read_dir(repository().join("spec"))
        .expect("the specs are listable")
        .map(|entry| entry.expect("the entry is readable").path())
        .filter(|path| {
            path.extension()
                .is_some_and(|extension| extension == "lean")
        })
        .collect();
    paths.sort();
    paths.iter().map(|path| load(path)).collect()
}

#[test]
fn every_proof_of_every_spec_holds() {
    let Some(runner) = runner() else {
        return;
    };
    let mut failed = Vec::new();
    for spec in specs() {
        let proofs: Vec<(String, String)> = spec
            .properties
            .iter()
            .map(|id| {
                (
                    id.clone(),
                    fs::read_to_string(proof_path(&spec, id)).expect("the proof is readable"),
                )
            })
            .collect();
        let dir = TempDir::new().expect("a temporary directory");
        let checked = check(&runner, &dir, spec, &proofs);
        assert_eq!(checked.outcomes.len(), proofs.len());
        failed.extend(
            checked
                .outcomes
                .iter()
                .filter(|outcome| !outcome.verified())
                .map(|outcome| format!("{}: {}", outcome.id, outcome.error)),
        );
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

#[test]
fn every_proof_answers_a_property_of_its_spec() {
    let mut orphans = Vec::new();
    for spec in specs() {
        let names: Vec<&str> = spec.properties.iter().map(|id| name(&spec, id)).collect();
        orphans.extend(
            fs::read_dir(repository().join("proofs").join(&spec.namespace))
                .expect("the proofs are listable")
                .map(|entry| entry.expect("the entry is readable").path())
                .filter(|path| {
                    path.extension().is_none_or(|extension| extension != "lean")
                        || path
                            .file_stem()
                            .is_none_or(|stem| !names.iter().any(|name| stem == *name))
                })
                .map(|path| path.display().to_string()),
        );
    }
    assert!(
        orphans.is_empty(),
        "these proofs answer no property of their spec: {}",
        orphans.join(", ")
    );
}

#[test]
fn the_proofs_an_agent_wrote_hold() {
    let Some(runner) = runner() else { return };
    let dir = TempDir::new().expect("a temporary directory");
    for (folder, property) in [
        ("ic3syn", "PaxosEpr.safety.always"),
        ("ic3syn", "MongoLoglessDynamicRaft.safety.always"),
        ("held_out", "Anderson.served"),
        ("held_out", "Aravind.served"),
        ("held_out", "AravindAlt.served"),
        ("held_out", "Bakery.served"),
        ("held_out", "Bakery.mutual_exclusion.always"),
        ("held_out", "Clh.served"),
        ("held_out", "Clh.mutual_exclusion.always"),
        ("held_out", "Knuth.served"),
        ("held_out", "LamportOneBitFair.served"),
        ("held_out", "LamportThreeBit.served"),
        ("held_out", "LamportThreeBit.mutual_exclusion.always"),
        ("held_out", "SzymanskiFlag.served"),
        ("protocols", "AtomicBakery.mutual_exclusion.always"),
        ("protocols", "AlternatingBit.values_from_sender.always"),
    ] {
        let folder = repository().join("bench").join(folder);
        let (machine, name) = property.split_once('.').expect("a namespace");
        let lean = fs::read_to_string(folder.join(format!("proofs/{machine}/{name}.lean")))
            .expect("a proof");
        let checked = check(
            &runner,
            &dir,
            load(&folder.join(format!("{machine}.lean"))),
            &proof(property, &lean),
        );
        let [outcome] = checked.outcomes.as_slice() else {
            panic!("one outcome, got {}", checked.outcomes.len());
        };
        assert!(outcome.verified(), "{machine}: {}", outcome.error);
    }
}
