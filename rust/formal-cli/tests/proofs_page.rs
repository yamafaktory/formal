//! `docs/proofs.md` against the record of `bench/proofs.py` and the proof files.

use std::{
    collections::BTreeSet,
    fs,
    path::{
        Path,
        PathBuf,
    },
};

use serde_json::Value;

const FOLDERS: [&str; 3] = ["bench/held_out", "bench/ic3syn", "bench/protocols"];

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read(path: &str) -> String {
    fs::read_to_string(repository().join(path)).unwrap_or_else(|error| panic!("{path}: {error}"))
}

fn record() -> Vec<Value> {
    serde_json::from_str(&read("bench/proofs.json")).expect("the record is a list")
}

fn text<'a>(value: &'a Value, key: &str) -> &'a str {
    value[key].as_str().expect("the record holds a text")
}

fn said(entry: &Value) -> Vec<(&str, &str)> {
    entry["properties"]
        .as_object()
        .expect("the record holds the properties")
        .iter()
        .map(|(name, said)| (name.as_str(), said.as_str().expect("a word")))
        .collect()
}

fn seconds<'a>(entry: &'a Value, said: &str) -> &'a Value {
    match said {
        "formal" => entry.get("alone").unwrap_or(&entry["seconds"]),
        _ => &entry["seconds"],
    }
}

fn proved_in(proof: &str, model: &str) -> Vec<String> {
    proof
        .lines()
        .filter_map(|line| line.strip_prefix("theorem "))
        .filter_map(|line| line.split_whitespace().next()?.strip_suffix(".holds"))
        .map(|name| name.trim_start_matches("_root_."))
        .map(|name| name.strip_prefix(&format!("{model}.")).unwrap_or(name))
        .map(|name| format!("{model}.{name}"))
        .collect()
}

fn rows(page: &str, model: &str) -> Vec<String> {
    let link = format!("(../{model})");
    page.lines()
        .filter(|line| line.starts_with('|') && line.contains(&link))
        .map(String::from)
        .collect()
}

#[test]
fn the_page_lists_what_the_record_holds() {
    let page = read("docs/proofs.md");
    let mut expected = 0;
    for entry in record() {
        let model = text(&entry, "model");
        let name = Path::new(model)
            .file_stem()
            .and_then(|stem| stem.to_str())
            .expect("a model has a name");
        let rows = rows(&page, model);
        let mut kinds = BTreeSet::new();
        for (property, said) in said(&entry) {
            let shown = format!("`{}`", property.trim_start_matches(&format!("{name}.")));
            let (kind, marker) = match said {
                "formal" => ("formal".to_string(), "| **formal**".to_string()),
                "agent" => ("agent".to_string(), "| [an agent](".to_string()),
                _ => (property.to_string(), format!("| {said} |")),
            };
            kinds.insert(kind);
            assert!(
                rows.iter().any(|row| row.contains(&shown)
                    && row.contains(&marker)
                    && (!matches!(said, "formal" | "agent")
                        || row.ends_with(&format!("| {} s |", seconds(&entry, said))))),
                "{model}: no row says that {property} is {said}"
            );
        }
        assert_eq!(rows.len(), kinds.len(), "{model}: {rows:?}");
        expected += rows.len();
    }
    let listed = page.lines().filter(|line| line.starts_with("| [`")).count();
    assert_eq!(
        listed, expected,
        "a row names a model that the record leaves out"
    );
}

#[test]
fn the_page_counts_the_proofs_of_the_record() {
    let entries = record();
    let count = |wanted: &str| {
        entries
            .iter()
            .filter(|entry| !text(entry, "model").starts_with("bench/held_out/stated/"))
            .flat_map(said)
            .filter(|(_, said)| *said == wanted)
            .count()
    };
    let (alone, agent) = (count("formal"), count("agent"));
    let page = read("docs/proofs.md");
    for sentence in [
        format!("**formal** proves {alone} of these properties alone"),
        format!("An agent wrote the proofs of the other {agent}."),
        format!("In all, {} properties hold.", alone + agent),
    ] {
        assert!(
            page.contains(&sentence),
            "the page does not say: {sentence}"
        );
    }
}

#[test]
fn the_website_counts_the_proofs_of_the_record() {
    let entries = record();
    let site = read("site/index.html");
    for (title, folders) in [
        (
            "Locks and other models from outside",
            &["bench/held_out"][..],
        ),
        ("TLAPS-Bench", &["bench/protocols"]),
        ("IC3Syn", &["bench/ic3syn", "tests/fixtures/machines"]),
    ] {
        let count = |wanted: &str| {
            entries
                .iter()
                .filter(|entry| {
                    Path::new(text(entry, "model"))
                        .parent()
                        .and_then(Path::to_str)
                        .is_some_and(|parent| folders.contains(&parent))
                })
                .flat_map(said)
                .filter(|(_, said)| *said == wanted)
                .count()
        };
        let row = site
            .lines()
            .find(|line| line.contains(&format!("<td role=\"cell\">{title}</td>")))
            .unwrap_or_else(|| panic!("the website has no row for {title}"));
        for (label, number) in [
            ("formal alone", count("formal")),
            ("An agent with formal", count("agent")),
        ] {
            let cell = format!("data-l=\"{label}\"><span>{number}</span>");
            assert!(
                row.contains(&cell),
                "{title}, {label}: {number} is not in {row}"
            );
        }
    }
}

#[test]
fn the_record_covers_each_model_and_each_proof_file() {
    let entries = record();
    let recorded: BTreeSet<&str> = entries.iter().map(|entry| text(entry, "model")).collect();
    for folder in FOLDERS {
        for file in names(&repository().join(folder)) {
            let instance = file.ends_with("Small.lean") || file == "SailfishQuorums.lean";
            if Path::new(&file)
                .extension()
                .is_some_and(|end| end == "lean")
                && !instance
            {
                let model = format!("{folder}/{file}");
                assert!(recorded.contains(model.as_str()), "{model} has no record");
            }
        }
        for model in names(&repository().join(folder).join("proofs")) {
            let entry = entries
                .iter()
                .find(|entry| text(entry, "model") == format!("{folder}/{model}.lean"))
                .unwrap_or_else(|| panic!("{folder}/proofs/{model} has no model in the record"));
            for proof in names(&repository().join(folder).join("proofs").join(&model)) {
                let properties =
                    proved_in(&read(&format!("{folder}/proofs/{model}/{proof}")), &model);
                assert!(
                    !properties.is_empty(),
                    "{folder}/proofs/{model}/{proof} proves nothing"
                );
                for property in properties {
                    let state = said(entry).into_iter().find(|(name, _)| *name == property);
                    assert!(
                        state.is_some_and(|(_, said)| matches!(said, "formal" | "agent")),
                        "{folder}/proofs/{model}/{proof} proves {property}, and the record says {state:?}"
                    );
                }
            }
        }
    }
}

fn names(folder: &Path) -> Vec<String> {
    let mut names: Vec<String> = fs::read_dir(folder)
        .expect("the folder is listable")
        .map(|entry| entry.expect("the entry is readable").file_name())
        .map(|name| name.to_string_lossy().into_owned())
        .collect();
    names.sort();
    names
}
