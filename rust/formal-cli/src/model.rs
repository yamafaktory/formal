//! `formal model`: writes the spec that models one function of a source file.

use std::{
    fs,
    io::Write as _,
    path::Path,
    process::ExitCode,
};

use formal_code::model;

use crate::REFUSED;

pub(crate) fn run(file: &Path, function: &str, version: Option<&str>) -> ExitCode {
    match written(file, function, version) {
        Ok(spec) => {
            let _ = write!(std::io::stdout(), "{spec}");
            ExitCode::SUCCESS
        }
        Err(refusal) => {
            eprintln!("formal: {refusal}");
            ExitCode::from(REFUSED)
        }
    }
}

fn written(file: &Path, function: &str, version: Option<&str>) -> Result<String, String> {
    let shown = file.display();
    let source = fs::read_to_string(file).map_err(|e| format!("{shown}: {e}"))?;
    let whole = fs::canonicalize(file).map_err(|e| format!("{shown}: {e}"))?;
    let found = model::declared(&whole, |manifest| fs::read_to_string(manifest).ok());
    if let (None, Some((manifest, version))) = (version, &found) {
        eprintln!("read as version {version}, from {}", manifest.display());
    }
    let version = version.or(found.as_ref().map(|(_, version)| version.as_str()));
    let shown = shown.to_string();
    let package = package(file, &shown, &source);
    model::model(&shown, &source, &package, function, version).map_err(|refusal| {
        let line = refusal.line.map(|line| format!(":{line}"));
        let file = refusal.file.unwrap_or(shown.clone());
        format!("{file}{}: {}", line.unwrap_or_default(), refusal.what)
    })
}

fn package(file: &Path, shown: &str, source: &str) -> Vec<(String, String)> {
    let folder = file
        .parent()
        .filter(|folder| !folder.as_os_str().is_empty());
    let Ok(entries) = fs::read_dir(folder.unwrap_or(Path::new("."))) else {
        return Vec::new();
    };
    let names = entries.filter_map(|entry| Some(entry.ok()?.file_name()));
    let mut names: Vec<_> = names
        .filter(|name| file.file_name() != Some(name))
        .collect();
    names.sort();
    names
        .into_iter()
        .filter_map(|name| {
            let other = file.with_file_name(name);
            let path = other.display().to_string();
            model::language_of(&path)?;
            let text = fs::read_to_string(&other).ok()?;
            model::together(shown, source, &path, &text).then_some((path, text))
        })
        .collect()
}
