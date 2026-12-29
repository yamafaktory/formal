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
            let parts = unknown(&spec);
            for part in &parts {
                eprintln!("unknown: {part}");
            }
            if !parts.is_empty() {
                eprintln!(
                    "Each part has a `gap:` in its comment, with its code. Replace its `opaque` by \
                     a `def`, then `formal check --run` compares the model with the code."
                );
            }
            ExitCode::SUCCESS
        }
        Err(refusal) => {
            eprintln!(
                "formal: {refusal}\nWrite the model by hand, with `code: {} {function}` in its \
                 comment, and `formal check --run` compares it with the code. `formal guide` says \
                 how.",
                file.display()
            );
            ExitCode::from(REFUSED)
        }
    }
}

/// Each call and each piece of code that the model says nothing about.
fn unknown(spec: &str) -> Vec<&str> {
    let held = spec.lines().filter_map(|line| {
        if let Some(line) = line.strip_prefix("/-- What ") {
            return line.split_once(" answers").map(|(part, _)| part);
        }
        let line = line.strip_prefix("/-- ")?;
        let helper = line.contains("` is in the code, and formal could not translate it: ");
        let (part, _) = line.split_once(". Nothing here says")?;
        helper.then_some(part)
    });
    held.collect()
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
    let written = model::model_in(file, &source, function, version);
    let written = written.or_else(|why| {
        let gap = model::gap_in(file, &source, function, version, &why);
        gap.map_err(|_| why)
    });
    written.map_err(|refusal| {
        let line = refusal.line.map(|line| format!(":{line}"));
        let file = refusal.file.unwrap_or(shown.clone());
        format!("{file}{}: {}", line.unwrap_or_default(), refusal.what)
    })
}

#[cfg(test)]
mod tests {
    use super::unknown;

    #[test]
    fn each_unknown_part_is_listed_once() {
        let spec = "/-- What `ext::go` answers. Nothing here says how. -/\nopaque ext_go : Int\n/-- What `f line 7` with the code at 7:38 (formal does not know `list.x`) answers, or `none` when it stops. -/\n/-- code: a.rs f -/";
        let held = [
            "`ext::go`",
            "`f line 7` with the code at 7:38 (formal does not know `list.x`)",
        ];
        assert_eq!(unknown(spec), held);
        assert_eq!(unknown("/-- code: a.rs f -/"), [""; 0]);
    }
}
