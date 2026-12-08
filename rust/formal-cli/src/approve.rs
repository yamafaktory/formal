use std::{
    fmt::Write as _,
    fs,
    path::{
        Path,
        PathBuf,
    },
    process::ExitCode,
};

use formal_core::{
    lean_spec::LeanSpec,
    spec_lock::Lock,
};

use crate::REFUSED;

fn lock_path(spec: &Path) -> PathBuf {
    spec.with_extension("lock")
}

fn load(spec: &Path) -> Result<LeanSpec, String> {
    let path = fs::canonicalize(spec).map_err(|e| format!("{}: {e}", spec.display()))?;
    LeanSpec::load(&path.to_string_lossy()).map_err(|e| e.to_string())
}

pub(crate) fn run(spec: &Path) -> ExitCode {
    let lock = lock_path(spec);
    let written = load(spec).and_then(|loaded| {
        fs::write(&lock, Lock::of(&loaded.source).written())
            .map_err(|e| format!("{}: {e}", lock.display()))
    });
    match written {
        Ok(()) => {
            println!("approved {} in {}", spec.display(), lock.display());
            ExitCode::SUCCESS
        }
        Err(refusal) => {
            eprintln!("formal: {refusal}");
            ExitCode::from(REFUSED)
        }
    }
}

/// What `formal check` prints instead of checking, when the spec differs from its lock.
pub(crate) fn drift(spec: &Path) -> Result<Option<String>, String> {
    let lock = lock_path(spec);
    let Ok(text) = fs::read_to_string(&lock) else {
        return Ok(None);
    };
    let recorded = Lock::read(&text).map_err(|e| format!("{}: {e}", lock.display()))?;
    let Some(drift) = recorded.drift(&Lock::of(&load(spec)?.source)) else {
        return Ok(None);
    };
    let mut report = format!(
        "✗ {} differs from the spec approved in {}\n",
        spec.display(),
        lock.display()
    );
    for (label, names) in [
        ("changed", &drift.changed),
        ("added", &drift.added),
        ("removed", &drift.removed),
    ] {
        if !names.is_empty() {
            let _ = writeln!(report, "  {label}: {}", names.join(", "));
        }
    }
    if drift.changed.is_empty() && drift.added.is_empty() && drift.removed.is_empty() {
        report.push_str("  changed: text outside the named declarations\n");
    }
    let _ = write!(
        report,
        "Show the change to whoever approves the spec. Once they approve it, `formal approve {}` records it.",
        spec.display()
    );
    Ok(Some(report))
}
