use std::{
    fmt::Write as _,
    fs,
    io::ErrorKind,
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

pub(crate) fn load(spec: &Path) -> Result<LeanSpec, String> {
    let path = fs::canonicalize(spec).map_err(|e| format!("{}: {e}", spec.display()))?;
    LeanSpec::load(&path.to_string_lossy()).map_err(|e| e.to_string())
}

fn lock_of(loaded: &LeanSpec) -> Result<Lock, String> {
    let texts = loaded
        .files
        .iter()
        .map(|file| fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display())))
        .collect::<Result<Vec<String>, String>>()?;
    Ok(Lock::of(
        &texts.iter().map(String::as_str).collect::<Vec<_>>(),
    ))
}

pub(crate) fn run(spec: &Path) -> ExitCode {
    let lock = lock_path(spec);
    let written = load(spec).and_then(|loaded| {
        fs::write(&lock, lock_of(&loaded)?.written())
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

/// The spec, or what `formal check` prints instead of checking one that differs from its lock.
pub(crate) fn load_approved(spec: &Path) -> Result<Result<LeanSpec, String>, String> {
    let loaded = load(spec)?;
    Ok(match drift(spec, &loaded)? {
        Some(report) => Err(report),
        None => Ok(loaded),
    })
}

/// What `formal check` prints instead of checking, when the spec differs from its lock.
fn drift(spec: &Path, loaded: &LeanSpec) -> Result<Option<String>, String> {
    let lock = lock_path(spec);
    let text = match fs::read_to_string(&lock) {
        Ok(text) => text,
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("{}: {e}", lock.display())),
    };
    let recorded = Lock::read(&text).map_err(|e| format!("{}: {e}", lock.display()))?;
    let Some(drift) = recorded.drift(&lock_of(loaded)?) else {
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
