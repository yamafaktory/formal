//! The files that a killed run left behind.

use std::{
    fs,
    path::Path,
    time::{
        Duration,
        SystemTime,
    },
};

/// A scratch file older than this was stranded by a killed run.
const STALE_TEMP_AGE: Duration = Duration::from_hours(1);

/// Remove scratch files stranded by a killed run; live ones are far younger.
pub fn sweep_stale_temps(verify_dir: &Path) {
    let Ok(entries) = fs::read_dir(verify_dir) else {
        return;
    };
    let Some(cutoff) = SystemTime::now().checked_sub(STALE_TEMP_AGE) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        let name = name.to_string_lossy();
        if !name.starts_with("tmp_") || !(name.ends_with(".lean") || name.ends_with(".export")) {
            continue;
        }
        if entry
            .metadata()
            .and_then(|meta| meta.modified())
            .is_ok_and(|at| at < cutoff)
        {
            let _ = fs::remove_file(&path);
        }
    }
}

#[cfg(test)]
mod tests {
    use std::{
        fs::File,
        time::UNIX_EPOCH,
    };

    use tempfile::TempDir;

    use super::*;

    mod stale_temps {
        use super::*;

        fn aged(dir: &Path, name: &str, seconds_old: u64) -> std::path::PathBuf {
            let path = dir.join(name);
            fs::write(&path, "import Mathlib\n").expect("the file is writable");
            let stamp = SystemTime::now() - Duration::from_secs(seconds_old);
            File::options()
                .write(true)
                .open(&path)
                .expect("the file opens")
                .set_modified(stamp)
                .expect("the timestamp is settable");
            path
        }

        #[test]
        fn a_stranded_file_is_removed_and_a_live_one_is_not() {
            let dir = TempDir::new().expect("a temporary directory");
            let dead = aged(dir.path(), "tmp_dead.lean", 7200);
            let live = aged(dir.path(), "tmp_live.lean", 5);
            sweep_stale_temps(dir.path());
            assert!(!dead.exists());
            assert!(live.exists());
        }

        #[test]
        fn real_lean_sources_are_left_alone() {
            let dir = TempDir::new().expect("a temporary directory");
            let source = aged(dir.path(), "Warmup.lean", 7200);
            let keep = aged(dir.path(), ".gitkeep", 7200);
            sweep_stale_temps(dir.path());
            assert!(source.exists());
            assert!(keep.exists());
        }

        #[test]
        fn a_missing_directory_is_harmless() {
            let dir = TempDir::new().expect("a temporary directory");
            sweep_stale_temps(&dir.path().join("absent"));
        }

        #[test]
        fn a_file_from_before_the_epoch_is_swept_rather_than_panicking() {
            let dir = TempDir::new().expect("a temporary directory");
            let path = dir.path().join("tmp_ancient.lean");
            fs::write(&path, "").expect("the file is writable");
            File::options()
                .write(true)
                .open(&path)
                .expect("the file opens")
                .set_modified(UNIX_EPOCH)
                .expect("the timestamp is settable");
            sweep_stale_temps(dir.path());
            assert!(!path.exists());
        }
    }
}
