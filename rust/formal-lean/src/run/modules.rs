//! Formal's own Lean modules, compiled once for each Lean.

use std::{
    collections::BTreeMap,
    ffi::OsString,
    path::{
        Path,
        PathBuf,
    },
    sync::PoisonError,
    time::Duration,
};

use formal_core::proof_cache::sha256_hex;
use tempfile::Builder;

use super::{
    Runner,
    process::run_command,
    verdict::RunError,
};
use crate::audit;

const TOO_OLD: &str = "\nThe second check needs the exporter that recent Lean releases ship. A Lean \
                       project from an older formal keeps its Lean: move the project away and run \
                       `formal setup`.";

pub(super) const AUDIT_BUILD_TIMEOUT: Duration = Duration::from_mins(2);

fn audit_dir(project: &Path, lean_version: &str) -> PathBuf {
    let sources = audit::MODULES.map(|(_, text)| text).join("\n");
    let digest = sha256_hex(&format!("{lean_version}\n{sources}"));
    project.join(".formal_audit").join(&digest[..16])
}

fn with_audit_on_lean_path(
    mut env: BTreeMap<OsString, OsString>,
    dir: &Path,
) -> BTreeMap<OsString, OsString> {
    let key = OsString::from("LEAN_PATH");
    let mut path = env.remove(&key).unwrap_or_default();
    if !path.is_empty() {
        path.push(":");
    }
    path.push(dir.as_os_str());
    env.insert(key, path);
    env
}

impl Runner {
    pub(super) fn audited_env(&self) -> Result<BTreeMap<OsString, OsString>, RunError> {
        self.audited().map(|(env, _)| env)
    }

    pub(super) fn audited(&self) -> Result<(BTreeMap<OsString, OsString>, PathBuf), RunError> {
        if self.toolchain.which("lake").is_none() {
            return Err(RunError::Unstartable(std::io::Error::new(
                std::io::ErrorKind::NotFound,
                "the toolchain has no lake — run: formal setup",
            )));
        }
        let env = self.lean_env().ok_or_else(|| {
            RunError::NoAudit(
                "lake could not report the Lean environment — run: formal setup".into(),
            )
        })?;
        let mut compiled = self.audit.lock().unwrap_or_else(PoisonError::into_inner);
        let dir = if let Some(dir) = &*compiled {
            dir.clone()
        } else {
            let dir = self.compile_audit(&env)?;
            *compiled = Some(dir.clone());
            dir
        };
        Ok((with_audit_on_lean_path(env, &dir), dir))
    }

    fn compile_audit(&self, env: &BTreeMap<OsString, OsString>) -> Result<PathBuf, RunError> {
        let project = &self.paths.lean_project_dir;
        let lean: OsString = self
            .toolchain
            .which("lean")
            .ok_or_else(|| RunError::NoAudit("no lean to compile it with".into()))?
            .into();
        let version = self
            .lean_version()
            .ok_or_else(|| RunError::NoAudit("lean did not say which version it is".into()))?;
        let dir = audit_dir(project, &version);
        let olean = |dir: &Path| dir.join(format!("{}.olean", audit::MODULE));
        if olean(&dir).is_file() {
            return Ok(dir);
        }
        let unwritable = |source| RunError::Unwritable {
            dir: dir.clone(),
            source,
        };
        let root = dir.parent().unwrap_or(project);
        std::fs::create_dir_all(root).map_err(unwritable)?;
        let building = Builder::new()
            .prefix(".building-")
            .tempdir_in(root)
            .map_err(unwritable)?;
        let env = with_audit_on_lean_path(env.clone(), building.path());
        for (module, text) in audit::MODULES {
            let source = building.path().join(format!("{module}.lean"));
            std::fs::write(&source, text).map_err(unwritable)?;
            let argv: Vec<OsString> = vec![
                lean.clone(),
                format!("--root={}", building.path().display()).into(),
                "-o".into(),
                building.path().join(format!("{module}.olean")).into(),
                "-i".into(),
                building.path().join(format!("{module}.ilean")).into(),
                "-c".into(),
                building.path().join(format!("{module}.c")).into(),
                source.into(),
            ];
            let captured = run_command(&argv, project, &env, AUDIT_BUILD_TIMEOUT)?;
            if captured.code != Some(0) {
                let older = if module == audit::CHECK_MODULE {
                    TOO_OLD
                } else {
                    ""
                };
                return Err(RunError::NoAudit(format!(
                    "Lean could not compile {module}: {}{}{older}",
                    captured.stdout, captured.stderr
                )));
            }
        }
        if std::fs::rename(building.path(), &dir).is_err() && !olean(&dir).is_file() {
            return Err(RunError::NoAudit(format!(
                "could not move it to {}",
                dir.display()
            )));
        }
        Ok(dir)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_audit_is_compiled_once_per_lean_under_the_project() {
        let project = Path::new("/lean_project");
        let one = audit_dir(project, "Lean (version 4.35.0)");
        assert!(one.starts_with("/lean_project/.formal_audit"));
        assert_eq!(one, audit_dir(project, "Lean (version 4.35.0)"));
        assert_ne!(one, audit_dir(project, "Lean (version 4.36.0)"));
    }

    #[test]
    fn the_audit_joins_the_lean_path_lake_reported() {
        let dir = Path::new("/audit");
        let key = OsString::from("LEAN_PATH");
        let with = with_audit_on_lean_path(
            BTreeMap::from([(key.clone(), OsString::from("/mathlib"))]),
            dir,
        );
        assert_eq!(with[&key], OsString::from("/mathlib:/audit"));
        let without = with_audit_on_lean_path(BTreeMap::new(), dir);
        assert_eq!(without[&key], OsString::from("/audit"));
    }
}
