//! The programs that formal compiles from a spec.

use std::{
    collections::BTreeMap,
    ffi::OsString,
    io::Write,
    path::Path,
    sync::{
        Arc,
        PoisonError,
    },
    time::{
        Duration,
        SystemTime,
    },
};

use formal_core::proof_cache::sha256_hex;
use tempfile::{
    Builder,
    TempDir,
};

use super::{
    Runner,
    modules::AUDIT_BUILD_TIMEOUT,
    process::{
        Captured,
        run_command,
        run_command_until,
    },
    verdict::RunError,
};
use crate::audit;

const MOST_PROGRAMS: usize = 16;

const COMPILE_MEGABYTES: usize = 3072;

const STALE_PROGRAM_AGE: Duration = Duration::from_hours(24 * 7);

const PROGRAM: &str = "program-";

const BUILDING: &str = "build";

#[derive(Debug)]
pub(super) struct Program {
    dir: TempDir,
}

fn sweep_stale_programs(root: &Path) {
    let cutoff = SystemTime::now().checked_sub(STALE_PROGRAM_AGE);
    for entry in std::fs::read_dir(root).into_iter().flatten().flatten() {
        if !entry.file_name().to_string_lossy().starts_with(PROGRAM) {
            continue;
        }
        let modified = entry.metadata().and_then(|meta| meta.modified());
        if modified.is_ok_and(|at| cutoff.is_some_and(|cutoff| at < cutoff)) {
            let _ = std::fs::remove_dir_all(entry.path());
        }
    }
}

fn shared_libraries(dir: &Path) -> Vec<OsString> {
    let mut names: Vec<String> = std::fs::read_dir(dir)
        .into_iter()
        .flatten()
        .flatten()
        .filter_map(|entry| entry.file_name().into_string().ok())
        .filter(|name| name.starts_with("libInit_shared") || name.starts_with("libleanshared"))
        .filter_map(|name| Some(name.strip_prefix("lib")?.split('.').next()?.to_string()))
        .collect();
    names.sort();
    names.dedup();
    names
        .iter()
        .map(|name| format!("-l{name}").into())
        .collect()
}

impl Runner {
    /// Compile `program` once, then run it where Lean runs: in the sandbox, or outside it
    /// with the same warning.
    /// Once `stop` holds, the compile and the run end, and a compile left unfinished leaves
    /// nothing behind.
    pub fn compute(
        &self,
        program: &str,
        input: &str,
        timeout: Duration,
        stop: &dyn Fn() -> bool,
    ) -> Option<Captured> {
        let built = self.built(program, timeout, stop)?;
        let dir = built.dir.path();
        let mut told = Builder::new().prefix("input-").tempfile_in(dir).ok()?;
        told.write_all(input.as_bytes()).ok()?;
        told.flush().ok()?;
        let binary = dir.join(BUILDING).join("program");
        let wrapped = self.sandbox.wrap_program(&[binary], dir).ok()?;
        self.note_unconfined();
        let env = BTreeMap::from([("FORMAL_INPUT".into(), told.path().into())]);
        run_command_until(&wrapped.argv, dir, &env, timeout, usize::MAX, stop).ok()
    }

    /// Compile `program` now, so that [`Runner::compute`] finds it compiled. Once `stop` is
    /// set, the compile ends and leaves nothing behind.
    pub fn prepare(&self, program: &str, timeout: Duration, stop: &dyn Fn() -> bool) {
        self.built(program, timeout, stop);
    }

    fn built(
        &self,
        program: &str,
        timeout: Duration,
        stop: &dyn Fn() -> bool,
    ) -> Option<Arc<Program>> {
        let slot = {
            let mut programs = self.programs.lock().unwrap_or_else(PoisonError::into_inner);
            let digest = sha256_hex(program);
            if programs.len() >= MOST_PROGRAMS && !programs.contains_key(&digest) {
                programs.clear();
            }
            Arc::clone(programs.entry(digest).or_default())
        };
        let mut built = slot.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(known) = built.as_ref() {
            return known.clone();
        }
        let made = self
            .build(program, timeout, stop)
            .ok()
            .flatten()
            .map(Arc::new);
        if !stop() {
            *built = Some(made.clone());
        }
        made
    }

    fn compile_modules(
        &self,
        leanc: &Path,
        env: &BTreeMap<OsString, OsString>,
        modules: &Path,
    ) -> Result<(), RunError> {
        let unwritable = |source| RunError::Unwritable {
            dir: modules.to_path_buf(),
            source,
        };
        for module in audit::COMPILED {
            let object = modules.join(format!("{module}.o"));
            if object.is_file() {
                continue;
            }
            let part = Builder::new()
                .suffix(".o")
                .tempfile_in(modules)
                .map_err(unwritable)?;
            let argv: Vec<OsString> = vec![
                leanc.into(),
                "-O2".into(),
                "-c".into(),
                "-o".into(),
                part.path().into(),
                modules.join(format!("{module}.c")).into(),
            ];
            let captured = run_command(
                &argv,
                &self.paths.lean_project_dir,
                env,
                AUDIT_BUILD_TIMEOUT,
            )?;
            if captured.code != Some(0) {
                return Err(RunError::NoAudit(captured.stderr));
            }
            part.persist(&object).map_err(|e| unwritable(e.error))?;
        }
        Ok(())
    }

    fn build(
        &self,
        program: &str,
        timeout: Duration,
        stop: &dyn Fn() -> bool,
    ) -> Result<Option<Program>, RunError> {
        let (env, modules) = self.audited()?;
        let project = &self.paths.lean_project_dir;
        let prefix = self.prefix(&env)?;
        let leanc = prefix.join("bin/leanc");
        let libraries = prefix.join("lib/lean");
        self.compile_modules(&leanc, &env, &modules)?;

        let root = project.join(".formal_native");
        let unwritable = |source| RunError::Unwritable {
            dir: root.clone(),
            source,
        };
        std::fs::create_dir_all(&root).map_err(unwritable)?;
        if std::fs::symlink_metadata(&root)
            .map_err(unwritable)?
            .is_symlink()
        {
            return Ok(None);
        }
        sweep_stale_programs(&root);
        let dir = Builder::new()
            .prefix(PROGRAM)
            .tempdir_in(&root)
            .map_err(unwritable)?;
        let building = dir.path().join(BUILDING);
        std::fs::create_dir(&building).map_err(unwritable)?;
        let at = |name: &str| building.join(name);
        std::fs::write(at("Program.lean"), program).map_err(unwritable)?;
        let mut link: Vec<OsString> = vec![
            leanc.clone().into(),
            "-o".into(),
            at("program").into(),
            at("Program.o").into(),
        ];
        link.extend(
            audit::COMPILED
                .iter()
                .rev()
                .map(|module| modules.join(format!("{module}.o")).into()),
        );
        link.push(format!("-L{}", libraries.display()).into());
        link.push(format!("-Wl,-rpath,{}", libraries.display()).into());
        link.extend(shared_libraries(&libraries));
        let steps: [Vec<OsString>; 3] = [
            vec![
                "/bin/sh".into(),
                "-c".into(),
                "ulimit -c 0; exec \"$@\"".into(),
                "lean".into(),
                prefix.join("bin/lean").into(),
                "-DmaxErrors=1".into(),
                format!("--memory={COMPILE_MEGABYTES}").into(),
                "-c".into(),
                at("Program.c").into(),
                at("Program.lean").into(),
            ],
            vec![
                leanc.into(),
                "-O1".into(),
                "-c".into(),
                "-o".into(),
                at("Program.o").into(),
                at("Program.c").into(),
            ],
            link,
        ];
        for step in steps {
            let wrapped = self.sandbox.wrap_build(&step, &modules, &building)?;
            self.note_unconfined();
            let captured =
                run_command_until(&wrapped.argv, &building, &env, timeout, usize::MAX, stop)?;
            if captured.code != Some(0) {
                return Ok(None);
            }
        }
        Ok(Some(Program { dir }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_an_old_program_is_swept() {
        let root = TempDir::new().expect("a temporary directory");
        let old = SystemTime::now() - STALE_PROGRAM_AGE - Duration::from_hours(1);
        for (name, aged) in [
            ("program-old", true),
            ("program-new", false),
            ("other", true),
        ] {
            let dir = root.path().join(name);
            std::fs::create_dir(&dir).expect("writable");
            if aged {
                let opened = std::fs::File::open(&dir).expect("readable");
                opened.set_modified(old).expect("writable");
            }
        }
        sweep_stale_programs(root.path());
        let kept =
            ["program-old", "program-new", "other"].map(|name| root.path().join(name).exists());
        assert_eq!(kept, [false, true, true]);
    }
}
