//! The second check of a proof, in a Lean that runs none of its code and in con-ron.

use std::{
    collections::BTreeMap,
    path::Path,
    time::Duration,
};

use super::{
    Runner,
    doppio::{
        Answer,
        Doppio,
    },
    process::{
        Captured,
        run_command,
    },
    scratch,
    verdict::RunError,
};
use crate::{
    audit,
    lanes::in_parallel,
    verifier::{
        Exported,
        LeanError,
        LeanResult,
        Proved,
    },
    warm::warm_command,
};

/// Replay the export of each verdict that has no problem, on up to `lanes` threads, and add the
/// problem `replay` finds to that verdict. A verdict with no export cannot be replayed.
fn replay_each(
    verdicts: &mut [Verdict],
    lanes: usize,
    replay: impl Fn(&str) -> Option<String> + Sync,
) {
    let problems = in_parallel(verdicts, lanes, |verdict| {
        if !verdict.problems.is_empty() {
            return None;
        }
        verdict
            .export
            .as_deref()
            .map_or_else(|| Some(UNREPLAYED.to_string()), &replay)
    });
    for (verdict, problem) in verdicts.iter_mut().zip(problems) {
        verdict.problems.extend(problem);
    }
}

/// How each error of the second check starts.
pub const RECHECK_FAILED: &str = "formal checked this proof again, in a Lean that ran none of its code, \
                              and that check failed: ";

const UNEXPORTED: &str = "the check reported no declarations to check again";

const KERNEL: &str = "con-ron";

const KERNEL_REFUSED: &str = "con-ron, a kernel written apart from Lean's, refuses it: ";

const KERNEL_UNREAD: &str = "con-ron could not read the export of this proof: ";

const NO_KERNEL: &str = "the toolchain has no con-ron to replay the proof in — run: formal setup";

const DOPPIO_REFUSED: &str =
    "Doppio, a kernel with a Lean proof about its machine code, refuses it and gives no reason";

const UNREPLAYED: &str = "the second check gave no export for con-ron to replay";

fn refused(result: LeanResult, problems: Vec<String>) -> LeanResult {
    if problems.is_empty() {
        return result;
    }
    LeanResult {
        success: false,
        errors: problems
            .into_iter()
            .map(|problem| LeanError {
                severity: "error".to_string(),
                data: format!("{RECHECK_FAILED}{problem}"),
                ..LeanError::default()
            })
            .collect(),
        ..result
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq, serde::Deserialize)]
struct Verdict {
    problems: Vec<String>,
    proved: Vec<Proved>,
    #[serde(skip)]
    export: Option<String>,
    #[serde(skip)]
    undecided: bool,
}

impl Verdict {
    fn failed(problems: Vec<String>) -> Self {
        Self {
            problems,
            ..Self::default()
        }
    }

    /// Take what Doppio said, and give the reason when it said neither yes nor no.
    fn hear(&mut self, answer: Answer) -> Option<String> {
        match answer {
            Answer::Accepted => None,
            Answer::Refused => {
                self.problems.push(DOPPIO_REFUSED.to_string());
                None
            }
            Answer::Undecided(reason) => {
                self.undecided = true;
                Some(reason)
            }
        }
    }
}

fn kernel_problem(ran: &Captured, timeout: Duration) -> Option<String> {
    let said = format!("{}\n{}", ran.stdout, ran.stderr);
    let reason = said
        .lines()
        .rev()
        .find(|line| !line.trim().is_empty())
        .unwrap_or("no reason given");
    match ran.code {
        _ if ran.timed_out => Some(format!("{KERNEL} took more than {}s", timeout.as_secs())),
        Some(0) => None,
        Some(1) => Some(format!("{KERNEL_REFUSED}{reason}")),
        _ => Some(format!("{KERNEL_UNREAD}{reason}")),
    }
}

fn recheck_verdicts(stdout: &str, nonce: &str, scopes: &[String]) -> Vec<Verdict> {
    let marker = format!("formal-recheck {nonce} ");
    let replay = format!("formal-replay {nonce} ");
    let messages = stdout
        .lines()
        .filter_map(|line| serde_json::from_str::<audit::Message>(line).ok());
    let mut verdicts: Option<BTreeMap<String, Verdict>> = None;
    let mut exports: BTreeMap<String, String> = BTreeMap::new();
    let mut errors = Vec::new();
    for message in messages {
        match message.severity.as_str() {
            "information" => {
                if let Some(found) = message.data.strip_prefix(&marker) {
                    verdicts = serde_json::from_str(found).ok();
                } else if let Some((scope, export)) = message
                    .data
                    .strip_prefix(&replay)
                    .and_then(|found| found.split_once('\n'))
                {
                    exports.insert(scope.to_string(), export.to_string());
                }
            }
            "error" => errors.push(message.data),
            _ => {}
        }
    }
    let silent = || Verdict::failed(vec!["the second check gave no verdict".to_string()]);
    scopes
        .iter()
        .map(|scope| match &verdicts {
            _ if !errors.is_empty() => Verdict::failed(errors.clone()),
            Some(verdicts) => verdicts.get(scope).map_or_else(silent, |verdict| Verdict {
                export: exports.remove(scope),
                ..verdict.clone()
            }),
            None => silent(),
        })
        .collect()
}

impl Runner {
    /// Check a passing result again, in a Lean that runs none of the checked file's code.
    ///
    /// `spec` is the text the second Lean reads first, with its header, and the properties the
    /// proof is for. Without one, the second Lean reads only the imports of the checked file,
    /// then replays what the file declares through the kernel and reads its axioms.
    #[must_use]
    pub fn recheck(
        &self,
        result: LeanResult,
        spec: Option<(&str, &[&str])>,
        timeout: Option<Duration>,
    ) -> LeanResult {
        if !result.success {
            return result;
        }
        let Some(exported) = &result.exported else {
            return refused(result, vec![UNEXPORTED.to_string()]);
        };
        let scope = exported.within.clone().unwrap_or_default();
        let found = self.problems(exported, spec, &[scope], timeout);
        let mut verdict = found.into_iter().next().unwrap_or_default();
        verdict.proved.sort_by(|a, b| a.name.cmp(&b.name));
        let proved = spec.is_none().then_some(verdict.proved);
        let result = LeanResult {
            proved,
            undecided: verdict.undecided,
            ..result
        };
        refused(result, verdict.problems)
    }

    /// Check every passing proof of one batch again, in a single Lean that runs none of their
    /// code.
    #[must_use]
    pub fn recheck_batch(
        &self,
        results: Vec<(String, LeanResult)>,
        timeout: Option<Duration>,
    ) -> Vec<(String, LeanResult)> {
        let scope = |result: &LeanResult| {
            result
                .exported
                .as_ref()
                .and_then(|exported| exported.within.clone())
                .filter(|_| result.success)
        };
        let scopes: Vec<String> = results
            .iter()
            .filter_map(|(_, result)| scope(result))
            .collect();
        let found = results
            .iter()
            .find_map(|(_, result)| result.exported.as_ref())
            .map_or_else(Vec::new, |exported| {
                self.problems(exported, None, &scopes, timeout)
            });
        let mut found = found.into_iter();
        results
            .into_iter()
            .map(|(key, result)| match scope(&result) {
                Some(within) => {
                    let verdict = found.next().unwrap_or_default();
                    let unscoped = format!("{within}.");
                    let mut proved: Vec<Proved> = verdict
                        .proved
                        .into_iter()
                        .map(|proved| Proved {
                            name: proved
                                .name
                                .strip_prefix(&unscoped)
                                .map_or(proved.name.clone(), ToString::to_string),
                            ..proved
                        })
                        .collect();
                    proved.sort_by(|a, b| a.name.cmp(&b.name));
                    let result = LeanResult {
                        proved: Some(proved),
                        undecided: verdict.undecided,
                        ..result
                    };
                    (key, refused(result, verdict.problems))
                }
                None => (key, self.recheck(result, None, timeout)),
            })
            .collect()
    }

    fn problems(
        &self,
        exported: &Exported,
        spec: Option<(&str, &[&str])>,
        scopes: &[String],
        timeout: Option<Duration>,
    ) -> Vec<Verdict> {
        let timeout = timeout.unwrap_or(self.timeout);
        let ran = self.try_problems(exported, spec, scopes, timeout);
        ran.unwrap_or_else(|e| vec![Verdict::failed(vec![e.to_string()]); scopes.len()])
    }

    fn try_problems(
        &self,
        exported: &Exported,
        spec: Option<(&str, &[&str])>,
        scopes: &[String],
        timeout: Duration,
    ) -> Result<Vec<Verdict>, RunError> {
        let dir = self.paths.verify_dir();
        std::fs::create_dir_all(&dir).map_err(|source| RunError::Unprepared {
            dir: dir.clone(),
            source,
        })?;
        let told = scratch(&dir, ".export", &exported.text)?;
        let nonce = uuid::Uuid::new_v4().simple().to_string();
        let properties = spec.map_or_else(String::new, |(_, ids)| [&[""], ids].concat().join(" "));
        let call = format!(
            "#formal_recheck \"{nonce}\" {:?} \"{}\"{properties}\n",
            told.path().to_string_lossy(),
            scopes.join(" ")
        );
        let trusted = spec.map_or_else(
            || exported.header.clone(),
            |(trusted, _)| format!("{trusted}\n\n"),
        );
        let warm =
            warm_command(&trusted).map(|(header, command)| (header, format!("{command}{call}")));
        let cold = format!("import {}\n{trusted}{call}", audit::CHECK_MODULE);
        let each = u32::try_from(scopes.len()).unwrap_or(u32::MAX).max(1);
        let batch = timeout.saturating_mul(each);
        let (captured, _) = self.lean_on(&self.recheck_warm, warm, &cold, batch, &|| false)?;
        if captured.timed_out {
            let late = format!("the second check took more than {}s", batch.as_secs());
            return Ok(vec![Verdict::failed(vec![late]); scopes.len()]);
        }
        let mut verdicts = recheck_verdicts(&captured.stdout, &nonce, scopes);
        replay_each(&mut verdicts, self.lanes, |export| {
            self.independent(export, timeout)
        });
        if let Some(doppio) = &self.doppio {
            self.replay_in_doppio(doppio, &mut verdicts, timeout);
        }
        Ok(verdicts)
    }

    /// Replay in `doppio` the export of each verdict that has no problem. A refusal fails the
    /// proof, and a missing answer only marks it.
    fn replay_in_doppio(&self, doppio: &Doppio, verdicts: &mut [Verdict], timeout: Duration) {
        let answers = in_parallel(verdicts, self.lanes, |verdict| {
            let export = verdict.export.as_deref();
            export
                .filter(|_| verdict.problems.is_empty())
                .map(|export| self.doppio_answer(doppio, export, timeout))
        });
        for (verdict, answer) in verdicts.iter_mut().zip(answers) {
            if let Some(reason) = answer.and_then(|answer| verdict.hear(answer)) {
                self.note_undecided(&reason);
            }
        }
    }

    /// Why con-ron, a kernel written apart from Lean's, refuses `export`, or nothing when it
    /// accepts it.
    #[must_use]
    pub fn independent(&self, export: &str, timeout: Duration) -> Option<String> {
        self.try_independent(export, timeout)
            .unwrap_or_else(|e| Some(e.to_string()))
    }

    fn try_independent(&self, export: &str, timeout: Duration) -> Result<Option<String>, RunError> {
        let kernel = self.prefix(&self.audited_env()?)?.join("bin").join(KERNEL);
        if !kernel.is_file() {
            return Ok(Some(NO_KERNEL.to_string()));
        }
        let ran = self.replay(&kernel, export, timeout)?;
        Ok(kernel_problem(&ran, timeout))
    }

    /// What the program `kernel` says about `export`, in the sandbox.
    pub(super) fn replay(
        &self,
        kernel: &Path,
        export: &str,
        timeout: Duration,
    ) -> Result<Captured, RunError> {
        let dir = self.paths.verify_dir();
        let told = scratch(&dir, ".ndjson", export)?;
        let wrapped = self.sandbox.wrap_kernel(kernel, told.path(), &dir)?;
        self.note_unconfined();
        Ok(run_command(&wrapped.argv, &dir, &BTreeMap::new(), timeout)?)
    }
}

#[cfg(test)]
mod tests {
    use tempfile::TempDir;

    use super::*;
    use crate::{
        env::Env,
        verifier::BatchEntry,
    };

    fn said(severity: &str, data: &str) -> String {
        serde_json::json!({ "severity": severity, "data": data }).to_string()
    }

    fn without_a_project() -> (TempDir, Runner) {
        let dir = TempDir::new().expect("a temporary directory");
        let file = dir.path().join("project");
        std::fs::write(&file, "").expect("the file is writable");
        let project = file.to_string_lossy().to_string();
        let runner = Runner::resolve(&Env::from_pairs([("LEAN_PROJECT_DIR", project)]));
        (dir, runner.with_warm(0))
    }

    #[test]
    fn only_a_refusal_of_doppio_fails_a_proof() {
        let heard = |answer| {
            let mut verdict = Verdict::default();
            let reason = verdict.hear(answer);
            (verdict.problems, verdict.undecided, reason)
        };
        assert_eq!(heard(Answer::Accepted), (Vec::new(), false, None));
        assert_eq!(
            heard(Answer::Refused),
            (vec![DOPPIO_REFUSED.to_string()], false, None)
        );
        assert_eq!(
            heard(Answer::Undecided("late".to_string())),
            (Vec::new(), true, Some("late".to_string()))
        );
    }

    #[test]
    fn doppio_reads_only_what_the_other_checks_accepted() {
        let (_dir, runner) = without_a_project();
        let doppio = Doppio::at(Path::new("/no/doppio"));
        let exported = Verdict {
            export: Some("export".to_string()),
            ..Verdict::default()
        };
        let refused = Verdict {
            problems: vec!["refused".to_string()],
            ..exported.clone()
        };
        let mut verdicts = [exported, refused.clone()];
        runner.replay_in_doppio(&doppio, &mut verdicts, Duration::from_secs(1));
        assert!(verdicts[0].undecided && verdicts[0].problems.is_empty());
        assert_eq!(verdicts[1], refused);
        let said = runner.undecided();
        assert!(
            said.len() == 1 && said[0].contains("/no/doppio"),
            "{said:?}"
        );
    }

    #[test]
    fn a_second_lean_that_cannot_run_fails_the_proof() {
        let (_dir, runner) = without_a_project();
        let passing = LeanResult {
            success: true,
            exported: Some(Exported::new("")),
            ..LeanResult::default()
        };
        let rechecked = runner.recheck(passing, None, None);
        assert!(!rechecked.success, "{rechecked:?}");
    }

    #[test]
    fn a_con_ron_that_cannot_run_fails_the_proof() {
        let (_dir, runner) = without_a_project();
        let problem = runner.independent("", Duration::from_secs(1));
        assert!(problem.is_some());
    }

    #[test]
    fn a_true_proof_without_the_verdict_of_doppio_passes_and_says_so() {
        let doppio = Doppio::at(Path::new("/no/doppio"));
        let runner = Runner::from_env().with_warm(0).with_doppio(Some(doppio));
        let project = &runner.paths().lean_project_dir;
        if !project.join("lakefile.toml").is_file() || !project.join(".lake").is_dir() {
            return;
        }
        let checked = runner.check("theorem t : 1 + 1 = 2 := rfl\n", None);
        let rechecked = runner.recheck(checked, None, None);
        assert!(rechecked.success && rechecked.undecided, "{rechecked:?}");

        let mut entries = ["a", "b"]
            .map(|key| BatchEntry::new(key, "theorem t : 1 + 1 = 2 := rfl\n".to_string()));
        let checked = runner
            .verify_batch(&mut entries, None)
            .expect("each verdict has its proof");
        for (key, result) in runner.recheck_batch(checked, None) {
            assert!(result.success && result.undecided, "{key}: {result:?}");
        }
    }

    #[test]
    fn a_true_proof_fails_in_a_toolchain_without_con_ron() {
        let runner = Runner::from_env().with_warm(0);
        let project = &runner.paths().lean_project_dir;
        if !project.join("lakefile.toml").is_file() || !project.join(".lake").is_dir() {
            return;
        }
        let empty = TempDir::new().expect("a temporary directory");
        runner
            .prefix
            .set(empty.path().to_path_buf())
            .expect("nothing asked for the toolchain yet");
        let checked = runner.check("theorem t : 1 + 1 = 2 := rfl\n", None);
        assert!(checked.success, "{checked:?}");
        let rechecked = runner.recheck(checked, None, None);
        assert!(!rechecked.success, "{rechecked:?}");
        assert!(
            rechecked
                .errors
                .iter()
                .any(|error| error.data.contains(NO_KERNEL)),
            "{rechecked:?}"
        );
    }

    #[test]
    fn the_second_check_passes_a_scope_only_on_its_own_empty_verdict() {
        let scopes = ["Batch0".to_string(), "Batch1".to_string()];
        let verdicts = |lines: &[String]| recheck_verdicts(&lines.join("\n"), "n0nce", &scopes);
        let problems = |found: &[Verdict]| -> Vec<Vec<String>> {
            found
                .iter()
                .map(|verdict| verdict.problems.clone())
                .collect()
        };
        let both = r#"formal-recheck n0nce {"Batch0":{"problems":[],"proved":[{"name":"Batch0.t","statement":"2 + 2 = 4","uses":[]}]},"Batch1":{"problems":["`u` rests on [sorryAx]"],"proved":[]}}"#;
        let found = verdicts(&[said("information", both)]);
        assert_eq!(
            problems(&found),
            [vec![], vec!["`u` rests on [sorryAx]".to_string()]]
        );
        assert_eq!(
            found[0].proved,
            [Proved {
                name: "Batch0.t".to_string(),
                statement: "2 + 2 = 4".to_string(),
                uses: Vec::new(),
            }]
        );
        let silent = vec!["the second check gave no verdict".to_string()];
        let other = r#"formal-recheck other {"Batch0":{"problems":[],"proved":[]}}"#;
        assert_eq!(
            problems(&verdicts(&[said("information", other)])),
            [silent.clone(), silent.clone()]
        );
        let one = r#"formal-recheck n0nce {"Batch0":{"problems":[],"proved":[]}}"#;
        assert_eq!(
            problems(&verdicts(&[said("information", one)])),
            [vec![], silent]
        );
        let failed = verdicts(&[said("information", one), said("error", "unknown constant")]);
        assert_eq!(
            problems(&failed),
            [
                vec!["unknown constant".to_string()],
                vec!["unknown constant".to_string()]
            ]
        );
    }

    #[test]
    fn con_ron_s_exit_code_says_whether_it_refused_or_could_not_read() {
        let ran = |code: Option<i32>, timed_out: bool| Captured {
            code,
            stdout: "con-ron: rejected: type mismatch in theorem t\n".to_string(),
            stderr: String::new(),
            timed_out,
        };
        let timeout = Duration::from_secs(30);
        assert_eq!(kernel_problem(&ran(Some(0), false), timeout), None);
        assert_eq!(
            kernel_problem(&ran(Some(1), false), timeout).as_deref(),
            Some(
                "con-ron, a kernel written apart from Lean's, refuses it: \
                 con-ron: rejected: type mismatch in theorem t"
            )
        );
        assert_eq!(
            kernel_problem(&ran(Some(2), false), timeout).as_deref(),
            Some(
                "con-ron could not read the export of this proof: \
                 con-ron: rejected: type mismatch in theorem t"
            )
        );
        assert_eq!(
            kernel_problem(&ran(None, true), timeout).as_deref(),
            Some("con-ron took more than 30s")
        );
    }

    #[test]
    fn each_scope_takes_the_full_export_the_second_check_gave_for_it() {
        let scopes = ["Batch0".to_string(), "Batch1".to_string()];
        let verdict = r#"formal-recheck n0nce {"Batch0":{"problems":[],"proved":[]},"Batch1":{"problems":[],"proved":[]}}"#;
        let lines = [
            said(
                "information",
                "formal-replay n0nce Batch0\n{\"meta\":{}}\n{\"in\":1}\n",
            ),
            said("information", "formal-replay other Batch1\n{\"meta\":{}}\n"),
            said("information", verdict),
        ];
        let found = recheck_verdicts(&lines.join("\n"), "n0nce", &scopes);
        assert_eq!(
            found
                .iter()
                .map(|verdict| verdict.export.as_deref())
                .collect::<Vec<_>>(),
            [Some("{\"meta\":{}}\n{\"in\":1}\n"), None]
        );
    }

    #[test]
    fn each_replay_lands_on_its_own_verdict() {
        let verdict = |problems: &[&str], export: Option<&str>| Verdict {
            problems: problems.iter().map(ToString::to_string).collect(),
            export: export.map(ToString::to_string),
            ..Verdict::default()
        };
        let mut verdicts = vec![
            verdict(&[], Some("a")),
            verdict(&["refused"], Some("b")),
            verdict(&[], None),
            verdict(&[], Some("ok")),
            verdict(&[], Some("d")),
        ];
        replay_each(&mut verdicts, 3, |export| {
            (export != "ok").then(|| format!("con-ron rejected {export}"))
        });
        let problems: Vec<Vec<String>> = verdicts.into_iter().map(|v| v.problems).collect();
        assert_eq!(
            problems,
            [
                vec!["con-ron rejected a".to_string()],
                vec!["refused".to_string()],
                vec![UNREPLAYED.to_string()],
                vec![],
                vec!["con-ron rejected d".to_string()],
            ]
        );
    }
}
