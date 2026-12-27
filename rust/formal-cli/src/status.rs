//! What `formal status` reports, as data rather than as printing.
//!
//! Separated so the rows can be tested. The Python version printed as it went,
//! which meant the only way to check it was to read it.

use formal_lean::{
    env::Env,
    paths::Paths,
    process::Server,
    run::Doppio,
    sandbox::Sandbox,
    toolchain::Toolchain,
    warm,
};

/// Every key formal understands.
///
/// A key outside this set is reported by `formal status`: something in `.env` that
/// nothing reads is a misconfiguration that otherwise says nothing at all.
pub(crate) const KNOWN_ENV_KEYS: [&str; 16] = [
    "ELAN_HOME",
    "FORMAL_DOPPIO",
    "FORMAL_HOME",
    "FORMAL_HOST",
    "FORMAL_LANES",
    "FORMAL_PORT",
    "FORMAL_RESULTS_DIR",
    "FORMAL_SANDBOX",
    "FORMAL_WARM",
    "LEAN_PROJECT_DIR",
    "LEAN_TIMEOUT",
    "NO_COLOR",
    "PROOF_CACHE_DIR",
    "PROOF_CACHE_TTL_DAYS",
    "SESSION_TTL_MINUTES",
    "XDG_DATA_HOME",
];

/// Keys a `.env` sets that nothing reads — a silent misconfiguration.
#[must_use]
pub(crate) fn unknown_env_keys(dotenv: &[(String, String)]) -> Vec<String> {
    let mut unknown: Vec<String> = dotenv
        .iter()
        .map(|(key, _)| key.clone())
        .filter(|key| !KNOWN_ENV_KEYS.contains(&key.as_str()))
        .collect();
    unknown.sort();
    unknown.dedup();
    unknown
}

/// What formal is configured to do, and whether it can do it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Status {
    /// The name and value of each thing worth reporting.
    pub(crate) rows: Vec<(String, String)>,
    /// Whether Lean is installed and Plausible is built.
    pub(crate) ready: bool,
}

impl Status {
    /// Read the state of the installation.
    #[must_use]
    pub(crate) fn read(env: &Env, dotenv: &[(String, String)]) -> Self {
        let paths = Paths::resolve(env);
        let toolchain = Toolchain::resolve(env);
        let sandbox = Sandbox::resolve(env, &paths, &toolchain);
        let server = Server::new(formal_lean::process::Endpoint::resolve(env), &paths);

        let lake = toolchain.which("lake");
        let plausible = paths.has_plausible();
        let ready = lake.is_some() && plausible;

        let mut rows = vec![
            ("home".to_string(), paths.formal_home.display().to_string()),
            (
                "lean project".to_string(),
                paths.lean_project_dir.display().to_string(),
            ),
            (
                "proof cache".to_string(),
                paths.proof_cache_dir.display().to_string(),
            ),
            (
                "lake".to_string(),
                lake.map_or_else(
                    || "not on PATH".to_string(),
                    |path| path.display().to_string(),
                ),
            ),
            (
                "lean toolchain".to_string(),
                paths.pinned_lean().map_or_else(
                    || "missing".to_string(),
                    |pinned| match crate::setup::behind(&pinned, &paths.lean_project_dir) {
                        Some(advice) => format!("{pinned} — {advice}"),
                        None => pinned,
                    },
                ),
            ),
            (
                "plausible".to_string(),
                if plausible {
                    "built".to_string()
                } else {
                    "missing — run: formal setup".to_string()
                },
            ),
            (
                "mathlib oleans".to_string(),
                if paths.has_mathlib() {
                    "built".to_string()
                } else {
                    "not installed — run: formal setup --mathlib".to_string()
                },
            ),
            ("lean sandbox".to_string(), sandbox.describe()),
            ("warm lean".to_string(), warm_lean(env, &paths)),
            ("doppio".to_string(), doppio(env, &paths)),
            (
                "server".to_string(),
                format!(
                    "{} ({})",
                    server.endpoint.url(),
                    if server.endpoint.is_running() {
                        "running"
                    } else {
                        "not running"
                    }
                ),
            ),
        ];

        let unknown = unknown_env_keys(dotenv);
        if !unknown.is_empty() {
            rows.push((
                "unused .env keys".to_string(),
                format!("{} — nothing reads these", unknown.join(", ")),
            ));
        }

        Self { rows, ready }
    }

    /// The rows as they are printed, lined up on the longest name.
    #[must_use]
    pub(crate) fn render(&self) -> String {
        let width = self
            .rows
            .iter()
            .map(|(name, _)| name.chars().count())
            .max()
            .unwrap_or(0);
        self.rows
            .iter()
            .map(|(name, value)| format!("{name:width$}  {value}"))
            .collect::<Vec<_>>()
            .join("\n")
    }
}

fn doppio(env: &Env, paths: &Paths) -> String {
    match Doppio::resolve(env, paths) {
        None if paths.doppio().is_file() => "off (FORMAL_DOPPIO)".to_string(),
        None if !Doppio::RUNS_HERE => "none, it runs only on Linux on x86-64".to_string(),
        None => "not installed — run: formal setup --doppio".to_string(),
        Some(doppio) => doppio.problem().unwrap_or_else(|| "on".to_string()),
    }
}

fn warm_lean(env: &Env, paths: &Paths) -> String {
    let processes = warm::processes(env);
    if processes == 0 {
        "off (FORMAL_WARM)".to_string()
    } else if warm::repl_bin(&paths.lean_project_dir).is_file() {
        if processes == 1 {
            "on".to_string()
        } else {
            format!("on ({processes} processes per header)")
        }
    } else {
        "REPL not built — run: formal setup".to_string()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dotenv(keys: &[&str]) -> Vec<(String, String)> {
        keys.iter()
            .map(|key| ((*key).to_string(), "x".to_string()))
            .collect()
    }

    #[test]
    fn a_key_nothing_reads_is_reported() {
        assert_eq!(
            unknown_env_keys(&dotenv(&["OPENAI_API_KEY"])),
            ["OPENAI_API_KEY"]
        );
    }

    #[test]
    fn every_key_formal_understands_is_accepted() {
        assert_eq!(
            unknown_env_keys(&dotenv(&KNOWN_ENV_KEYS)),
            Vec::<String>::new()
        );
    }

    #[test]
    fn the_unknown_keys_are_sorted_and_deduplicated() {
        let repeated = dotenv(&["ZZZ", "AAA", "ZZZ"]);
        assert_eq!(unknown_env_keys(&repeated), ["AAA", "ZZZ"]);
    }

    #[test]
    fn the_rows_name_where_everything_lives() {
        let env = Env::from_pairs([("FORMAL_HOME", "/srv/formal"), ("FORMAL_SANDBOX", "off")]);
        let status = Status::read(&env, &[]);
        let named: Vec<&str> = status.rows.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(
            named,
            [
                "home",
                "lean project",
                "proof cache",
                "lake",
                "lean toolchain",
                "plausible",
                "mathlib oleans",
                "lean sandbox",
                "warm lean",
                "doppio",
                "server",
            ]
        );
        let by_name = |wanted: &str| {
            status
                .rows
                .iter()
                .find(|(name, _)| name == wanted)
                .map_or_default(|(_, value)| value.clone())
        };
        assert_eq!(by_name("home"), "/srv/formal");
        assert_eq!(by_name("lean sandbox"), "off (FORMAL_SANDBOX)");
        assert_eq!(by_name("warm lean"), "REPL not built — run: formal setup");
    }

    #[test]
    fn warm_lean_says_when_it_was_switched_off() {
        let env = Env::from_pairs([("FORMAL_HOME", "/srv/formal"), ("FORMAL_WARM", "off")]);
        let status = Status::read(&env, &[]);
        assert!(
            status.render().contains("off (FORMAL_WARM)"),
            "{}",
            status.render()
        );
    }

    #[test]
    fn a_missing_installation_is_not_ready_and_says_what_to_run() {
        let env = Env::from_pairs([("FORMAL_HOME", "/nowhere"), ("ELAN_HOME", "/nowhere/elan")]);
        let status = Status::read(&env, &[]);
        assert!(!status.ready);
        assert!(
            status.render().contains("missing — run: formal setup"),
            "{}",
            status.render()
        );
    }

    #[test]
    fn lean_and_plausible_are_ready_without_mathlib() {
        use std::{
            fs,
            os::unix::fs::PermissionsExt,
        };
        let dir = tempfile::tempdir().expect("a temporary directory");
        let bin = dir.path().join("elan/bin");
        fs::create_dir_all(&bin).expect("writable");
        fs::write(bin.join("lake"), "").expect("writable");
        fs::set_permissions(bin.join("lake"), fs::Permissions::from_mode(0o755))
            .expect("the mode is settable");
        let home = dir.path().join("home");
        let lib = Paths::under(home.clone()).package_lib("plausible");
        fs::create_dir_all(&lib).expect("writable");
        let elan = dir.path().join("elan");
        let env = Env::from_pairs([
            ("FORMAL_HOME", home.to_str().expect("utf-8")),
            ("ELAN_HOME", elan.to_str().expect("utf-8")),
        ]);
        assert!(
            !Status::read(&env, &[]).ready,
            "a half built plausible is not ready"
        );
        fs::write(lib.join("Plausible.olean"), "").expect("writable");
        let status = Status::read(&env, &[]);
        assert!(status.ready);
        assert!(
            status
                .render()
                .contains("not installed — run: formal setup --mathlib"),
            "{}",
            status.render()
        );
    }

    #[test]
    fn a_project_on_another_lean_says_what_this_formal_ships() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let paths = Paths::under(dir.path().to_path_buf());
        std::fs::create_dir_all(&paths.lean_project_dir).expect("writable");
        let env = Env::from_pairs([("FORMAL_HOME", dir.path().to_str().expect("utf-8"))]);
        let row = |toolchain: &str| {
            std::fs::write(paths.lean_project_dir.join("lean-toolchain"), toolchain)
                .expect("writable");
            let status = Status::read(&env, &[]);
            status
                .rows
                .into_iter()
                .find(|(name, _)| name == "lean toolchain")
                .map_or_default(|(_, value)| value)
        };
        let shipped = crate::setup::TOOLCHAIN.trim();
        assert_eq!(row(shipped), shipped);
        let behind = row("leanprover/lean4:v4.29.0\n");
        assert!(
            behind.starts_with("leanprover/lean4:v4.29.0 — ")
                && behind.contains(shipped)
                && behind.contains("formal setup"),
            "{behind}"
        );
    }

    #[test]
    fn an_unused_key_becomes_a_row_of_its_own() {
        let env = Env::from_pairs([("FORMAL_HOME", "/srv/formal")]);
        let status = Status::read(&env, &dotenv(&["LLM_BACKEND"]));
        assert!(
            status
                .render()
                .contains("LLM_BACKEND — nothing reads these"),
            "{}",
            status.render()
        );
    }

    #[test]
    fn the_rows_line_up_on_the_longest_name() {
        let status = Status {
            rows: vec![
                ("home".to_string(), "/a".to_string()),
                ("lean toolchain".to_string(), "/b".to_string()),
            ],
            ready: true,
        };
        assert_eq!(status.render(), "home            /a\nlean toolchain  /b");
    }
}
