//! Installation of the Lean toolchain, driven by `formal setup`.

use std::{
    fs,
    io::{
        BufRead,
        Write,
    },
    os::unix::fs::PermissionsExt,
    path::Path,
    process::{
        Command,
        Stdio,
    },
    time::Duration,
};

use formal_lean::{
    paths::Paths,
    run::Doppio,
    sandbox::Sandbox,
    toolchain::Toolchain,
    warm::repl_bin,
};

/// Where elan's own installer lives.
const ELAN_INSTALLER: &str =
    "https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh";

/// Where to send someone who would rather not run a script off the internet.
const LEAN_INSTALL_DOCS: &str = "https://lean-lang.org/install/";

/// How long the installer download gets.
const DOWNLOAD_TIMEOUT: Duration = Duration::from_mins(2);

const REPL_GIT: &str = "https://github.com/leanprover-community/repl";

/// The Lean this formal ships.
pub(crate) const TOOLCHAIN: &str = include_str!("../../../lean_project/lean-toolchain");

/// The Lean project formal ships, for when it is not running from a checkout.
const TEMPLATE: &[(&str, &str)] = &[
    (
        "lakefile.toml",
        include_str!("../../../lean_project/lakefile.toml"),
    ),
    ("lean-toolchain", TOOLCHAIN),
    (
        "lake-manifest.json",
        include_str!("../../../lean_project/lake-manifest.json"),
    ),
    (
        "Warmup.lean",
        include_str!("../../../lean_project/Warmup.lean"),
    ),
];

/// Asking, and being answered.
///
/// A trait so the install path can be tested without a terminal — Python's tests
/// patched `input`, which is the same seam said out loud.
pub(crate) trait Prompt {
    /// Tell the person what is about to happen.
    fn say(&self, message: &str);

    /// Ask a yes-or-no question that defaults to yes.
    fn confirm(&self, question: &str) -> bool;
}

/// A real terminal.
#[derive(Debug, Default)]
pub(crate) struct Console;

impl Prompt for Console {
    fn say(&self, message: &str) {
        println!("{message}");
    }

    fn confirm(&self, question: &str) -> bool {
        print!("{question}");
        let _ = std::io::stdout().flush();
        let mut answer = String::new();
        // End of input is not a no: a non-interactive run should proceed on the
        // default rather than stop on a question nobody can see.
        if std::io::stdin().lock().read_line(&mut answer).unwrap_or(0) == 0 {
            return true;
        }
        !answer.trim().to_lowercase().starts_with('n')
    }
}

/// Whether `listing` names `version` among the toolchains elan has.
///
/// Compared on the first field: elan marks the default with a trailing `(default)`
/// and a substring test would match a version that merely starts the same way.
#[must_use]
pub(crate) fn names_the_version(listing: &str, version: &str) -> bool {
    listing
        .lines()
        .filter(|line| !line.trim().is_empty())
        .filter_map(|line| line.split_whitespace().next())
        .any(|first| first == version)
}

/// What to do when the project at `project` pins `pinned`, a Lean other than the one this
/// formal ships.
#[must_use]
pub(crate) fn behind(pinned: &str, project: &Path) -> Option<String> {
    let shipped = TOOLCHAIN.trim();
    (pinned != shipped).then(|| {
        format!(
            "this formal ships {shipped}: move {} away and run: formal setup",
            project.display()
        )
    })
}

/// Copy the bundled Lean project into place when running outside a checkout.
pub(crate) fn materialize_lean_project(paths: &Paths, prompt: &dyn Prompt) -> bool {
    let project = &paths.lean_project_dir;
    if project.join("lakefile.toml").is_file() {
        if let Some(pinned) = paths.pinned_lean()
            && let Some(advice) = behind(&pinned, project)
        {
            prompt.say(&format!("The Lean project pins {pinned} — {advice}"));
        }
        return true;
    }

    prompt.say(&format!(
        "Creating the Lean project in {}...",
        project.display()
    ));
    if fs::create_dir_all(project.join("Verify")).is_err() {
        prompt.say(&format!("Could not create {}.", project.display()));
        return false;
    }
    for (name, contents) in TEMPLATE {
        if fs::write(project.join(name), contents).is_err() {
            prompt.say(&format!("Could not write {name}."));
            return false;
        }
    }
    project.join("lakefile.toml").is_file()
}

fn run(program: &Path, args: &[&str], toolchain: &Toolchain, cwd: Option<&Path>) -> bool {
    let mut command = Command::new(program);
    command.args(args).env_clear().envs(toolchain.env());
    if let Some(cwd) = cwd {
        command.current_dir(cwd);
    }
    command.status().is_ok_and(|status| status.success())
}

fn lake(paths: &Paths, toolchain: &Toolchain, args: &[&str]) -> bool {
    toolchain
        .which("lake")
        .is_some_and(|lake| run(&lake, args, toolchain, Some(&paths.lean_project_dir)))
}

/// Download elan's installer and run it, having asked first.
pub(crate) fn install_elan(toolchain: &Toolchain, prompt: &dyn Prompt) -> bool {
    prompt.say("elan (the Lean toolchain manager) is not installed.");
    prompt.say(&format!(
        "If your package manager provides it, prefer that — see {LEAN_INSTALL_DOCS}"
    ));
    prompt.say("Any elan already on your system is used as-is, however it was installed.");
    prompt.say("");
    if !prompt.confirm(&format!(
        "Otherwise, run elan's official installer into {}? [Y/n]: ",
        toolchain.elan_home.display()
    )) {
        prompt.say("Skipped — install elan, then re-run.");
        return false;
    }

    let script = match download(ELAN_INSTALLER) {
        Ok(script) => script,
        Err(e) => {
            prompt.say(&format!("Could not download the elan installer: {e}"));
            return false;
        }
    };
    match pipe_to_shell(&script, &["-s", "--", "-y", "--default-toolchain", "none"]) {
        Ok(true) => true,
        Ok(false) => {
            prompt.say("elan installation failed.");
            false
        }
        Err(e) => {
            prompt.say(&format!("elan installation failed: {e}"));
            false
        }
    }
}

fn download(url: &str) -> std::io::Result<Vec<u8>> {
    let output = Command::new("curl")
        .args([
            "-sSf",
            "--max-time",
            &DOWNLOAD_TIMEOUT.as_secs().to_string(),
            url,
        ])
        .output()?;
    if !output.status.success() {
        return Err(std::io::Error::other(
            String::from_utf8_lossy(&output.stderr).trim().to_string(),
        ));
    }
    Ok(output.stdout)
}

fn pipe_to_shell(script: &[u8], args: &[&str]) -> std::io::Result<bool> {
    let mut child = Command::new("sh")
        .args(args)
        .stdin(Stdio::piped())
        .spawn()?;
    child
        .stdin
        .take()
        .ok_or_else(|| std::io::Error::other("no stdin to write the script to"))?
        .write_all(script)?;
    Ok(child.wait()?.success())
}

/// Put Doppio from `url` where formal looks for it, unless it is there.
pub(crate) fn install_doppio(paths: &Paths, url: &str, prompt: &dyn Prompt) -> bool {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        prompt.say("Doppio runs only on Linux on x86-64.");
        return false;
    }
    let path = paths.doppio();
    if Doppio::at(&path).problem().is_none() {
        prompt.say("Doppio already installed — skipping.");
        return true;
    }
    prompt.say("Downloading Doppio, a kernel that replays each proof once more...");
    match fetch_doppio(&path, url) {
        Ok(()) => true,
        Err(e) => {
            prompt.say(&format!("Could not install Doppio: {e}"));
            false
        }
    }
}

fn fetch_doppio(path: &Path, url: &str) -> std::io::Result<()> {
    let bytes = download(url)?;
    let partial = path.with_extension("partial");
    fs::write(&partial, bytes)?;
    let installed = match Doppio::at(&partial).problem() {
        Some(problem) => Err(std::io::Error::other(problem)),
        None => executable(&partial).and_then(|()| fs::rename(&partial, path)),
    };
    if installed.is_err() {
        let _ = fs::remove_file(&partial);
    }
    installed
}

fn executable(path: &Path) -> std::io::Result<()> {
    fs::set_permissions(path, fs::Permissions::from_mode(0o755))
}

/// Make sure something can drive Lean, installing elan if asked to.
pub(crate) fn ensure_elan(toolchain: &Toolchain, prompt: &dyn Prompt) -> bool {
    if toolchain.which("lake").is_some() || toolchain.which("elan").is_some() {
        return true;
    }
    install_elan(toolchain, prompt)
}

/// Whether elan already has the version the project pins.
#[must_use]
pub(crate) fn toolchain_installed(elan: &Path, version: &str, toolchain: &Toolchain) -> bool {
    Command::new(elan)
        .args(["toolchain", "list"])
        .env_clear()
        .envs(toolchain.env())
        .output()
        .is_ok_and(|output| {
            output.status.success()
                && names_the_version(&String::from_utf8_lossy(&output.stdout), version)
        })
}

/// Install the pinned Lean, unless elan is absent and lake is already there.
pub(crate) fn ensure_toolchain(paths: &Paths, toolchain: &Toolchain, prompt: &dyn Prompt) -> bool {
    let Some(elan) = toolchain.which("elan") else {
        return toolchain.which("lake").is_some();
    };

    let Some(version) = paths.pinned_lean() else {
        prompt.say(&format!(
            "Missing {} — cannot tell which Lean version to install.",
            paths.lean_project_dir.join("lean-toolchain").display()
        ));
        return false;
    };

    if toolchain_installed(&elan, &version, toolchain) {
        return true;
    }

    prompt.say(&format!(
        "Installing Lean {version} via elan (a few hundred MB)..."
    ));
    if !run(&elan, &["toolchain", "install", &version], toolchain, None) {
        return false;
    }
    toolchain.which("lake").is_some()
}

/// Get from nothing to a Lean that can check a proof.
pub(crate) fn install_lean(
    paths: &Paths,
    toolchain: &Toolchain,
    mathlib: bool,
    prompt: &dyn Prompt,
) -> bool {
    if !materialize_lean_project(paths, prompt) {
        return false;
    }
    if !ensure_elan(toolchain, prompt) {
        return false;
    }
    let toolchain = &Toolchain::new(toolchain.elan_home.clone(), &toolchain.search_path);
    if !ensure_toolchain(paths, toolchain, prompt) {
        return false;
    }

    if mathlib {
        if mathlib_warmed(paths) {
            prompt.say("Mathlib already built — skipping.");
        } else if !fetch_mathlib(paths, toolchain, prompt) {
            return false;
        }
        build_repl(paths, toolchain, prompt);
        return true;
    }
    paths.has_mathlib() || build_core(paths, toolchain, prompt)
}

fn has_warmup(paths: &Paths) -> bool {
    paths.lean_project_dir.join("Warmup.lean").is_file()
}

#[must_use]
pub(crate) fn mathlib_warmed(paths: &Paths) -> bool {
    let warmed = paths
        .lean_project_dir
        .join(".lake/build/lib/lean/Warmup.olean");
    paths.has_mathlib() && (warmed.is_file() || !has_warmup(paths))
}

#[must_use]
pub(crate) fn pinned(manifest: &str, package: &str) -> Option<(String, String)> {
    let manifest: serde_json::Value = serde_json::from_str(manifest).ok()?;
    let found = manifest
        .get("packages")?
        .as_array()?
        .iter()
        .find(|entry| entry.get("name").and_then(|name| name.as_str()) == Some(package))?;
    Some((
        found.get("url")?.as_str()?.to_string(),
        found.get("rev")?.as_str()?.to_string(),
    ))
}

struct Package {
    name: &'static str,
    target: &'static str,
    purpose: &'static str,
}

const PLAUSIBLE: Package = Package {
    name: "plausible",
    target: "Plausible",
    purpose: "Building Plausible, which searches for counterexamples...",
};

const REPL: Package = Package {
    name: "REPL",
    target: "repl",
    purpose: "Building the Lean REPL, which keeps Lean loaded between checks...",
};

fn build_core(paths: &Paths, toolchain: &Toolchain, prompt: &dyn Prompt) -> bool {
    if !build_package(paths, toolchain, prompt, &PLAUSIBLE) {
        return false;
    }
    if !repl_bin(&paths.lean_project_dir).is_file()
        && !build_package(paths, toolchain, prompt, &REPL)
    {
        prompt.say("  The Lean REPL is not built — proofs will be checked cold, which is slower.");
    }
    true
}

fn build_package(
    paths: &Paths,
    toolchain: &Toolchain,
    prompt: &dyn Prompt,
    package: &Package,
) -> bool {
    let project = &paths.lean_project_dir;
    let manifest = fs::read_to_string(project.join("lake-manifest.json")).unwrap_or_default();
    let Some((url, rev)) = pinned(&manifest, package.name) else {
        prompt.say(&format!("lake-manifest.json pins no {}.", package.name));
        return false;
    };
    let Some(git) = toolchain.which("git") else {
        prompt.say("git is not installed — install it, then re-run.");
        return false;
    };
    let Some(lake) = toolchain.which("lake") else {
        prompt.say("lake is not on PATH.");
        return false;
    };

    prompt.say(package.purpose);
    let target = package.target;
    let package = project.join(".lake/packages").join(package.name);
    let destination = package.to_string_lossy();
    if !package.join(".git").exists()
        && !run(
            &git,
            &["clone", "--quiet", &url, &destination],
            toolchain,
            None,
        )
    {
        prompt.say(&format!("  Failed: git clone {url}"));
        return false;
    }
    let in_package = |args: &[&str]| run(&git, args, toolchain, Some(&package));
    let checkout = || in_package(&["checkout", "--quiet", "--detach", &rev]);
    if !(checkout() || in_package(&["fetch", "--quiet", "origin"]) && checkout()) {
        prompt.say(&format!("  Failed: git checkout {rev}"));
        return false;
    }
    let mut build = Command::new(lake);
    build
        .args(["build", target])
        .current_dir(&package)
        .env_clear()
        .envs(toolchain.pinned_env(paths.pinned_lean().as_deref()));
    if !build.status().is_ok_and(|status| status.success()) {
        prompt.say(&format!("  Failed: lake build {target}"));
        return false;
    }
    true
}

/// Whether a `lakefile.toml` already requires the REPL.
#[must_use]
pub(crate) fn requires_repl(lakefile: &str) -> bool {
    toml::from_str::<toml::Table>(lakefile)
        .ok()
        .and_then(|table| table.get("require")?.as_array().cloned())
        .is_some_and(|requires| {
            requires
                .iter()
                .any(|require| require.get("name").and_then(|name| name.as_str()) == Some("REPL"))
        })
}

/// The REPL tag built for the Lean a project pins, which shares its version.
#[must_use]
pub(crate) fn repl_rev(lean_version: &str) -> Option<&str> {
    lean_version
        .split_once(':')
        .map(|(_, rev)| rev.trim())
        .filter(|rev| !rev.is_empty())
}

/// A `[[require]]` for the REPL at `rev`, to append to a `lakefile.toml`.
#[must_use]
pub(crate) fn repl_require(rev: &str) -> String {
    format!("\n[[require]]\nname = \"REPL\"\ngit = \"{REPL_GIT}\"\nrev = \"{rev}\"\n")
}

fn add_repl_dependency(paths: &Paths, toolchain: &Toolchain, prompt: &dyn Prompt) -> bool {
    let lakefile = paths.lean_project_dir.join("lakefile.toml");
    let Ok(current) = fs::read_to_string(&lakefile) else {
        prompt.say(&format!(
            "  {} is not readable — add the REPL to the project by hand.",
            lakefile.display()
        ));
        return false;
    };
    if requires_repl(&current) {
        return true;
    }
    let Some(rev) = paths
        .pinned_lean()
        .and_then(|version| repl_rev(&version).map(str::to_string))
    else {
        prompt.say("  Could not tell which REPL matches the pinned Lean.");
        return false;
    };
    prompt.say(&format!(
        "  Adding the Lean REPL ({rev}) to {}...",
        lakefile.display()
    ));
    let written = fs::OpenOptions::new()
        .append(true)
        .open(&lakefile)
        .and_then(|mut file| file.write_all(repl_require(&rev).as_bytes()));
    if written.is_err() {
        prompt.say(&format!("  Could not write {}.", lakefile.display()));
        return false;
    }
    if !lake(paths, toolchain, &["update", "REPL"]) {
        prompt.say("  Failed: lake update REPL");
        return false;
    }
    true
}

fn build_repl(paths: &Paths, toolchain: &Toolchain, prompt: &dyn Prompt) {
    if repl_bin(&paths.lean_project_dir).is_file() {
        return;
    }
    let built = add_repl_dependency(paths, toolchain, prompt) && {
        prompt.say("  Building the Lean REPL that keeps Mathlib loaded between checks...");
        lake(paths, toolchain, &["build", "repl"])
    };
    if !built {
        prompt.say("  The Lean REPL is not built — proofs will be checked cold, which is slower.");
    }
}

fn fetch_mathlib(paths: &Paths, toolchain: &Toolchain, prompt: &dyn Prompt) -> bool {
    prompt.say("Fetching Mathlib.");
    prompt.say("This downloads several GB of prebuilt oleans and takes a few minutes.");

    let mut steps: Vec<(&str, Vec<&str>, usize)> = Vec::new();
    if paths.lean_project_dir.join("lake-manifest.json").is_file() {
        prompt.say("  Using the dependency revisions pinned in lake-manifest.json.");
    } else {
        steps.push(("Resolving dependencies", vec!["update"], 1));
    }
    steps.push((
        "Fetching prebuilt Mathlib oleans",
        vec!["exe", "cache", "get"],
        2,
    ));
    if has_warmup(paths) {
        steps.push(("Precompiling the warmup module", vec!["build", "Warmup"], 1));
    }

    for (description, args, attempts) in steps {
        prompt.say(&format!("  {description}..."));
        let done = (0..attempts).any(|_| lake(paths, toolchain, &args));
        if !done {
            prompt.say(&format!("  Failed: lake {}", args.join(" ")));
            return false;
        }
    }
    true
}

/// `formal setup`, reporting whether the installation is now usable.
pub(crate) fn install(
    paths: &Paths,
    toolchain: &Toolchain,
    sandbox: &Sandbox,
    mathlib: bool,
    prompt: &dyn Prompt,
) -> bool {
    if !install_lean(paths, toolchain, mathlib, prompt) {
        return false;
    }

    if sandbox.describe().starts_with("unavailable") {
        prompt.say("");
        prompt.say("bubblewrap is not installed — Lean proofs will run unsandboxed.");
        prompt.say("  Arch: pacman -S bubblewrap    Debian: apt install bubblewrap");
    }

    prompt.say("");
    if !paths.has_mathlib() {
        prompt.say("Ready for specs and proofs in core Lean. Those that import Mathlib need:  formal setup --mathlib");
    }
    prompt.say("Check the installation with:  formal status");
    true
}

#[cfg(test)]
mod tests {
    use std::{
        cell::RefCell,
        path::PathBuf,
    };

    use tempfile::TempDir;

    use super::*;

    /// Answers as told, and remembers what it was asked.
    #[derive(Default)]
    struct Scripted {
        answer: bool,
        said: RefCell<Vec<String>>,
        asked: RefCell<Vec<String>>,
    }

    impl Scripted {
        fn refusing() -> Self {
            Self::default()
        }

        fn transcript(&self) -> String {
            self.said.borrow().join("\n")
        }
    }

    impl Prompt for Scripted {
        fn say(&self, message: &str) {
            self.said.borrow_mut().push(message.to_string());
        }

        fn confirm(&self, question: &str) -> bool {
            self.asked.borrow_mut().push(question.to_string());
            self.answer
        }
    }

    mod the_pinned_version {
        use super::*;

        #[test]
        fn a_listing_that_names_it_counts() {
            let listing = "leanprover/lean4:v4.29.0\nstable (default)\n";
            assert!(names_the_version(listing, "leanprover/lean4:v4.29.0"));
        }

        #[test]
        fn the_default_marker_does_not_get_in_the_way() {
            let listing = "leanprover/lean4:v4.29.0 (default)\n";
            assert!(names_the_version(listing, "leanprover/lean4:v4.29.0"));
        }

        #[test]
        fn a_version_that_merely_starts_the_same_does_not_count() {
            let listing = "leanprover/lean4:v4.29.0-rc1\n";
            assert!(!names_the_version(listing, "leanprover/lean4:v4.29.0"));
        }

        #[test]
        fn nothing_installed_names_nothing() {
            assert!(!names_the_version("", "leanprover/lean4:v4.29.0"));
            assert!(!names_the_version("\n  \n", "leanprover/lean4:v4.29.0"));
        }

        #[test]
        fn a_project_that_pins_nothing_has_no_version() {
            let dir = TempDir::new().expect("a temporary directory");
            assert_eq!(Paths::under(dir.path().to_path_buf()).pinned_lean(), None);
        }

        #[test]
        fn a_pin_is_read_without_its_newline() {
            let dir = TempDir::new().expect("a temporary directory");
            let paths = Paths::under(dir.path().to_path_buf());
            fs::create_dir_all(&paths.lean_project_dir).expect("writable");
            fs::write(
                paths.lean_project_dir.join("lean-toolchain"),
                "leanprover/lean4:v4.29.0\n",
            )
            .expect("writable");
            assert_eq!(
                paths.pinned_lean().as_deref(),
                Some("leanprover/lean4:v4.29.0")
            );
        }
    }

    mod the_plausible_pin {
        use super::*;

        #[test]
        fn the_bundled_manifest_pins_it() {
            let (_, manifest) = TEMPLATE
                .iter()
                .find(|(name, _)| *name == "lake-manifest.json")
                .expect("the manifest is bundled");
            let (url, rev) = pinned(manifest, "plausible").expect("plausible is pinned");
            assert!(url.ends_with("/plausible"), "{url}");
            assert_eq!(rev.len(), 40, "{rev}");
        }

        #[test]
        fn a_manifest_without_it_pins_nothing() {
            assert_eq!(pinned(r#"{"packages": []}"#, "plausible"), None);
            assert_eq!(pinned("", "plausible"), None);
        }
    }

    mod the_repl_dependency {
        use super::*;

        #[test]
        fn the_bundled_project_already_requires_it() {
            let (_, lakefile) = TEMPLATE
                .iter()
                .find(|(name, _)| *name == "lakefile.toml")
                .expect("the lakefile is bundled");
            assert!(requires_repl(lakefile));
        }

        #[test]
        fn a_project_from_before_it_does_not() {
            let older =
                "name = \"LeanVerifier\"\n\n[[require]]\nname = \"mathlib\"\nrev = \"v4.29.0\"\n";
            assert!(!requires_repl(older));
            assert!(!requires_repl("not toml ["));
        }

        #[test]
        fn the_appended_require_is_read_back_at_the_pinned_version() {
            let older = "name = \"LeanVerifier\"\n\n[[lean_lib]]\nname = \"Verify\"\n";
            let rev = repl_rev("leanprover/lean4:v4.29.0").expect("a tagged version");
            assert_eq!(rev, "v4.29.0");
            let updated = format!("{older}{}", repl_require(rev));
            assert!(requires_repl(&updated));
            let table: toml::Table = toml::from_str(&updated).expect("still toml");
            assert_eq!(table["lean_lib"].as_array().map(Vec::len), Some(1));
        }

        #[test]
        fn a_version_without_a_tag_names_no_repl() {
            assert_eq!(repl_rev("stable"), None);
            assert_eq!(repl_rev("leanprover/lean4:"), None);
        }
    }

    mod materialising {
        use super::*;

        #[test]
        fn the_bundled_project_is_written_out() {
            let dir = TempDir::new().expect("a temporary directory");
            let paths = Paths::under(dir.path().to_path_buf());
            let prompt = Scripted::refusing();

            assert!(materialize_lean_project(&paths, &prompt));
            for (name, _) in TEMPLATE {
                assert!(paths.lean_project_dir.join(name).is_file(), "{name}");
            }
            assert!(
                paths.verify_dir().is_dir(),
                "and somewhere to write scratch files"
            );
            assert!(prompt.transcript().contains("Creating the Lean project"));
        }

        #[test]
        fn the_bundled_pin_is_the_one_the_checkout_uses() {
            let dir = TempDir::new().expect("a temporary directory");
            let paths = Paths::under(dir.path().to_path_buf());
            materialize_lean_project(&paths, &Scripted::refusing());
            assert_eq!(paths.pinned_lean(), Paths::from_env().pinned_lean());
        }

        #[test]
        fn an_existing_project_is_left_exactly_as_it_is() {
            let dir = TempDir::new().expect("a temporary directory");
            let paths = Paths::under(dir.path().to_path_buf());
            fs::create_dir_all(&paths.lean_project_dir).expect("writable");
            fs::write(paths.lean_project_dir.join("lakefile.toml"), "mine").expect("writable");

            let prompt = Scripted::refusing();
            assert!(materialize_lean_project(&paths, &prompt));
            assert_eq!(
                fs::read_to_string(paths.lean_project_dir.join("lakefile.toml")).expect("readable"),
                "mine"
            );
            assert_eq!(prompt.transcript(), "", "and nothing was said about it");
        }

        #[test]
        fn only_another_lean_than_the_one_shipped_is_behind() {
            let project = Path::new("/srv/formal/lean_project");
            assert_eq!(behind(TOOLCHAIN.trim(), project), None);
            let advice = behind("leanprover/lean4:v4.29.0", project).expect("an older pin");
            assert!(
                advice.contains(TOOLCHAIN.trim()) && advice.contains("/srv/formal/lean_project"),
                "{advice}"
            );
        }

        #[test]
        fn an_existing_project_on_another_lean_is_kept_and_named() {
            let dir = TempDir::new().expect("a temporary directory");
            let paths = Paths::under(dir.path().to_path_buf());
            let project = &paths.lean_project_dir;
            fs::create_dir_all(project).expect("writable");
            fs::write(project.join("lakefile.toml"), "mine").expect("writable");
            fs::write(project.join("lean-toolchain"), "leanprover/lean4:v4.29.0\n")
                .expect("writable");

            let prompt = Scripted::refusing();
            assert!(materialize_lean_project(&paths, &prompt));
            assert_eq!(
                paths.pinned_lean().as_deref(),
                Some("leanprover/lean4:v4.29.0")
            );
            let said = prompt.transcript();
            assert!(
                said.contains("leanprover/lean4:v4.29.0")
                    && said.contains(TOOLCHAIN.trim())
                    && said.contains("formal setup"),
                "{said}"
            );
        }

        #[test]
        fn a_place_that_cannot_be_written_is_reported_rather_than_assumed() {
            let dir = TempDir::new().expect("a temporary directory");
            let blocked = dir.path().join("blocked");
            fs::write(&blocked, "not a directory").expect("writable");
            let paths = Paths::under(blocked);
            let prompt = Scripted::refusing();
            assert!(!materialize_lean_project(&paths, &prompt));
            assert!(
                prompt.transcript().contains("Could not create"),
                "{}",
                prompt.transcript()
            );
        }
    }

    mod installing {
        use super::*;

        struct Machine {
            _dir: TempDir,
            paths: Paths,
            toolchain: Toolchain,
            log: PathBuf,
        }

        /// Linux refuses to run a file that a process holds open for writing. A test that starts a
        /// program while another writes its script would hand that open file to the program.
        fn written_by_another_process(path: &Path, script: &str) {
            let written = Command::new("/bin/sh")
                .args(["-c", "printf %s \"$2\" > \"$1\" && chmod 755 \"$1\"", "sh"])
                .arg(path)
                .arg(script)
                .status()
                .expect("a shell starts");
            assert!(written.success());
        }

        impl Machine {
            fn with_lake(lake: &str) -> Self {
                let dir = TempDir::new().expect("a temporary directory");
                let root = dir.path();
                let log = root.join("log");
                let bin = root.join("bin");
                fs::create_dir(&bin).expect("writable");
                let git = "[ \"$1\" != clone ] || /bin/mkdir -p \"$4/.git\"";
                for (name, body) in [("lake", lake), ("git", git)] {
                    let script = format!(
                        "#!/bin/sh\necho \"{name} $1 $2 $3\" >> '{}'\n{body}\n",
                        log.display()
                    );
                    written_by_another_process(&bin.join(name), &script);
                }
                Self {
                    paths: Paths::under(root.join("home")),
                    toolchain: Toolchain::new(root.join("no-elan"), &bin.into_os_string()),
                    log,
                    _dir: dir,
                }
            }

            fn install(&self, mathlib: bool) -> bool {
                install_lean(&self.paths, &self.toolchain, mathlib, &Scripted::refusing())
            }

            fn ran(&self) -> String {
                fs::read_to_string(&self.log).unwrap_or_default()
            }
        }

        #[test]
        fn a_plain_setup_builds_plausible_and_the_repl_and_nothing_else() {
            let machine = Machine::with_lake("exit 0");
            assert!(machine.install(false));
            let ran = machine.ran();
            let lake: Vec<&str> = ran
                .lines()
                .filter(|l| l.starts_with("lake"))
                .map(str::trim_end)
                .collect();
            assert_eq!(lake, ["lake build Plausible", "lake build repl"], "{ran}");
            assert_eq!(ran.matches("git clone").count(), 2, "{ran}");
        }

        #[test]
        fn a_repl_that_does_not_build_leaves_the_proofs_to_a_cold_lean() {
            let machine = Machine::with_lake("[ \"$2\" != repl ]");
            assert!(machine.install(false));
            assert!(
                machine.ran().contains("lake build repl"),
                "{}",
                machine.ran()
            );
        }

        #[test]
        fn a_warmup_left_behind_by_a_deleted_mathlib_is_not_mathlib() {
            let machine = Machine::with_lake("exit 0");
            let lib = machine.paths.lean_project_dir.join(".lake/build/lib/lean");
            fs::create_dir_all(&lib).expect("writable");
            fs::write(lib.join("Warmup.olean"), "").expect("writable");
            assert!(machine.install(true));
            assert!(
                machine.ran().contains("lake exe cache get"),
                "{}",
                machine.ran()
            );
        }

        #[test]
        fn a_plausible_that_does_not_build_fails_the_setup() {
            assert!(!Machine::with_lake("exit 1").install(false));
        }

        #[test]
        fn a_mathlib_download_that_fails_once_is_tried_again() {
            let machine =
                Machine::with_lake("[ \"$1\" != exe ] || [ -e tried ] || { : > tried; exit 1; }");
            assert!(machine.install(true));
            assert_eq!(machine.ran().matches("lake exe cache get").count(), 2);
        }

        #[test]
        fn a_mathlib_download_that_fails_twice_fails_the_setup() {
            let machine = Machine::with_lake("[ \"$1\" != exe ]");
            assert!(!machine.install(true));
            assert_eq!(machine.ran().matches("lake exe cache get").count(), 2);
        }
    }

    mod asking_first {
        use super::*;

        fn nowhere() -> Toolchain {
            Toolchain::new(
                PathBuf::from("/nonexistent/elan"),
                &std::ffi::OsString::from("/nonexistent"),
            )
        }

        #[test]
        fn a_refusal_installs_nothing() {
            let prompt = Scripted::refusing();
            assert!(!install_elan(&nowhere(), &prompt));
            assert!(
                prompt.transcript().contains("Skipped — install elan"),
                "{}",
                prompt.transcript()
            );
        }

        #[test]
        fn the_package_manager_is_recommended_before_the_script() {
            let prompt = Scripted::refusing();
            install_elan(&nowhere(), &prompt);
            let transcript = prompt.transcript();
            assert!(transcript.contains(LEAN_INSTALL_DOCS), "{transcript}");
            assert!(
                transcript
                    .find("package manager")
                    .is_some_and(|manager| transcript
                        .find("official installer")
                        .is_none_or(|script| manager < script)),
                "{transcript}"
            );
        }

        #[test]
        fn the_question_names_where_it_would_install() {
            let prompt = Scripted::refusing();
            install_elan(&nowhere(), &prompt);
            assert!(
                prompt.asked.borrow()[0].contains("/nonexistent/elan"),
                "{:?}",
                prompt.asked.borrow()
            );
        }

        #[test]
        fn a_missing_pin_stops_the_toolchain_install() {
            let dir = TempDir::new().expect("a temporary directory");
            let prompt = Scripted::refusing();
            let paths = Paths::under(dir.path().to_path_buf());
            assert!(
                !ensure_toolchain(&paths, &nowhere(), &prompt) || nowhere().which("lake").is_some()
            );
        }

        #[test]
        fn nothing_at_all_installed_means_nothing_can_be_ensured() {
            let prompt = Scripted::refusing();
            assert!(!ensure_elan(&nowhere(), &prompt));
        }
    }
    mod doppio {
        use super::*;

        #[test]
        fn a_file_that_is_not_doppio_is_not_installed() {
            let dir = TempDir::new().expect("a temporary directory");
            let other = dir.path().join("other");
            fs::write(&other, "#!/bin/sh\necho verdict 0\n").expect("the file is writable");
            let home = dir.path().join("home");
            fs::create_dir(&home).expect("the directory is creatable");
            let paths = Paths::under(home.clone());
            let prompt = Scripted::refusing();
            let url = format!("file://{}", other.display());
            assert!(!install_doppio(&paths, &url, &prompt));
            let left = fs::read_dir(&home).expect("the directory is readable");
            assert_eq!(left.count(), 0, "{}", prompt.transcript());
        }
    }
}
