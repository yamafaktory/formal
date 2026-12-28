//! Command-line entry point — runs the server and reports on the installation.

use std::{
    io::Write,
    path::PathBuf,
    process::{
        Command,
        ExitCode,
    },
    sync::Arc,
};

use clap::{
    Parser,
    Subcommand,
};
use formal_core::guide;
use formal_lean::{
    env::{
        Env,
        parse_dotenv,
    },
    paths::Paths,
    process::{
        Endpoint,
        Server,
    },
    run::{
        DOPPIO_URL,
        Doppio,
    },
    sandbox::Sandbox,
    toolchain::Toolchain,
};
use formal_server::AppState;

mod approve;
mod check;
mod draft;
mod model;
mod setup;
mod status;

use status::Status;

const SKILL: &str = include_str!("../../../skills/formal/SKILL.md");

/// Lean 4 specs for any code, written by your coding agent. Agents start with `formal guide`.
#[derive(Debug, Parser)]
#[command(name = "formal", version, about, long_about = None)]
struct Cli {
    #[command(subcommand)]
    command: Action,
}

#[derive(Debug, Subcommand)]
enum Action {
    /// Show the resolved configuration and toolchain state.
    Status,

    /// Run the HTTP API.
    Serve {
        /// The interface to listen on.
        #[arg(long)]
        host: Option<String>,
        /// The port to listen on.
        #[arg(long)]
        port: Option<u16>,
        /// Start detached and return once the server answers.
        #[arg(long)]
        background: bool,
    },

    /// Install the Lean toolchain, and Mathlib if asked.
    Setup {
        #[arg(long, help = "Also download Mathlib, which takes several GB")]
        mathlib: bool,
        #[arg(
            long,
            help = "Also download Doppio, one more kernel that replays each proof (Linux on x86-64)"
        )]
        doppio: bool,
    },

    /// Record a Lean spec as approved, in a lock file next to it.
    Approve {
        /// The Lean spec.
        spec: PathBuf,
    },

    /// Check a Lean spec in one run: search, compare and prove, then exit.
    Check {
        /// The Lean spec.
        spec: PathBuf,
        /// Where the proofs are, as `<dir>/<Namespace>/<name>.lean`, from the current directory.
        #[arg(long, default_value = "proofs")]
        proofs: PathBuf,
        /// The code's answers, as `{"<function>": [answers]}`.
        #[arg(long)]
        answers: Option<PathBuf>,
        #[arg(
            long,
            value_name = "COMMAND",
            conflicts_with = "answers",
            help = "Run this shell command for the code's answers: it reads what --inputs writes from its standard input, and prints what --answers reads"
        )]
        run: Option<String>,
        /// Run that command outside the sandbox, with your files and the network.
        #[arg(long, requires = "run")]
        run_unconfined: bool,
        /// Write the inputs of each compared function here, as `{"<function>": [inputs]}`.
        #[arg(long)]
        inputs: Option<PathBuf>,
        #[arg(
            long,
            help = "Traces from the real system, as [[{\"action\": ..., \"state\": ...}]], each from init"
        )]
        trace: Option<PathBuf>,
        /// A second model of the same code, written without this spec, in a namespace of its own.
        #[arg(long)]
        second: Option<PathBuf>,
        #[arg(
            long,
            value_name = "PROOF",
            conflicts_with_all = ["answers", "run", "inputs", "trace", "second", "proofs"],
            help = "Only say what Lean rejects in this unfinished proof file, theorem by theorem"
        )]
        draft: Option<PathBuf>,
    },

    /// Write a Lean spec that models one function, from its source code.
    Model {
        #[arg(help = "The source file, in Go, Python or Rust")]
        file: PathBuf,
        #[arg(help = "The function, such as `wrap`, or `Ring::wrap` for a method")]
        function: String,
        #[arg(
            long,
            value_name = "VERSION",
            help = "The version of the language, or the edition for Rust. Without it, formal reads go.mod, Cargo.toml, pyproject.toml or .python-version, and otherwise takes the newest one it knows"
        )]
        language_version: Option<String>,
    },

    #[command(about = "Print how to use formal, for an agent to read")]
    Guide {
        #[arg(help = "One topic in detail", value_parser = ["machines"])]
        topic: Option<String>,
    },

    /// Stop a server started with --background.
    Stop {
        /// The interface it listens on.
        #[arg(long)]
        host: Option<String>,
        /// The port it listens on.
        #[arg(long)]
        port: Option<u16>,
    },
}

/// The exit code for a command that could not do what it was asked.
pub(crate) const FAILED: u8 = 1;

/// The exit code for a refusal that is the caller's to fix.
pub(crate) const REFUSED: u8 = 2;

/// The exit code for a spec that differs from the one its lock records.
pub(crate) const DIFFERS: u8 = 3;

fn endpoint(env: &Env, host: Option<String>, port: Option<u16>) -> Endpoint {
    let resolved = Endpoint::resolve(env);
    Endpoint {
        host: host.unwrap_or(resolved.host),
        port: port.unwrap_or(resolved.port),
    }
}

fn cmd_status(env: &Env, dotenv: &[(String, String)]) -> ExitCode {
    let status = Status::read(env, dotenv);
    println!("{}", status.render());
    if status.ready {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(FAILED)
    }
}

fn cmd_serve(env: &Env, host: Option<String>, port: Option<u16>, background: bool) -> ExitCode {
    let endpoint = endpoint(env, host, port);
    if endpoint.is_running() {
        println!("already serving on {}", endpoint.url());
        return ExitCode::SUCCESS;
    }

    let server = Server::new(endpoint.clone(), &Paths::resolve(env));
    if background {
        let Ok(exe) = std::env::current_exe() else {
            eprintln!("formal: could not find my own binary to start in the background");
            return ExitCode::from(FAILED);
        };
        let mut command = Command::new(exe);
        command.args([
            "serve",
            "--host",
            &endpoint.host,
            "--port",
            &endpoint.port.to_string(),
        ]);
        return match server.start(command, None) {
            Ok(url) => {
                println!("serving on {url} (log: {})", server.log_file().display());
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("formal: {e}");
                ExitCode::from(REFUSED)
            }
        };
    }

    let state = match AppState::resolve(env) {
        Ok(state) => Arc::new(state),
        Err(e) => {
            eprintln!("formal: {e}");
            return ExitCode::from(REFUSED);
        }
    };
    let runtime = match tokio::runtime::Runtime::new() {
        Ok(runtime) => runtime,
        Err(e) => {
            eprintln!("formal: {e}");
            return ExitCode::from(FAILED);
        }
    };
    println!("serving on {}", endpoint.url());
    match runtime.block_on(formal_server::serve(state, &endpoint.host, endpoint.port)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("formal: {e}");
            ExitCode::from(FAILED)
        }
    }
}

fn cmd_setup(env: &Env, mathlib: bool, doppio: bool) -> ExitCode {
    if doppio && !Doppio::RUNS_HERE {
        eprintln!("formal: Doppio runs only on Linux on x86-64");
        return ExitCode::from(FAILED);
    }
    let paths = Paths::resolve(env);
    let toolchain = Toolchain::resolve(env);
    let sandbox = Sandbox::resolve(env, &paths, &toolchain);
    if setup::install(&paths, &toolchain, &sandbox, mathlib, &setup::Console)
        && (!doppio || setup::install_doppio(&paths, DOPPIO_URL, &setup::Console))
    {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(FAILED)
    }
}

fn cmd_stop(env: &Env, host: Option<String>, port: Option<u16>) -> ExitCode {
    let endpoint = endpoint(env, host, port);
    let server = Server::new(endpoint.clone(), &Paths::resolve(env));
    if server.stop(None) {
        println!("stopped");
        return ExitCode::SUCCESS;
    }
    if endpoint.is_running() {
        eprintln!(
            "something is serving on {} but formal did not start it",
            endpoint.url()
        );
        return ExitCode::from(FAILED);
    }
    println!("not running");
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    // The .env is read before anything asks a question of the configuration, and
    // fills in only what the environment did not already answer.
    let home = Paths::from_env().formal_home;
    let dotenv = parse_dotenv(&std::fs::read_to_string(home.join(".env")).unwrap_or_default());
    let env = Env::with_dotenv(&home.join(".env"));

    match Cli::parse().command {
        Action::Status => cmd_status(&env, &dotenv),
        Action::Serve {
            host,
            port,
            background,
        } => cmd_serve(&env, host, port, background),
        Action::Setup { mathlib, doppio } => cmd_setup(&env, mathlib, doppio),
        Action::Approve { spec } => approve::run(&spec),
        Action::Check {
            spec,
            draft: Some(file),
            ..
        } => draft::run(&env, &spec, &file),
        Action::Check {
            spec,
            draft: None,
            proofs,
            answers,
            run,
            run_unconfined,
            inputs,
            trace,
            second,
        } => check::run(
            &env,
            &check::Paths {
                spec: &spec,
                proofs: &proofs,
                answers: answers.as_deref(),
                run: run.as_deref().map(|command| check::Command {
                    command,
                    confined: !run_unconfined,
                }),
                inputs: inputs.as_deref(),
                trace: trace.as_deref(),
                second: second.as_deref(),
            },
        ),
        Action::Model {
            file,
            function,
            language_version,
        } => model::run(&file, &function, language_version.as_deref()),
        Action::Guide { topic } => {
            let text = topic.as_deref().and_then(guide::topic);
            let text = text.as_deref().unwrap_or(SKILL).trim();
            let _ = writeln!(std::io::stdout(), "{text}");
            ExitCode::SUCCESS
        }
        Action::Stop { host, port } => cmd_stop(&env, host, port),
    }
}
