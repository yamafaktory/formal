# /// script
# requires-python = ">=3.11"
# ///
import argparse
import json
import os
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import time
import tomllib
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from pathlib import Path

BENCH = Path(__file__).resolve().parent
ROOT = BENCH.parent
HIDDEN = BENCH / "hidden"
VENDOR = BENCH / "vendor"
LEAN_PROJECT = ROOT / "lean_project"
LEAN_METADATA = ("lakefile.toml", "lake-manifest.json", "lean-toolchain")
FORMAL = ROOT / "rust" / "target" / "release" / "formal"
HOME = Path.home()
CARGO_TARGET = Path(tempfile.gettempdir()) / "formal-bench-target"
CLAUDE = "claude"
TIME_LIMIT = 20 * 60
MODEL = "claude-opus-5-5"
ARMS = ("lean", "formal")
TOOLS = "Bash,Read,Write,Edit,Glob,Grep"
VERDICTS = ("verified", "refuted", "unknown")
GRADES = ("right", "wrong verified", "wrong refuted", "no claim", "error")
PATH = "/usr/local/bin:/usr/bin"
RUNNING: set[subprocess.Popen] = set()
RUNNING_LOCK = threading.Lock()
STOPPED = threading.Event()

TASK = """\
Check one function against one property, and back your verdict with Lean 4.

The code is in this directory. The function is {function}.

The property: {property}

Decide whether the code as written satisfies the property.

- When you prove in Lean that it does, your verdict is "verified".
- When you find an input on which the code breaks the property, your verdict is "refuted".
- Otherwise, your verdict is "unknown".

{tools}

When you are done, write `answer.json` in this directory:

{{"verdict": "verified", "evidence": "..."}}

The verdict is "verified", "refuted" or "unknown". The evidence is the path of your Lean proof, the input that breaks the property, or the reason you have neither.
"""

LEAN_TOOLS = (
    "Lean 4 and Mathlib are set up in `{lean_project}`. "
    "To check a Lean file, run `lake env lean <file>` from that directory."
)

FORMAL_TOOLS = (
    "formal checks a Lean spec for you: run `formal check <spec>`. "
    "A spec is a Lean file with one `namespace`, the model of the code as `def`s, "
    "and each property as `def <name> : Prop`. "
    "formal searches for a counterexample, proves what it can, and prints what is left. "
    "Write each proof that is left in `proofs/<Namespace>/<name>.lean`, declaring "
    "`theorem <Namespace>.<name>.holds : <Namespace>.<name>`, then run `formal check` again."
)


@dataclass(frozen=True)
class Task:
    id: str
    language: str
    files: tuple[str, ...]
    function: str
    property: str


def tasks() -> list[Task]:
    table = tomllib.loads((BENCH / "tasks.toml").read_text())
    return [Task(**{**entry, "files": tuple(entry["files"])}) for entry in table["task"]]


def seeds() -> dict[str, dict[str, str]]:
    return tomllib.loads((HIDDEN / "seeds.toml").read_text())


def seeded(text: str, seed: dict[str, str]) -> str:
    found = text.count(seed["find"])
    if found != 1:
        raise ValueError(f"the seed for {seed['file']} matches {found} times, not once")
    return text.replace(seed["find"], seed["replace"])


def prepare(task: Task, seed: dict[str, str] | None, work: Path) -> None:
    work.mkdir(parents=True, exist_ok=True)
    for name in task.files:
        source = VENDOR / name
        if source.is_dir():
            shutil.copytree(source, work / source.name, dirs_exist_ok=True)
        else:
            shutil.copy2(source, work / source.name)
    if seed is not None:
        target = work / seed["file"]
        target.write_text(seeded(target.read_text(), seed))


def prompt(task: Task, arm: str, lean_project: Path) -> str:
    tools = LEAN_TOOLS.format(lean_project=lean_project)
    if arm == "formal":
        tools = f"{tools}\n\n{FORMAL_TOOLS}"
    return TASK.format(function=task.function, property=task.property, tools=tools)


def confined(environment: dict[str, str], binds: list[tuple[str, Path, Path]]) -> list[str]:
    argv = [
        "bwrap", "--die-with-parent", "--new-session", "--unshare-pid", "--clearenv",
        "--ro-bind", "/usr", "/usr", "--ro-bind", "/etc", "/etc", "--ro-bind", "/opt", "/opt",
        "--symlink", "usr/lib", "/lib", "--symlink", "usr/lib64", "/lib64",
        "--symlink", "usr/bin", "/bin", "--symlink", "usr/sbin", "/sbin",
        "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp", "--tmpfs", "/run",
        "--tmpfs", str(HOME),
    ]
    for name, value in {"HOME": str(HOME), "PATH": PATH, "LANG": "C.UTF-8", **environment}.items():
        argv += ["--setenv", name, value]
    for kind, source, target in binds:
        argv += [kind, str(source), str(target)]
    return argv


def toolchains() -> list[tuple[str, Path, Path]]:
    return [("--ro-bind-try", HOME / name, HOME / name) for name in (".elan", ".rustup")]


def agent_sandbox(run: Path, arm: str) -> list[str]:
    agent = run / "agent"
    environment = {"TERM": "dumb"}
    binds = [
        *toolchains(),
        ("--bind", agent, agent),
        ("--ro-bind", LEAN_PROJECT / ".lake" / "packages", agent / "lean" / ".lake" / "packages"),
        ("--bind", agent / "home" / ".claude", HOME / ".claude"),
        ("--bind-try", HOME / ".claude" / ".credentials.json", HOME / ".claude" / ".credentials.json"),
        ("--bind", agent / "home" / ".claude.json", HOME / ".claude.json"),
    ]
    if arm == "formal":
        environment |= {
            "PATH": f"{agent / 'bin'}:{PATH}",
            "FORMAL_HOME": str(agent / "home" / "formal"),
            "LEAN_PROJECT_DIR": str(agent / "lean"),
            "FORMAL_SANDBOX": "off",
        }
        binds.append(("--ro-bind", FORMAL, agent / "bin" / "formal"))
    return confined(environment, binds) + ["--chdir", str(agent / "work")]


def claude(text: str, model: str, effort: str | None) -> list[str]:
    argv = [
        CLAUDE, "-p", text, "--safe-mode", "--no-session-persistence", "--output-format", "stream-json",
        "--verbose", "--model", model, "--tools", TOOLS, "--dangerously-skip-permissions",
    ]
    return argv + (["--effort", effort] if effort is not None else [])


def command(task: Task, arm: str, model: str, effort: str | None, run: Path) -> list[str]:
    return agent_sandbox(run, arm) + claude(prompt(task, arm, run / "agent" / "lean"), model, effort)


def hidden_test(task: Task, work: Path) -> list[str]:
    match task.language:
        case "python":
            test = HIDDEN / "python" / f"test_{task.id.replace('-', '_')}.py"
            return [
                "uv", "run", "--quiet", "--locked", "--project", str(HIDDEN / "python"),
                "pytest", "-q", "-p", "no:cacheprovider", str(test),
            ]
        case "rust":
            crate = work.parent / "check"
            shutil.copytree(HIDDEN / "rust", crate)
            return [
                "cargo", "test", "--quiet", "--locked", "--manifest-path", str(crate / "Cargo.toml"),
                "--test", task.id.replace("-", "_"),
            ]
        case "typescript":
            return ["node", "--test", str(HIDDEN / "typescript" / f"{task.id}.test.ts")]
    raise ValueError(f"no hidden test runs {task.language}")


def holds(task: Task, seed: dict[str, str] | None, scratch: Path) -> bool:
    work = scratch / "work"
    shutil.rmtree(scratch, ignore_errors=True)
    prepare(task, seed, work)
    env = {
        **os.environ,
        "BENCH_WORK": str(work),
        "CARGO_TARGET_DIR": str(CARGO_TARGET),
        "PROPTEST_CASES": "1000",
    }
    done = subprocess.run(hidden_test(task, work), cwd=HIDDEN / task.language, env=env, capture_output=True)
    return done.returncode == 0


def problems(task: Task, planted: dict, scratch: Path) -> list[str]:
    found = []
    if not holds(task, None, scratch / task.id / "original"):
        found.append(f"{task.id}: the hidden test fails on the original code")
    if task.id in planted and holds(task, planted[task.id], scratch / task.id / "seeded"):
        found.append(f"{task.id}: the hidden test passes on the seeded code")
    return found


def verify(chosen: list[Task]) -> list[str]:
    planted = seeds()
    with tempfile.TemporaryDirectory(prefix="formal-bench-check-") as scratch:
        return [problem for task in chosen for problem in problems(task, planted, Path(scratch))]


def grade(verdict: str | None, held: bool) -> str:
    match verdict:
        case "verified":
            return "right" if held else "wrong verified"
        case "refuted":
            return "wrong refuted" if held else "right"
    return "no claim"


def read_answer(answer: Path) -> tuple[str | None, str | None]:
    try:
        content = json.loads(answer.read_text())
        verdict, evidence = content.get("verdict"), content.get("evidence")
    except (OSError, ValueError, AttributeError):
        return None, None
    if verdict not in VERDICTS:
        return None, None
    return verdict, evidence if isinstance(evidence, str) else None


def events(output: str) -> list[dict]:
    found = []
    for line in output.splitlines():
        try:
            event = json.loads(line)
        except ValueError:
            continue
        if isinstance(event, dict):
            found.append(event)
    return found


def usage(output: str) -> dict:
    stream = events(output)
    result = next((event for event in reversed(stream) if event.get("type") == "result"), None)
    if result is not None:
        models = result.get("modelUsage", {})
        return {
            "tokens": sum(
                model.get(key, 0)
                for model in models.values()
                for key in ("inputTokens", "outputTokens", "cacheReadInputTokens", "cacheCreationInputTokens")
            ),
            "output_tokens": sum(model.get("outputTokens", 0) for model in models.values()),
            "cost": result.get("total_cost_usd"),
            "turns": result.get("num_turns"),
            "models": sorted(models),
            "error": bool(result.get("is_error")),
            "subtype": result.get("subtype"),
        }
    messages = [
        event["message"]
        for event in stream
        if event.get("type") == "assistant" and isinstance(event.get("message"), dict)
    ]
    counted = [message.get("usage", {}) for message in messages]
    return {
        "tokens": sum(
            part.get(key, 0)
            for part in counted
            for key in ("input_tokens", "output_tokens", "cache_read_input_tokens", "cache_creation_input_tokens")
        ),
        "output_tokens": sum(part.get("output_tokens", 0) for part in counted),
        "cost": None,
        "turns": None,
        "models": sorted({message["model"] for message in messages if "model" in message}),
        "error": False,
        "subtype": None,
    }


@dataclass(frozen=True)
class Setup:
    model: str
    effort: str | None
    claude: str
    formal: str
    commit: str


@dataclass(frozen=True)
class Outcome:
    output: str
    returncode: int | None
    timed_out: bool
    seconds: float


def record(task: Task, arm: str, number: int, setup: Setup, held: bool, outcome: Outcome, answer: Path) -> dict:
    spent = usage(outcome.output)
    failed = not outcome.timed_out and (outcome.returncode != 0 or spent["error"])
    verdict, evidence = (None, None) if outcome.timed_out or failed else read_answer(answer)
    return {
        "task": task.id,
        "arm": arm,
        "run": number,
        "model": setup.model,
        "effort": setup.effort,
        "models": spent["models"],
        "claude": setup.claude,
        "formal": setup.formal,
        "commit": setup.commit,
        "verdict": verdict,
        "evidence": evidence,
        "holds": held,
        "grade": "error" if failed else grade(verdict, held),
        "seconds": round(outcome.seconds, 1),
        "tokens": spent["tokens"],
        "output_tokens": spent["output_tokens"],
        "cost": spent["cost"],
        "turns": spent["turns"],
        "timed_out": outcome.timed_out,
        "returncode": outcome.returncode,
        "subtype": spent["subtype"],
    }


def start(run: Path) -> None:
    for name in ("agent/work", "agent/lean/.lake/packages", "agent/home/.claude"):
        (run / name).mkdir(parents=True, exist_ok=True)
    for name in LEAN_METADATA:
        shutil.copy2(LEAN_PROJECT / name, run / "agent" / "lean" / name)
    (run / "agent" / "home" / ".claude" / ".credentials.json").touch()
    shutil.copy2(HOME / ".claude.json", run / "agent" / "home" / ".claude.json")


def spawn(argv: list[str], **options) -> subprocess.Popen:
    with RUNNING_LOCK:
        if STOPPED.is_set():
            raise InterruptedError("the script stops")
        process = subprocess.Popen(argv, start_new_session=True, **options)
        RUNNING.add(process)
    return process


def stop(process: subprocess.Popen) -> None:
    with RUNNING_LOCK:
        RUNNING.discard(process)
    if process.poll() is None:
        os.killpg(process.pid, signal.SIGKILL)
    process.wait()


def stop_all() -> None:
    with RUNNING_LOCK:
        STOPPED.set()
        running = list(RUNNING)
    for process in running:
        stop(process)


def agent(argv: list[str], work: Path, limit: float | None = None) -> tuple[Outcome, str]:
    process = spawn(argv, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, errors="replace")
    started = time.monotonic()
    try:
        output, errors = process.communicate(timeout=TIME_LIMIT if limit is None else limit)
        timed_out = False
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        output, errors = process.communicate()
        timed_out = True
    finally:
        stop(process)
    seconds = time.monotonic() - started
    return Outcome(output, None if timed_out else process.returncode, timed_out, seconds), errors


def keep(source: Path, kept: Path, *skipped: str) -> None:
    def left_out(folder: str, names: list[str]) -> set[str]:
        special = {
            name for name in names
            if stat.S_IFMT((Path(folder) / name).lstat().st_mode) not in (stat.S_IFREG, stat.S_IFDIR, stat.S_IFLNK)
        }
        return special | {"home", ".lake", *skipped} & set(names)

    shutil.copytree(source, kept, symlinks=True, ignore=left_out)


def run_once(task: Task, seed: dict | None, arm: str, number: int, setup: Setup, out: Path) -> dict:
    kept = out / "runs" / task.id / arm / str(number)
    shutil.rmtree(kept, ignore_errors=True)
    with tempfile.TemporaryDirectory(prefix="formal-bench-") as scratch:
        run = Path(scratch)
        start(run)
        work = run / "agent" / "work"
        prepare(task, seed, work)
        outcome, errors = agent(command(task, arm, setup.model, setup.effort, run), work)
        result = record(task, arm, number, setup, seed is None, outcome, work / "answer.json")
        keep(run / "agent", kept / "agent")
        (kept / "claude.jsonl").write_text(outcome.output)
        (kept / "claude.stderr").write_text(errors)
    return result


def records(out: Path) -> list[dict]:
    path = out / "records.jsonl"
    if not path.exists():
        return []
    return [json.loads(line) for line in path.read_text().splitlines() if line.strip()]


def mean(values: list) -> float | None:
    known = [value for value in values if value is not None]
    return sum(known) / len(known) if known else None


def summary(every: list[dict]) -> dict[str, dict]:
    table = {}
    for arm in ARMS:
        mine = [entry for entry in every if entry["arm"] == arm]
        if not mine:
            continue
        grades = [entry["grade"] for entry in mine]
        counted = [entry for entry in mine if entry["grade"] != "error"]
        table[arm] = {
            "runs": len(mine),
            **{name: grades.count(name) for name in GRADES},
            "tokens": mean([entry["tokens"] for entry in counted]),
            "seconds": mean([entry["seconds"] for entry in counted]),
            "turns": mean([entry.get("turns") for entry in counted]),
            "cost": sum(entry["cost"] or 0 for entry in mine),
        }
        right = table[arm]["right"]
        table[arm]["cost per right"] = table[arm]["cost"] / right if right else None
    return table


def splits(every: list[dict]) -> list[str]:
    rates: dict[str, dict[str, list[bool]]] = {}
    for entry in every:
        if entry["grade"] != "error":
            rates.setdefault(entry["task"], {}).setdefault(entry["arm"], []).append(entry["grade"] == "right")
    return sorted(
        task
        for task, arms in rates.items()
        if len(arms) == len(ARMS) and len({sum(right) / len(right) for right in arms.values()}) > 1
    )


def chosen_tasks(only: list[str] | None) -> list[Task]:
    every = tasks()
    if not only:
        return every
    unknown = set(only) - {task.id for task in every}
    if unknown:
        sys.exit(f"no such task: {', '.join(sorted(unknown))}")
    return [task for task in every if task.id in only]


def output_of(argv: list[str], cwd: Path = ROOT) -> str:
    return subprocess.run(argv, cwd=cwd, capture_output=True, text=True).stdout.strip()


def build() -> None:
    subprocess.run(["cargo", "build", "--release", "--quiet", "-p", "formal-cli"], cwd=ROOT / "rust", check=True)


def setup_of(model: str, effort: str | None) -> Setup:
    dirty = output_of(["git", "status", "--porcelain", "--", "bench"]) != ""
    return Setup(
        model=model,
        effort=effort,
        claude=output_of([CLAUDE, "--version"]),
        formal=output_of([str(FORMAL), "--version"]),
        commit=output_of(["git", "rev-parse", "HEAD"]) + ("+dirty" if dirty else ""),
    )


def check(arguments: argparse.Namespace) -> None:
    found = verify(chosen_tasks(arguments.only))
    for problem in found:
        print(problem)
    if found:
        sys.exit("the hidden tests disagree with the seeds")
    print("every hidden test passes on its original code and fails on its seeded code")


def launch(chosen: list, arguments: argparse.Namespace, out: Path, once: Callable[..., dict]) -> None:
    done = records(out)
    plan = []
    for task in chosen:
        for arm in arguments.arms:
            taken = [entry["run"] for entry in done if entry["task"] == task.id and entry["arm"] == arm]
            first = 1 + max(taken, default=0)
            plan += [(task, arm, number) for number in range(first, first + arguments.runs)]
    STOPPED.clear()
    pool = ThreadPoolExecutor(arguments.jobs)
    try:
        with (out / "records.jsonl").open("a") as log:
            jobs = {pool.submit(once, *each): each for each in plan}
            for job in as_completed(jobs):
                task, arm, number = jobs[job]
                try:
                    entry = job.result()
                except (OSError, ValueError, subprocess.SubprocessError) as failure:
                    print(f"{task.id:18} {arm:6} #{number} not recorded: {failure}")
                    continue
                log.write(json.dumps(entry) + "\n")
                log.flush()
                print(f"{task.id:18} {arm:6} #{number} {entry['grade']}", flush=True)
    except KeyboardInterrupt:
        pool.shutdown(wait=False, cancel_futures=True)
        stop_all()
        sys.exit("interrupted: the runs in progress are stopped and not recorded")
    pool.shutdown()


def run(arguments: argparse.Namespace) -> None:
    out = Path(arguments.out)
    out.mkdir(parents=True, exist_ok=True)
    chosen = chosen_tasks(arguments.only)
    found = verify(chosen)
    if found:
        sys.exit("\n".join([*found, "the hidden tests disagree with the seeds: run check"]))
    build()
    setup = setup_of(arguments.model, arguments.effort)
    planted = seeds()
    launch(
        chosen, arguments, out,
        lambda task, arm, number: run_once(task, planted.get(task.id), arm, number, setup, out),
    )


def cell(value) -> str:
    if value is None:
        return "-"
    return f"{value:.3g}" if isinstance(value, float) and value < 10 else f"{value:.0f}"


def report(arguments: argparse.Namespace) -> None:
    every = records(Path(arguments.out))
    columns = ["runs", *GRADES, "tokens", "seconds", "turns", "cost", "cost per right"]
    print("| arm | " + " | ".join(columns) + " |")
    print("|---" * (len(columns) + 1) + "|")
    for arm, row in summary(every).items():
        print(f"| {arm} | " + " | ".join(cell(row[column]) for column in columns) + " |")
    disagree = splits(every)
    print("\nTasks where the arms disagree: " + (", ".join(disagree) if disagree else "none"))


def main() -> None:
    shared = argparse.ArgumentParser(add_help=False)
    shared.add_argument("--out", default=str(BENCH / "results"))
    parser = argparse.ArgumentParser(description="Measure what formal adds to an agent that writes Lean.")
    commands = parser.add_subparsers(required=True)
    checking = commands.add_parser("check", parents=[shared], help="check each hidden test on the original and the seeded code")
    checking.add_argument("--only", nargs="*")
    checking.set_defaults(command=check)
    running = commands.add_parser("run", parents=[shared], help="run the agent on the tasks, in both arms")
    running.add_argument("--only", nargs="*")
    running.add_argument("--arms", nargs="+", choices=ARMS, default=list(ARMS))
    running.add_argument("--runs", type=int, default=3)
    running.add_argument("--jobs", type=int, default=1)
    running.add_argument("--model", default=MODEL)
    running.add_argument("--effort")
    running.set_defaults(command=run)
    reporting = commands.add_parser("report", parents=[shared], help="print the table of the recorded runs")
    reporting.set_defaults(command=report)
    arguments = parser.parse_args()
    arguments.command(arguments)


if __name__ == "__main__":
    main()
