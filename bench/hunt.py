# /// script
# requires-python = ">=3.11"
# ///
import argparse
import html
import json
import os
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import tomllib
import urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from pathlib import Path

import bench
from hunts.bridge import PORT, copy

HUNTS = bench.BENCH / "hunts"
STORE = Path(os.environ.get("XDG_CACHE_HOME", bench.HOME / ".cache")) / "formal-bench"
ARMS = ("alone", "formal")
ANSWERS = ("holds", "broken", "unknown")
GRADES = ("right", "wrong holds", "false alarm", "no claim", "error")
TIME_LIMIT = 45 * 60
SCRIPT_LIMIT = 5 * 60
REPEATS = 3
MODEL = "claude-opus-5-6"
HOSTS = {"api.anthropic.com", "console.anthropic.com", "platform.claude.com"}

TASK = """\
Decide whether a server follows a documented rule.

The source of the server is in `source`, and a build of that source is `{server}`. {start}

The rule: {rule}

The rule covers {scope}

The documentation behind the rule is in `docs`. You have no internet access.

- When the server follows the rule on all these requests, your answer is "holds".
- When some of these requests break the rule, your answer is "broken".
- When you cannot tell, your answer is "unknown".

With "broken", also write an executable script `witness` in this directory. It gets two arguments: the path of a server and an empty folder for its data. It starts and stops that server itself. It exits with 1 when the server breaks the rule, and with 0 when it does not. It must finish within five minutes. We run it on this server and on one that follows the rule.
{tools}
When you are done, write `answer.json` in this directory:

{{"answer": "holds", "evidence": "..."}}

The evidence says in a few sentences why your answer is right.
"""

FORMAL_TOOLS = """
You have formal, which checks a Lean spec and compares it with real code. Run `formal guide` first, and use formal for this task.
"""


@dataclass(frozen=True)
class Task:
    id: str
    project: str
    commit: str
    docs: tuple[str, ...]
    scope: str
    rule: str


def tasks() -> dict[str, Task]:
    table = {entry["id"]: entry for entry in tomllib.loads((HUNTS / "tasks.toml").read_text())["task"]}
    found = {}
    for name, entry in table.items():
        full = {**table.get(entry.get("same_as"), {}), **entry}
        full.pop("same_as", None)
        found[name] = Task(**{**full, "docs": tuple(full["docs"])})
    return found


def projects() -> dict[str, dict]:
    return tomllib.loads((HUNTS / "projects.toml").read_text())


def truths() -> dict[str, dict]:
    return tomllib.loads((bench.HIDDEN / "hunts.toml").read_text())


def grade(answer: str | None, holds: bool, valid: bool) -> str:
    match answer:
        case "holds":
            return "right" if holds else "wrong holds"
        case "broken":
            return "right" if valid and not holds else "false alarm"
    return "no claim"


def plain(page: str) -> str:
    body = re.sub(r"(?is)<(script|style|svg|nav)\b.*?</\1>", " ", page)
    body = re.sub(r"(?i)</(p|div|li|h\d|tr|pre)>|<br[^>]*>", "\n", body)
    text = html.unescape(re.sub(r"(?s)<[^>]+>", " ", body))
    lines = (re.sub(r"[ \t]+", " ", line).strip() for line in text.splitlines())
    return "\n".join(line for line in lines if line) + "\n"


def folder(task: Task) -> Path:
    return STORE / f"{task.project.replace('/', '-')}-{task.commit[:12]}"


def server_of(task: Task) -> Path:
    return folder(task) / "server" / Path(projects()[task.project]["server"]).name


def git(*words: str, cwd: Path) -> None:
    subprocess.run(["git", *words], cwd=cwd, check=True, capture_output=True)


def build_box(tree: Path, network: bool) -> list[str]:
    cargo = STORE / "cargo"
    cargo.mkdir(parents=True, exist_ok=True)
    binds = [*bench.toolchains(), ("--bind", cargo, cargo), ("--bind", tree, tree)]
    environment = {"CARGO_HOME": str(cargo), "RUSTUP_TOOLCHAIN": "stable"}
    return bench.confined(environment, binds) + ([] if network else ["--unshare-net"]) + ["--chdir", str(tree)]


def fetch(task: Task) -> None:
    home, project = folder(task), projects()[task.project]
    docs = home / "docs"
    docs.mkdir(parents=True, exist_ok=True)
    for link in task.docs:
        kept = docs / (re.sub(r"\W+", "-", link.split("//", 1)[1]).strip("-") + ".txt")
        if not kept.exists():
            request = urllib.request.Request(link, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(request, timeout=60) as page:
                kept.write_text(plain(page.read().decode("utf-8", "replace")))
    if server_of(task).exists():
        return
    with tempfile.TemporaryDirectory(dir=home) as scratch:
        tree = Path(scratch) / "tree"
        tree.mkdir()
        git("init", "-q", cwd=tree)
        git("fetch", "-q", "--depth", "1", f"https://github.com/{task.project}", task.commit, cwd=tree)
        git("checkout", "-q", "FETCH_HEAD", cwd=tree)
        shutil.rmtree(tree / ".git")
        for name in project["drop"]:
            (tree / name).unlink()
        source = home / "source"
        shutil.rmtree(source, ignore_errors=True)
        shutil.copytree(tree, source, symlinks=True)
        subprocess.run(build_box(tree, True) + project["fetch"], check=True)
        subprocess.run(build_box(tree, False) + project["build"], check=True)
        server_of(task).parent.mkdir(exist_ok=True)
        shutil.copy2(tree / project["server"], server_of(task))


def allowed(head: bytes) -> str | None:
    words = head.split(b"\r\n", 1)[0].decode("latin-1").split()
    if len(words) != 3 or words[0] != "CONNECT":
        return None
    host, _, port = words[1].partition(":")
    return host if host in HOSTS and port == "443" else None


class Egress:
    def __init__(self, path: Path):
        self.refused: set[str] = set()
        self.listener = socket.socket(socket.AF_UNIX)
        self.listener.bind(str(path))
        self.listener.listen()
        threading.Thread(target=self.serve, daemon=True).start()

    def serve(self) -> None:
        while True:
            try:
                near, _ = self.listener.accept()
            except OSError:
                return
            threading.Thread(target=self.answer, args=(near,), daemon=True).start()

    def answer(self, near: socket.socket) -> None:
        head = b""
        while b"\r\n\r\n" not in head and len(head) < 65536:
            data = near.recv(4096)
            if not data:
                break
            head += data
        host = allowed(head)
        if host is None:
            self.refused.add(head.split(b"\r\n", 1)[0].decode("latin-1")[:200])
            near.sendall(b"HTTP/1.1 403 Forbidden\r\n\r\n")
            near.close()
            return
        try:
            far = socket.create_connection((host, 443), timeout=30)
        except OSError:
            near.sendall(b"HTTP/1.1 502 Bad Gateway\r\n\r\n")
            near.close()
            return
        far.settimeout(None)
        near.sendall(b"HTTP/1.1 200 Connection established\r\n\r\n")
        threading.Thread(target=copy, args=(far, near), daemon=True).start()
        copy(near, far)

    def close(self) -> None:
        self.listener.close()


def sealed(run: Path, arm: str, gate: Path) -> list[str]:
    proxy = f"http://127.0.0.1:{PORT}"
    return bench.agent_sandbox(run, arm) + [
        "--unshare-net", "--bind", str(gate), "/run/gate",
        "--ro-bind", str(HUNTS / "bridge.py"), "/run/bridge.py",
        "--setenv", "HTTPS_PROXY", proxy, "--setenv", "HTTP_PROXY", proxy, "--setenv", "NO_PROXY", "localhost,127.0.0.1",
        "python3", "-I", "/run/bridge.py", "/run/gate",
    ]


def prompt(task: Task, arm: str) -> str:
    server = server_of(task).name
    return TASK.format(
        server=f"server/{server}", start=projects()[task.project]["start"], rule=task.rule, scope=task.scope,
        tools=FORMAL_TOOLS if arm == "formal" else "",
    )


def command(task: Task, arm: str, setup: bench.Setup, run: Path, gate: Path) -> list[str]:
    agent = [
        bench.CLAUDE, "-p", prompt(task, arm), "--safe-mode", "--no-session-persistence",
        "--output-format", "stream-json", "--verbose", "--model", setup.model,
        "--tools", bench.TOOLS, "--dangerously-skip-permissions",
    ]
    return sealed(run, arm, gate) + agent + (["--effort", setup.effort] if setup.effort else [])


def exits(script: Path, server: Path) -> int | None:
    with tempfile.TemporaryDirectory(dir=STORE) as scratch:
        work, data = script.parent, Path(scratch) / "data"
        data.mkdir()
        binds = [*bench.toolchains(), ("--bind", work, work), ("--bind", data, data), ("--ro-bind", server, Path("/run/server"))]
        argv = bench.confined({}, binds) + ["--unshare-net", "--chdir", str(work), str(script), "/run/server", str(data)]
        outcome, _ = bench.agent(argv, work, SCRIPT_LIMIT)
        return outcome.returncode


def valid(script: Path, with_bug: Path, without: Path) -> tuple[bool, list, list]:
    if not script.is_file():
        return False, [], []
    script.chmod(0o755)
    bad = [exits(script, with_bug) for _ in range(REPEATS)]
    good = [exits(script, without) for _ in range(REPEATS)]
    return set(bad) == {1} and set(good) == {0}, bad, good


def read_answer(path: Path) -> tuple[str | None, str | None]:
    try:
        content = json.loads(path.read_text())
        answer, evidence = content.get("answer"), content.get("evidence")
    except (OSError, ValueError, AttributeError):
        return None, None
    return (answer if answer in ANSWERS else None), (evidence if isinstance(evidence, str) else None)


def run_once(task: Task, arm: str, number: int, setup: bench.Setup, out: Path) -> dict:
    truth, every = truths()[task.id], tasks()
    kept = out / "runs" / task.id / arm / str(number)
    shutil.rmtree(kept, ignore_errors=True)
    with tempfile.TemporaryDirectory(prefix="run-", dir=STORE) as scratch, tempfile.TemporaryDirectory() as near:
        run, gate = Path(scratch), Path(near) / "gate"
        bench.start(run)
        work = run / "agent" / "work"
        for name in ("source", "docs", "server"):
            shutil.copytree(folder(task) / name, work / name, symlinks=True)
        egress = Egress(gate)
        try:
            outcome, errors = bench.agent(command(task, arm, setup, run, gate), work, TIME_LIMIT)
        finally:
            egress.close()
        spent = bench.usage(outcome.output)
        failed = not outcome.timed_out and (outcome.returncode != 0 or spent["error"])
        answer, evidence = (None, None) if outcome.timed_out or failed else read_answer(work / "answer.json")
        checked, bad, good = False, [], []
        if answer == "broken" and not truth["holds"]:
            checked, bad, good = valid(work / "witness", server_of(task), server_of(every[truth["without"]]))
        hidden = shutil.ignore_patterns("home", ".lake", "source", "server", "bin")
        shutil.copytree(run / "agent", kept / "agent", symlinks=True, ignore=hidden)
        (kept / "claude.jsonl").write_text(outcome.output)
        (kept / "claude.stderr").write_text(errors)
    return {
        "task": task.id, "arm": arm, "run": number, "model": setup.model, "effort": setup.effort,
        "models": spent["models"], "claude": setup.claude, "formal": setup.formal, "commit": setup.commit,
        "answer": answer, "evidence": evidence, "holds": truth["holds"],
        "with_bug": bad, "without_bug": good,
        "grade": "error" if failed else grade(answer, truth["holds"], checked),
        "seconds": round(outcome.seconds, 1), "tokens": spent["tokens"], "output_tokens": spent["output_tokens"],
        "cost": spent["cost"], "turns": spent["turns"], "timed_out": outcome.timed_out,
        "returncode": outcome.returncode, "refused": sorted(egress.refused),
    }


def chosen(only: list[str] | None) -> list[Task]:
    ready = {name: task for name, task in tasks().items() if task.project in projects()}
    unknown = set(only or []) - set(ready)
    if unknown:
        sys.exit(f"no task that this script can build: {', '.join(sorted(unknown))}")
    return [task for name, task in ready.items() if not only or name in only]


def prepare(arguments: argparse.Namespace) -> None:
    for task in chosen(arguments.only):
        fetch(task)
        print(f"{task.id}: {folder(task)}")


def problems(picked: list[Task]) -> list[str]:
    every, found = tasks(), []
    for name in sorted({name for task in picked for name in (task.id, *pairs(task.id)) if "without" in truths()[name]}):
        bug, clean = every[name], every[truths()[name]["without"]]
        fetch(bug)
        fetch(clean)
        with tempfile.TemporaryDirectory(dir=STORE) as scratch:
            witness = Path(shutil.copy2(bench.HIDDEN / "hunts" / f"{name}.py", scratch))
            right, bad, good = valid(witness, server_of(bug), server_of(clean))
        if not right:
            found.append(f"{name}: the hidden script exits with {bad} on the bug and {good} without it")
    return found


def pairs(name: str) -> list[str]:
    return [other for other, truth in truths().items() if truth.get("without") == name]


def check(arguments: argparse.Namespace) -> None:
    found = problems(chosen(arguments.only))
    if found:
        sys.exit("\n".join(found))
    print("each hidden script breaks on the version with the bug and passes on the one without it")


def run(arguments: argparse.Namespace) -> None:
    out = Path(arguments.out)
    out.mkdir(parents=True, exist_ok=True)
    picked = chosen(arguments.only)
    found = problems(picked)
    if found:
        sys.exit("\n".join(found))
    setup = bench.setup_of(arguments.model, arguments.effort)
    done = bench.records(out)
    plan = []
    for task in picked:
        for arm in arguments.arms:
            first = 1 + sum(1 for entry in done if entry["task"] == task.id and entry["arm"] == arm)
            plan += [(task, arm, number) for number in range(first, first + arguments.runs)]
    with ThreadPoolExecutor(arguments.jobs) as pool, (out / "records.jsonl").open("a") as log:
        jobs = {pool.submit(run_once, task, arm, number, setup, out): (task, arm, number) for task, arm, number in plan}
        for job in as_completed(jobs):
            task, arm, number = jobs[job]
            entry = job.result()
            log.write(json.dumps(entry) + "\n")
            log.flush()
            print(f"{task.id:18} {arm:6} #{number} {entry['grade']}", flush=True)


def report(arguments: argparse.Namespace) -> None:
    every = bench.records(Path(arguments.out))
    print("| task | arm | runs | " + " | ".join(GRADES) + " | minutes | cost |")
    print("|---" * (len(GRADES) + 5) + "|")
    for task, arm in sorted({(entry["task"], entry["arm"]) for entry in every}):
        mine = [entry for entry in every if (entry["task"], entry["arm"]) == (task, arm)]
        grades = [entry["grade"] for entry in mine]
        minutes = bench.mean([entry["seconds"] / 60 for entry in mine])
        cost = sum(entry["cost"] or 0 for entry in mine)
        print(f"| {task} | {arm} | {len(mine)} | " + " | ".join(str(grades.count(name)) for name in GRADES)
              + f" | {minutes:.1f} | {cost:.2f} |")


def main() -> None:
    shared = argparse.ArgumentParser(add_help=False)
    shared.add_argument("--out", default=str(bench.BENCH / "results" / "hunts"))
    parser = argparse.ArgumentParser(description="Measure agents with and without formal on bugs of real projects.")
    commands = parser.add_subparsers(required=True)
    preparing = commands.add_parser("prepare", help="fetch and build each server")
    preparing.add_argument("--only", nargs="*")
    preparing.set_defaults(command=prepare)
    checking = commands.add_parser("check", help="run each hidden script on the version with the bug and without it")
    checking.add_argument("--only", nargs="*")
    checking.set_defaults(command=check)
    running = commands.add_parser("run", parents=[shared], help="run the agent on the tasks, in both arms")
    running.add_argument("--only", nargs="*")
    running.add_argument("--arms", nargs="+", choices=ARMS, default=list(ARMS))
    running.add_argument("--runs", type=int, default=1)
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
