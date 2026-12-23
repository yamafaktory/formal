# /// script
# requires-python = ">=3.11"
# ///
import argparse
import json
import re
import shutil
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict
from pathlib import Path

import bench

MODELS = bench.BENCH / "protocols"
RESULTS = bench.BENCH / "results" / "protocols"
NAMES = (
    "TwoThreadMutex",
    "ReadersWriters",
    "SimpleAllocator",
    "Ewd840",
    "CigaretteSmokers",
    "LamportMutex",
    "TwoPhase",
    "GermanData",
    "Bosco",
    "Sailfish",
    "TwoPhaseRefines",
    "Ewd840Refines",
    "GermanRefines",
    "EtcdRaftFull",
)
MODEL = "claude-opus-5-6"
AGENT_MINUTES = 40

PROMPT = """\
`{name}.lean` in this directory is a Lean model of a protocol, with the properties it must satisfy.

Prove every property that `formal check {name}.lean` does not prove by itself. Run `formal guide machines` first. Write each proof in `proofs/{name}/<property>.lean`, as the output of `formal check` says. Leave `{name}.lean` as it is: only the proofs count. When a property is false, say so and give the actions that break it.

You have {minutes} minutes. Write each finished proof to its file as soon as formal accepts it, because the time can run out.
"""


def checked(folder: Path, name: str) -> tuple[list[str], list[str], float]:
    with tempfile.TemporaryDirectory(prefix="formal-protocols-") as cache:
        started = time.monotonic()
        output = bench.output_of(
            ["env", f"PROOF_CACHE_DIR={cache}", f"LEAN_PROJECT_DIR={bench.LEAN_PROJECT}",
             str(bench.FORMAL), "check", str(folder / f"{name}.lean")],
            folder,
        )
        seconds = time.monotonic() - started
    proved = re.findall(r"^✓ (\S+)", output, re.MULTILINE)
    left = re.findall(r"^[·✗] (\S+)  (?:refuted|.*proof)", output, re.MULTILINE)
    if not proved and not left:
        sys.exit(f"{name}: formal named no property\n{output[-2000:]}")
    return proved, left, seconds


def write(record: dict, model: str = "none", effort: str | None = None) -> None:
    record["setup"] = asdict(bench.setup_of(model, effort))
    RESULTS.mkdir(parents=True, exist_ok=True)
    with bench.RUNNING_LOCK, (RESULTS / "records.jsonl").open("a") as records:
        records.write(json.dumps(record) + "\n")
    print(json.dumps(record), flush=True)


def without_agent(name: str, arm: str) -> list[str]:
    with tempfile.TemporaryDirectory(prefix="formal-protocols-") as scratch:
        folder = Path(scratch)
        shutil.copy2(MODELS / f"{name}.lean", folder)
        if arm == "kept" and (MODELS / "proofs" / name).is_dir():
            shutil.copytree(MODELS / "proofs" / name, folder / "proofs" / name)
        proved, left, seconds = checked(folder, name)
    write({"spec": name, "arm": arm, "proved": proved, "open": left, "seconds": round(seconds, 1)})
    return left


def with_agent(name: str, arguments: argparse.Namespace) -> list[str]:
    arguments.work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="formal-protocols-", dir=arguments.work) as scratch:
        run = Path(scratch)
        bench.start(run)
        work = run / "agent" / "work"
        shutil.copy2(MODELS / f"{name}.lean", work)
        prompt = PROMPT.format(name=name, minutes=arguments.minutes)
        argv = bench.agent_sandbox(run, "formal") + [
            bench.CLAUDE, "-p", prompt, "--safe-mode", "--no-session-persistence",
            "--output-format", "stream-json", "--verbose", "--model", arguments.model,
            "--tools", bench.TOOLS, "--dangerously-skip-permissions",
        ] + (["--effort", arguments.effort] if arguments.effort else [])
        outcome, errors = bench.agent(argv, work)
        kept = RESULTS / "runs" / name
        shutil.rmtree(kept, ignore_errors=True)
        kept.mkdir(parents=True)
        shutil.copy2(MODELS / f"{name}.lean", kept)
        if (work / "proofs").is_dir():
            shutil.copytree(work / "proofs", kept / "proofs")
        (kept / "claude.jsonl").write_text(outcome.output)
        (kept / "claude.stderr").write_text(errors)
    proved, left, seconds = checked(kept, name)
    spent = bench.usage(outcome.output)
    write({
        "spec": name, "arm": "agent", "proved": proved, "open": left, "seconds": round(seconds, 1),
        "agent_seconds": round(outcome.seconds), "timed_out": outcome.timed_out,
        **{key: spent[key] for key in ("cost", "turns", "output_tokens", "models", "error")},
    }, arguments.model, arguments.effort)
    return left


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("arm", choices=("alone", "agent", "kept"))
    parser.add_argument("--only", nargs="+", choices=NAMES, default=NAMES)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--model", default=MODEL)
    parser.add_argument("--effort", choices=("low", "medium", "high", "xhigh", "max"))
    parser.add_argument("--minutes", type=int, default=AGENT_MINUTES)
    parser.add_argument("--work", type=Path, default=Path(tempfile.gettempdir()))
    arguments = parser.parse_args()
    bench.TIME_LIMIT = arguments.minutes * 60
    with ThreadPoolExecutor(arguments.jobs) as pool:
        runs = [
            pool.submit(with_agent, name, arguments) if arguments.arm == "agent" else pool.submit(without_agent, name, arguments.arm)
            for name in arguments.only
        ]
        left = [name for run in runs for name in run.result()]
    if arguments.arm == "kept" and left:
        sys.exit(f"no proof holds for {', '.join(left)}")


if __name__ == "__main__":
    main()
