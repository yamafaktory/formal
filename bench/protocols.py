# /// script
# requires-python = ">=3.11"
# ///
import argparse
import json
import re
import shutil
import sys
import tempfile
import threading
import time
import uuid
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
)
ALONE = ("SimpleMutex", "Peterson", "Ticket", "TicketNested", "AlternatingBit", "BlockingQueue", "AtomicBakery")
LARGE = ("EtcdRaftFull", "HashicorpRaft", "IvyTlb", "OpenAddressing")
MODEL = "claude-opus-5-6"
AGENT_MINUTES = 40
PAUSE = 15 * 60
MOST_PAUSES = 40
MOST_PARTS = 30
WAITED_OUT = (
    r"(hit|reached) your (?!.*spend).*limit|usage limit|rate.?limit|overloaded|API Error: 5\d\d|connection error"
    r"|unable to connect|OAuth session expired"
)
REFUSED_WITHIN = 60
STOPPED = threading.Event()

PROMPT = """\
`{name}.lean` in this directory is a Lean model of a protocol, with the properties it must satisfy.

Prove every property that `formal check {name}.lean` does not prove by itself. Run `formal guide machines` first. Write the proofs in `proofs/{name}/`, as the guide says. Leave `{name}.lean` as it is: only the proofs count. When a property is false, say so and give the actions that break it.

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


def keep(run: Path, name: str, parts: list[tuple[bench.Outcome, str]]) -> Path:
    last = RESULTS / "runs" / name
    kept = last.with_name(f"{name}.new")
    shutil.rmtree(kept, ignore_errors=True)
    kept.mkdir(parents=True)
    shutil.copy2(MODELS / f"{name}.lean", kept)
    proofs = run / "agent" / "work" / "proofs"
    if proofs.is_dir():
        shutil.copytree(proofs, kept / "proofs")
    (kept / "claude.jsonl").write_text("".join(outcome.output for outcome, _ in parts))
    (kept / "claude.stderr").write_text("".join(errors for _, errors in parts))
    shutil.rmtree(last, ignore_errors=True)
    return kept.rename(last)


def can_wait_out(output: str) -> bool:
    said = [str(event.get("result")) for event in bench.events(output) if event.get("type") == "result"]
    return any(re.search(WAITED_OUT, text, re.IGNORECASE) for text in said)


def attended(name: str, prompt: str, run: Path, arguments: argparse.Namespace) -> list[tuple[bench.Outcome, str]]:
    work = run / "agent" / "work"
    session = str(uuid.uuid4())
    options = [
        "--safe-mode", "--output-format", "stream-json", "--verbose", "--model", arguments.model,
        "--tools", bench.TOOLS, "--dangerously-skip-permissions",
        *(["--effort", arguments.effort] if arguments.effort else []),
    ]
    say = prompt
    parts = []
    pauses = 0
    finished = 0
    left = arguments.minutes * 60.0
    while left > 0:
        if STOPPED.is_set():
            raise InterruptedError(name)
        started = any((run / "agent" / "home" / ".claude").rglob(f"{session}.jsonl"))
        argv = [
            *bench.agent_sandbox(run, "formal"), bench.CLAUDE, "-p", say if started else prompt,
            "--resume" if started else "--session-id", session, *options,
        ]
        outcome, errors = bench.agent(argv, work, left)
        parts.append((outcome, errors))
        kept = keep(run, name, parts)
        if STOPPED.is_set():
            raise InterruptedError(name)
        left -= outcome.seconds
        if outcome.timed_out:
            break
        if outcome.returncode != 0 or bench.usage(outcome.output)["error"]:
            pauses = 1 if outcome.seconds > REFUSED_WITHIN else pauses + 1
            if pauses > MOST_PAUSES or not can_wait_out(outcome.output):
                break
            print(f"{name}: the service refuses the agent, which goes on in {PAUSE // 60} minutes", flush=True)
            if STOPPED.wait(PAUSE):
                raise InterruptedError(name)
            say = "Go on."
        else:
            pauses = 0
            finished += 1
            _, still_open, _ = checked(kept, name)
            if not still_open or finished >= MOST_PARTS:
                break
            say = f"These properties are still open: {', '.join(still_open)}. You have {left // 60:.0f} minutes left. Go on."
    return parts


def with_agent(name: str, arguments: argparse.Namespace) -> list[str]:
    arguments.work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="formal-protocols-", dir=arguments.work) as scratch:
        run = Path(scratch)
        bench.start(run)
        work = run / "agent" / "work"
        shutil.copy2(MODELS / f"{name}.lean", work)
        prompt = PROMPT.format(name=name, minutes=arguments.minutes)
        parts = attended(name, prompt, run, arguments)
    proved, left, seconds = checked(RESULTS / "runs" / name, name)
    spent = [bench.usage(outcome.output) for outcome, _ in parts]
    costs = [part["cost"] for part in spent]
    write({
        "spec": name, "arm": "agent", "proved": proved, "open": left, "seconds": round(seconds, 1),
        "agent_seconds": round(sum(outcome.seconds for outcome, _ in parts)),
        "timed_out": parts[-1][0].timed_out, "parts": len(parts),
        "cost": None if None in costs else sum(costs),
        "turns": sum(part["turns"] or 0 for part in spent),
        "output_tokens": sum(part["output_tokens"] for part in spent),
        "models": sorted({model for part in spent for model in part["models"]}),
        "error": spent[-1]["error"],
    }, arguments.model, arguments.effort)
    return left


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("arm", choices=("alone", "agent", "kept"))
    parser.add_argument("--only", nargs="+", choices=NAMES + LARGE + ALONE)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--model", default=MODEL)
    parser.add_argument("--effort", choices=("low", "medium", "high", "xhigh", "max"))
    parser.add_argument("--minutes", type=int, default=AGENT_MINUTES)
    parser.add_argument("--work", type=Path, default=Path(tempfile.gettempdir()))
    arguments = parser.parse_args()
    names = arguments.only or (NAMES + LARGE if arguments.arm == "kept" else NAMES)
    pool = ThreadPoolExecutor(arguments.jobs)
    try:
        runs = [
            pool.submit(with_agent, name, arguments) if arguments.arm == "agent" else pool.submit(without_agent, name, arguments.arm)
            for name in names
        ]
        left = [name for run in runs for name in run.result()]
    except KeyboardInterrupt:
        STOPPED.set()
        pool.shutdown(wait=False, cancel_futures=True)
        bench.stop_all()
        pool.shutdown()
        sys.exit("interrupted: the runs in progress are stopped and not recorded")
    pool.shutdown()
    if arguments.arm == "kept" and left:
        sys.exit(f"no proof holds for {', '.join(left)}")


if __name__ == "__main__":
    main()
