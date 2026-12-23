# /// script
# requires-python = ">=3.11"
# ///
import argparse
import json
import random
import re
import subprocess
import sys
import tempfile
import tomllib
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from pathlib import Path

import bench

RESULTS = bench.BENCH / "results" / "claims"
MODEL = "claude-opus-5-6"
CALL_LIMIT = 5 * 60

ANSWER = """\
End with one line that holds only this JSON: {"faithful": true} or {"faithful": false}.
It is faithful when the properties state the whole requirement: for each input that the requirement covers, and each thing it says about the result. A stronger property is faithful too. How the function is computed does not matter."""

DIRECT = """\
Someone wrote a Lean 4 specification for this requirement. Say whether its properties state the whole requirement.

The requirement: {requirement}

The specification:

```lean
{spec}```

{answer}"""

DESCRIBE = """\
Here is a Lean 4 specification. Say in plain words what each `def … : Prop` guarantees. For each one, name the inputs it covers, each hypothesis that limits them, and each thing it says about the result. Also name what a reader could expect that it does not say. Read the definitions, not the names.

```lean
{spec}```"""

COMPARE = """\
Someone wrote a formal specification for a requirement. You do not see the specification. You see a description of what its properties guarantee, by a reader who did not see the requirement. Say whether the properties state the whole requirement.

The requirement: {requirement}

The description:

{description}

{answer}"""


@dataclass(frozen=True)
class Item:
    task: str
    kind: str
    requirement: str
    spec: str


def items() -> list[Item]:
    requirements = {task.id: f"{task.function}. {task.property}" for task in bench.tasks()}
    found = []
    for claim in tomllib.loads((bench.BENCH / "claims.toml").read_text())["claim"]:
        variants = [("faithful", claim["faithful"]), *((gap["kind"], gap["text"]) for gap in claim["gap"])]
        for kind, text in variants:
            spec = f"namespace Spec\n\n{claim['model']}\n{text}\nend Spec\n"
            found.append(Item(claim["task"], kind, requirements[claim["task"]], spec))
    return found


def ask(prompt: str, model: str) -> tuple[str, float]:
    with tempfile.TemporaryDirectory(prefix="formal-claims-") as scratch:
        run = Path(scratch)
        bench.start(run)
        argv = bench.agent_sandbox(run, "lean") + [
            bench.CLAUDE, "-p", prompt, "--safe-mode", "--no-session-persistence",
            "--output-format", "json", "--model", model, "--tools", "",
        ]
        done = subprocess.run(argv, capture_output=True, text=True, timeout=CALL_LIMIT)
    answer = json.loads(done.stdout)
    if answer.get("is_error"):
        raise RuntimeError(answer.get("result"))
    return answer["result"], answer.get("total_cost_usd") or 0.0


def verdict(answer: str) -> bool | None:
    found = re.findall(r'\{\s*"faithful"\s*:\s*(true|false)\s*\}', answer)
    return found[-1] == "true" if found else None


def judge(item: Item, arm: str, number: int, model: str) -> dict:
    record = {"task": item.task, "kind": item.kind, "arm": arm, "run": number, "model": model}
    try:
        if arm == "one call":
            answer, cost = ask(DIRECT.format(requirement=item.requirement, spec=item.spec, answer=ANSWER), model)
            texts = [answer]
        else:
            description, first = ask(DESCRIBE.format(spec=item.spec), model)
            answer, second = ask(
                COMPARE.format(requirement=item.requirement, description=description, answer=ANSWER), model
            )
            texts, cost = [description, answer], first + second
    except (RuntimeError, ValueError, subprocess.TimeoutExpired) as error:
        return {**record, "error": str(error)[:300]}
    return {**record, "faithful": verdict(answer), "cost": cost, "texts": texts}


def run(arguments: argparse.Namespace) -> None:
    arguments.out.mkdir(parents=True, exist_ok=True)
    path = arguments.out / "records.jsonl"
    key = lambda record: (record["task"], record["kind"], record["arm"], record["run"], record["model"])
    done = {key(record) for record in read(path) if "error" not in record}
    jobs = [
        (item, arm, number, arguments.model)
        for number in range(1, arguments.runs + 1)
        for item in items()
        for arm in ("one call", "two calls")
        if (item.task, item.kind, arm, number, arguments.model) not in done
    ]
    random.Random(195).shuffle(jobs)
    with ThreadPoolExecutor(arguments.jobs) as pool, path.open("a") as records:
        for done in as_completed([pool.submit(judge, *job) for job in jobs]):
            record = done.result()
            records.write(json.dumps(record) + "\n")
            records.flush()
            print(record["task"], record["kind"], record["arm"], record.get("faithful", record.get("error")), flush=True)


def read(path: Path) -> list[dict]:
    return [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []


def report(arguments: argparse.Namespace) -> None:
    records = [record for record in read(arguments.out / "records.jsonl") if "error" not in record]
    print("| Model | Arm | Gaps found | False alarms | No verdict | Cost |\n|---|---|---|---|---|---|")
    for model, arm in sorted({(record["model"], record["arm"]) for record in records}):
        mine = [record for record in records if (record["model"], record["arm"]) == (model, arm)]
        gaps = [record for record in mine if record["kind"] != "faithful"]
        whole = [record for record in mine if record["kind"] == "faithful"]
        found = sum(record["faithful"] is False for record in gaps)
        alarms = sum(record["faithful"] is False for record in whole)
        silent = sum(record["faithful"] is None for record in mine)
        cost = sum(record["cost"] for record in mine)
        print(f"| {model} | {arm} | {found} of {len(gaps)} | {alarms} of {len(whole)} | {silent} | ${cost:.2f} |")
    print("\nWrong answers:")
    wrong = Counter(
        (record["model"], record["arm"], record["task"], record["kind"])
        for record in records
        if record["faithful"] is not None and record["faithful"] != (record["kind"] == "faithful")
    )
    for place, count in sorted(wrong.items()):
        print(f"- {', '.join(place)}: {count}")


def check(arguments: argparse.Namespace) -> None:
    def tried(item: Item) -> str | None:
        with tempfile.TemporaryDirectory(prefix="formal-claims-") as scratch:
            folder = Path(scratch)
            (folder / "Spec.lean").write_text(item.spec)
            done = subprocess.run(
                ["env", f"PROOF_CACHE_DIR={folder / 'cache'}", f"LEAN_PROJECT_DIR={bench.LEAN_PROJECT}",
                 str(bench.FORMAL), "check", str(folder / "Spec.lean")],
                cwd=folder, capture_output=True, text=True,
            )
        wrong = done.returncode not in (0, 1) or "refuted" in done.stdout or "properties hold" not in done.stdout
        return f"{item.task}, {item.kind}:\n{done.stdout}{done.stderr}" if wrong else None

    with ThreadPoolExecutor(arguments.jobs) as pool:
        wrong = [answer for answer in pool.map(tried, items()) if answer]
    print("\n".join(wrong) or f"all {len(items())} specifications are read, and none is refuted")
    sys.exit(bool(wrong))


def main() -> None:
    parser = argparse.ArgumentParser(description="Measure who notices that a true spec misses its requirement.")
    parser.add_argument("command", choices=("check", "run", "report"))
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--model", default=MODEL)
    parser.add_argument("--out", type=Path, default=RESULTS)
    arguments = parser.parse_args()
    {"check": check, "run": run, "report": report}[arguments.command](arguments)


if __name__ == "__main__":
    main()
