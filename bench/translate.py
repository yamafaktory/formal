# /// script
# requires-python = ">=3.14"
# ///
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
import tomllib
from collections.abc import Callable
from dataclasses import dataclass
from functools import cache
from itertools import takewhile
from pathlib import Path

BENCH = Path(__file__).resolve().parent
ROOT = BENCH.parent
MODELS = BENCH / "models"
VENDOR = BENCH / "vendor"
ANSWER = MODELS / "answer"
FORMAL = ROOT / "rust" / "target" / "release" / "formal"
OUT = BENCH / "results" / "translate"
STEPS = ("drawn", "bounds", "constants", "separation", "second", "missed")
STEP_NAMES = {
    "drawn": "edges and draws",
    "bounds": "the numerals of `valid`",
    "constants": "the code's constants",
    "separation": "inputs that tell mutants apart",
    "second": "a second model",
    "missed": "no input",
}
LANGUAGES = {".go": "go", ".py": "python", ".rs": "rust", ".ts": "typescript"}
MODEL = re.compile(
    r"^namespace (?P<namespace>\S+)$.*?^/-- code: vendor/(?P<file>\S+) (?P<function>\S+) -/\n"
    r"def (?P<short>\S+) \(\w+ : (?P<input>[^)]+)\) : (?P<output>.+?) :=",
    re.MULTILINE | re.DOTALL,
)


@dataclass(frozen=True)
class Task:
    id: str
    spec: str
    namespace: str
    file: str
    function: str
    short: str
    input: str
    output: str

    @property
    def lean(self) -> str:
        return f"{self.namespace}.{self.short}"

    @property
    def language(self) -> str:
        return LANGUAGES[Path(self.file).suffix]

    @classmethod
    def read(cls, id: str, spec: str, text: str) -> "Task":
        found = MODEL.search(text)
        if found is None:
            raise ValueError(f"{id}: {spec} names no code above the function it compares")
        return cls(id=id, spec=spec, **found.groupdict())


@dataclass(frozen=True)
class Seed:
    task: str
    name: str
    kind: str
    find: str
    replace: str
    witness: str


def tasks() -> list[Task]:
    return [model(path.parent.name) for path in sorted(MODELS.glob("*/Spec.lean"))]


def model(id: str, spec: str = "Spec.lean") -> Task:
    return Task.read(id, spec, (MODELS / id / spec).read_text())


def seeds() -> list[Seed]:
    return [Seed(**entry) for entry in tomllib.loads((MODELS / "seeds.toml").read_text())["seed"]]


def seeded(text: str, seed: Seed) -> str:
    if text.count(seed.find) != 1:
        raise ValueError(f"{seed.task} {seed.name}: the text to replace is not there exactly once")
    return text.replace(seed.find, seed.replace)


def probes(text: str, task: Task) -> str:
    valid = f"def {task.short}.valid" in text
    lines = []
    probed = (("bare", "vendor/none/missing", False), ("bounded", "vendor/none/missing", valid))
    for probe, path, bounded in (*probed, ("seeded", f"vendor/{task.file}", valid)):
        name = f"formal_probe_{probe}"
        lines += [
            f"/-- code: {path} {task.function} -/",
            f"def {name} (input : {task.input}) : {task.output} := default",
            f"def {name}.inputs := {task.short}.inputs",
        ]
        if bounded:
            lines.append(f"def {name}.valid := {task.short}.valid")
    listed = f"({task.short}.inputs).contains input"
    if valid:
        listed += f" && {task.short}.valid input"
    lines += [
        f"/-- code: vendor/none/missing {task.function} -/",
        f"def formal_probe_listed (input : {task.input}) : {task.output} := default",
        f"def formal_probe_listed.inputs := {task.short}.inputs",
        f"def formal_probe_listed.valid (input : {task.input}) : Bool := {listed}",
    ]
    end = f"end {task.namespace}"
    if text.count(end) != 1:
        raise ValueError(f"{task.id}: the spec does not end its namespace once")
    return text.replace(end, "\n".join(lines) + f"\n\n{end}")


def relisted(text: str, task: Task, listed: Callable[[str], str]) -> str:
    line = re.compile(rf"(def {re.escape(task.short)}\.inputs : [^\n]*:= )\[([^\n]*)\]$", re.MULTILINE)
    if len(line.findall(text)) != 1:
        raise ValueError(f"{task.id}: the spec does not list its inputs on one line")
    return line.sub(lambda found: f"{found.group(1)}[{listed(found.group(2))}]", text)


def witnessed(text: str, task: Task, witness: str) -> str:
    return relisted(text, task, lambda listed: f"{witness}, {listed}")


def emptied(text: str, task: Task) -> str:
    return relisted(text, task, lambda _: "")


def difference(output: str, lean: str) -> object | None:
    for line in output.splitlines():
        if line.startswith(f"✗ {lean}  differs from "):
            at = line.index(" at ") + len(" at ")
            text = line[at:line.rindex(": spec ")]
            return json.loads(text)
    return None


def advice(output: str, lean: str) -> list[str]:
    lines = output.splitlines()
    for index, line in enumerate(lines):
        if line[2:].startswith(f"{lean}  "):
            return [kept.strip() for kept in takewhile(lambda kept: kept.startswith("  "), lines[index + 1:])]
    return []


def step(found: object | None, sets: dict[str, list]) -> str:
    if found is None:
        return "missed"
    return next(name for name in STEPS if found in sets[name])


def answer(task: Task, folder: Path, inputs: Path, answers: Path) -> None:
    code = str(VENDOR / task.file)
    spread = str(task.input.count("×") + 1) if "×" in task.input else "0"
    match task.language:
        case "python":
            argv = [sys.executable, "-I", str(ANSWER / "answer.py"), code, task.function, spread]
        case "typescript":
            argv = ["node", str(ANSWER / "answer.ts"), code, task.function, spread]
        case "rust":
            argv = [str(rust_answer()), task.function]
        case "go":
            argv = [str(go_answer()), task.function]
        case other:
            raise ValueError(f"no answer runs {other}")
    subprocess.run([*argv, str(inputs), str(answers), task.lean], cwd=folder, check=True)


@cache
def rust_answer() -> Path:
    target = OUT / "answer-target"
    subprocess.run(
        ["cargo", "build", "--release", "--locked", "--quiet", "--manifest-path", str(ANSWER / "rust" / "Cargo.toml")],
        env={**os.environ, "CARGO_TARGET_DIR": str(target)},
        check=True,
        capture_output=True,
    )
    return target / "release" / "answer"


@cache
def go_answer() -> Path:
    built = OUT / "answer-go"
    subprocess.run(["go", "build", "-o", str(built), "."], cwd=ANSWER / "go", check=True, capture_output=True)
    return built


def formal(folder: Path, cache: Path, *args: str) -> tuple[str, float]:
    started = time.monotonic()
    done = subprocess.run(
        [str(FORMAL), "check", *args],
        cwd=folder,
        env={**os.environ, "PROOF_CACHE_DIR": str(cache / "proofs"), "FORMAL_RESULTS_DIR": str(cache / "results")},
        capture_output=True,
        text=True,
    )
    if done.returncode >= 2:
        raise RuntimeError(f"formal check {' '.join(args)} in {folder}: {done.stderr.strip()}")
    return done.stdout, time.monotonic() - started


def workspace(work: Path, task: Task, spec: str) -> Path:
    shutil.rmtree(work, ignore_errors=True)
    folder = work / "models" / task.id
    folder.mkdir(parents=True)
    (work / "vendor").symlink_to(VENDOR)
    (folder / "Spec.lean").write_text(spec)
    shutil.copy(MODELS / task.id / "Second.lean", folder / "Second.lean")
    return folder


def inputs_of(path: Path) -> dict[str, list]:
    return json.loads(path.read_text())


def compared(task: Task, folder: Path, cache: Path, *extra: str) -> tuple[str, float, list]:
    _, drawing = formal(folder, cache, task.spec, *extra, "--inputs", "inputs.json")
    answer(task, folder, folder / "inputs.json", folder / "answers.json")
    output, comparing = formal(folder, cache, task.spec, *extra, "--answers", "answers.json")
    return output, drawing + comparing, inputs_of(folder / "inputs.json")[task.lean]


def probed(task: Task, text: str, work: Path) -> dict[str, list]:
    folder = workspace(work, task, probes(text, task))
    formal(folder, work.with_name(f"{work.name}-cache"), "Spec.lean", "--inputs", "inputs.json")
    given = inputs_of(folder / "inputs.json")
    namespace = task.namespace
    return {
        "listed": given[f"{namespace}.formal_probe_listed"],
        "drawn": given[f"{namespace}.formal_probe_bare"],
        "bounds": given[f"{namespace}.formal_probe_bounded"],
        "constants": given[f"{namespace}.formal_probe_seeded"],
    }


def measure(task: Task, seed: Seed | None, listed: list, sets: dict[str, list], work: Path, version: str) -> dict:
    text = (MODELS / task.id / "Spec.lean").read_text()
    spec = seeded(text, seed) if seed else text
    name = seed.name if seed else "none"
    folder = workspace(work / f"{name}-examples", task, spec)
    examples = difference(compared(task, folder, work / f"{name}-examples-cache")[0], task.lean)
    folder = workspace(work / name, task, emptied(spec, task))
    alone, first, separated = compared(task, folder, work / f"{name}-cache")
    paired, second, joined = compared(task, folder, work / f"{name}-second-cache", "--second", "Second.lean")
    found = difference(paired, task.lean)
    caught = step(found, {**sets, "separation": separated, "second": joined})
    return {
        "task": task.id,
        "seed": name,
        "kind": seed.kind if seed else None,
        "step": caught,
        "examples": examples in listed,
        "input": found,
        "advice": advice(alone, task.lean),
        "matched": f"✓ {task.lean}  matches" in paired,
        "seconds": round(first, 2),
        "second_seconds": round(second, 2),
        "inputs": len(separated),
        "second_inputs": len(joined),
        "formal": version,
    }


def check(chosen: list[Task], planted: list[Seed], work: Path) -> list[str]:
    problems = []
    for task in chosen:
        original = (MODELS / task.id / "Spec.lean").read_text()
        for each in (task, model(task.id, "Second.lean")):
            folder = workspace(work / task.id / each.spec, task, original)
            output = compared(each, folder, work / task.id / f"{each.spec}-cache")[0]
            if f"✓ {each.lean}  matches" not in output:
                problems.append(f"{task.id}: {each.spec} does not match the code\n{output}")
        for seed in [seed for seed in planted if seed.task == task.id]:
            spec = witnessed(seeded(original, seed), task, seed.witness)
            folder = workspace(work / task.id / seed.name, task, spec)
            output = compared(task, folder, work / task.id / f"{seed.name}-cache")[0]
            if difference(output, task.lean) is None:
                problems.append(f"{task.id} {seed.name}: the witness does not tell the seed from the code")
    return problems


def run(chosen: list[Task], planted: list[Seed], work: Path, out: Path) -> None:
    out.mkdir(parents=True, exist_ok=True)
    version = subprocess.run([str(FORMAL), "--version"], capture_output=True, text=True, check=True).stdout.strip()
    with open(out / "records.jsonl", "a") as records:
        for task in chosen:
            shutil.rmtree(work / task.id, ignore_errors=True)
            text = (MODELS / task.id / "Spec.lean").read_text()
            listed = probed(task, text, work / task.id / "probe-examples")["listed"]
            sets = probed(task, emptied(text, task), work / task.id / "probe")
            for seed in [None, *[seed for seed in planted if seed.task == task.id]]:
                record = measure(task, seed, listed, sets, work / task.id, version)
                records.write(json.dumps(record, ensure_ascii=False) + "\n")
                records.flush()
                print(f"{task.id} {record['seed']}: {record['step']}, examples {record['examples']}", flush=True)


def report(out: Path) -> str:
    latest = {}
    for line in open(out / "records.jsonl"):
        record = json.loads(line)
        latest[record["task"], record["seed"]] = record
    records = list(latest.values())
    planted = [record for record in records if record["seed"] != "none"]
    lines = [f"{len(planted)} planted bugs over {len({r['task'] for r in records})} functions", ""]
    lines.append("| Caught by | Bugs | Share |")
    lines.append("|---|---|---|")
    for name in STEPS:
        count = sum(record["step"] == name for record in planted)
        lines.append(f"| {STEP_NAMES[name]} | {count} | {count / len(planted):.0%} |")
    examples = sum(record["examples"] for record in planted)
    lines += ["", f"The spec's own examples alone catch {examples} of the {len(planted)}."]
    lines += ["", "| Kind | Bugs | Missed |", "|---|---|---|"]
    for kind in sorted({record["kind"] for record in planted}):
        of_kind = [record for record in planted if record["kind"] == kind]
        missed = [f"{r['task']} {r['seed']}" for r in of_kind if r["step"] == "missed"]
        lines.append(f"| {kind} | {len(of_kind)} | {', '.join(missed) or '0'} |")
    controls = [record for record in records if record["seed"] == "none"]
    wrong = [record["task"] for record in controls if not record["matched"]]
    seconds = sum(record["seconds"] for record in records) / len(records)
    second = sum(record["second_seconds"] for record in records) / len(records)
    versions = sorted({record["formal"] for record in records})
    lines += [
        "",
        f"Correct models that do not match their code: {', '.join(wrong) or 'none'}.",
        f"Mean time of `formal check --inputs` and `--answers` on a cold cache: {seconds:.1f} s alone, "
        f"{second:.1f} s with `--second`.",
        f"Measured with {', '.join(versions)}.",
    ]
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description="Plant translation bugs in Lean models and see which step of formal catches them.")
    parser.add_argument("command", choices=("check", "run", "report"))
    parser.add_argument("--only", nargs="*", help="task ids")
    parser.add_argument("--out", type=Path, default=OUT)
    parser.add_argument("--work", type=Path, default=OUT / "work")
    options = parser.parse_args()
    every = tasks()
    unknown = set(options.only or []) - {task.id for task in every}
    if unknown:
        sys.exit(f"no such task: {', '.join(sorted(unknown))}")
    chosen = [task for task in every if not options.only or task.id in options.only]
    match options.command:
        case "check":
            problems = check(chosen, seeds(), options.work / "check")
            print("\n".join(problems) or "every model matches its code, and every witness tells its seed apart")
            sys.exit(1 if problems else 0)
        case "run":
            run(chosen, seeds(), options.work / "run", options.out)
        case "report":
            print(report(options.out))


if __name__ == "__main__":
    main()
