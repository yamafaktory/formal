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
from pathlib import Path

import bench

RECORD = bench.BENCH / "proofs.json"
PAGE = bench.ROOT / "docs" / "proofs.md"
MACHINES = "tests/fixtures/machines"
IC3SYN = ("QuorumLeaderElection", "ShardedKv", "Lockserv", "ConsensusForall", "SimpleElection", "ConsensusEpr")
FOLDERS = ("bench/held_out", "bench/held_out/stated", "bench/ic3syn", "bench/protocols")
INSTANCES = ("Small", "SailfishQuorums")
VERDICT = re.compile(r"^([✓✗·]) (\S+)  (.*)$", re.MULTILINE)


HEAD = """\
# The proofs that formal checks

This page lists the models in this repository whose properties are proved. **formal** proves {alone} of these properties alone,
with no proof file and no language model. An agent wrote the proofs of the other {agent}. In all, {proved} properties hold.

**formal** trusts no solver: Lean's kernel checks every proof, and a second kernel replays the ones your agent writes.

- **Check** is the time of one `formal check` of the whole model with an empty cache, on an Intel i9-13900H laptop with Lean 4.37.0.
  For **formal** alone the check runs without any proof file. For an agent it runs with the proof files. Up to three checks ran side by side.
- A property that ends in `.always` holds in every state the model can reach. The others say what must happen in the end.
  `preserved` of `SimpleMutex` is the exception: it says that one step from any state keeps the invariant.
- Each proof is about the model, not about the program that the model describes. Some models with a quorum fix 3 nodes.
- `uv run bench/proofs.py` runs all checks again. It writes [the record](../bench/proofs.json) and this page.
- Two folders are not on this page. [`proofs/`](../proofs) holds the proofs about the code of **formal** itself.
  [`tests/fixtures/machines`](../tests/fixtures/machines/README.md) holds the models of the tests. Only six of them are here, under IC3Syn.
"""
GROUPS = (
    (
        "Locks and other models from outside",
        ("bench/held_out",),
        "[`bench/held_out`](../bench/held_out/README.md) says where each model comes from, and how **formal** first did on it.",
    ),
    (
        "TLAPS-Bench",
        ("bench/protocols",),
        "[`bench/protocols`](../bench/protocols/README.md) holds models of specifications of "
        "[TLAPS-Bench](https://github.com/specular-org/TLAPS-Bench).",
    ),
    (
        "IC3Syn",
        ("bench/ic3syn", MACHINES),
        "[`bench/ic3syn`](../bench/ic3syn/README.md) holds models of the 29 protocols of "
        "[IC3Syn](https://arxiv.org/abs/2605.24619), under their names in the paper.",
    ),
)
TAIL = """\
## What is not proved

A refuted property is false: **formal** shows a run that breaks it. For an open one, there is neither a proof nor such a run.
The open properties of `Snapshot` and `SzymanskiFlag` are proved when the spec states a measure, as the section above shows.

| Model | Property | Result |
|---|---|---|
"""


LARGE = {
    "EtcdRaftFull": "the full Raft of etcd",
    "HashicorpRaft": "HashiCorp's Raft",
    "IvyTlb": "Ivy's TLB shootdown",
    "OpenAddressing": "the hash table of TLC",
}
OPENS = "<!-- proofs -->\n"
CLOSES = "<!-- end of proofs -->"
SITE = bench.ROOT / "site" / "index.html"


STATED = (
    "With a stated measure",
    ("bench/held_out/stated",),
    "Two of the models above, with a measure that an agent wrote in the spec, and for `SzymanskiFlag` with nine invariants. **formal** "
    "writes these proofs itself. The numbers at the top of this page leave them out.",
)


def models() -> list[str]:
    found = [
        f"{folder}/{path.name}"
        for folder in FOLDERS
        for path in sorted((bench.ROOT / folder).glob("*.lean"))
        if not path.stem.endswith(INSTANCES)
    ]
    return sorted(found + [f"{MACHINES}/{name}.lean" for name in IC3SYN])


def state(mark: str, said: str) -> str:
    if mark == "✓":
        return "formal" if "own tactics" in said else "agent"
    return "refuted" if said.startswith("refuted") else "open"


def checked(path: Path) -> tuple[dict[str, str], int]:
    with tempfile.TemporaryDirectory(prefix="formal-proofs-") as cache:
        started = time.monotonic()
        output = bench.output_of(
            ["env", f"PROOF_CACHE_DIR={cache}", f"LEAN_PROJECT_DIR={bench.LEAN_PROJECT}",
             str(bench.FORMAL), "check", str(path)],
            path.parent,
        )
        seconds = round(time.monotonic() - started)
    properties = {name: state(mark, said) for mark, name, said in VERDICT.findall(output)}
    if not properties:
        sys.exit(f"{path}: formal named no property\n{output[-2000:]}")
    return dict(sorted(properties.items())), seconds


def recorded(model: str) -> dict:
    path = bench.ROOT / model
    properties, seconds = checked(path)
    entry = {"model": model, "seconds": seconds}
    if "agent" in properties.values():
        with tempfile.TemporaryDirectory(prefix="formal-proofs-") as bare:
            alone, entry["alone"] = checked(Path(shutil.copy2(path, bare)))
        properties |= {name: said for name, said in alone.items() if said == "formal"}
    entry["properties"] = properties
    print(entry, flush=True)
    return entry


def record(arguments: argparse.Namespace) -> None:
    kept = {entry["model"]: entry for entry in json.loads(RECORD.read_text())} if RECORD.exists() else {}
    every = models()
    wanted = [model for model in every if not arguments.only or Path(model).stem in arguments.only]
    with ThreadPoolExecutor(arguments.jobs) as pool:
        kept |= {entry["model"]: entry for entry in pool.map(recorded, wanted)}
    entries = [kept[model] for model in every if model in kept]
    RECORD.write_text(json.dumps(entries, indent=1, ensure_ascii=False) + "\n")


def described() -> dict[tuple[str, str], str]:
    found = {("protocols", name): what for name, what in LARGE.items()}
    for folder, pattern in (
        ("held_out", r"^\| \[`(\w+)`\]\(\w+\.lean\) \| ([^|]+) \|"),
        ("protocols", r"^\| (\w+) \| ([^|]+) \| \d+ of \d+ \|"),
        ("ic3syn", r"^\| \d+ \| `([^`]+)` \| \[`(\w+)`\]"),
    ):
        text = (bench.BENCH / folder / "README.md").read_text()
        for first, second in re.findall(pattern, text, re.MULTILINE):
            name, what = (second, f"`{first}`") if folder == "ic3syn" else (first, second)
            found.setdefault((folder, name), what)
    return found


def described_in(path: Path) -> str:
    return {"machines": "ic3syn", "stated": "held_out"}.get(path.parent.name, path.parent.name)


def rows(entries: list[dict], what: dict[tuple[str, str], str]) -> list[str]:
    lines = []
    for entry in entries:
        path = Path(entry["model"])
        for writer in ("formal", "agent"):
            names = [name for name, said in entry["properties"].items() if said == writer]
            if not names:
                continue
            by, seconds = "**formal** alone", entry.get("alone", entry["seconds"])
            if writer == "agent":
                seconds = entry["seconds"]
                by = f"[an agent](../{path.parent}/proofs/{path.stem})"
            elif path.parent.name == "stated":
                by = "**formal**, from a stated measure"
            shown = ", ".join(f"`{name.removeprefix(path.stem + '.')}`" for name in names)
            lines.append(f"| [`{path.stem}`](../{path}) | {what[described_in(path), path.stem]} | {shown} | {by} | {seconds} s |")
    return lines


def left(entries: list[dict]) -> list[str]:
    return [
        f"| [`{Path(entry['model']).stem}`](../{entry['model']}) | `{name.removeprefix(Path(entry['model']).stem + '.')}` | {said} |"
        for entry in entries
        for name, said in entry["properties"].items()
        if said in ("open", "refuted")
    ]


def counted(entries: list[dict], folders: tuple[str, ...]) -> tuple[int, int]:
    said = [
        said
        for entry in entries
        if str(Path(entry["model"]).parent) in folders
        for said in entry["properties"].values()
    ]
    return said.count("formal"), said.count("agent")


def on_site(text: str, entries: list[dict]) -> str:
    head, rest = text.split(OPENS, 1)
    _, tail = rest.split(CLOSES, 1)
    lines = []
    for title, folders, _ in GROUPS:
        alone, agent = counted(entries, folders)
        lines.append(
            f'          <tr role="row"><td role="cell">{title}</td>'
            f'<td role="cell" data-l="formal alone"><span>{alone}</span></td>'
            f'<td role="cell" data-l="An agent with formal"><span>{agent}</span></td></tr>\n'
        )
    return head + OPENS + "".join(lines) + "          " + CLOSES + tail


def page() -> str:
    entries = json.loads(RECORD.read_text())
    what = described()
    alone, agent = counted(entries, tuple(folder for _, folders, _ in GROUPS for folder in folders))
    parts = [HEAD.format(alone=alone, agent=agent, proved=alone + agent)]
    for title, folders, text in (*GROUPS, STATED):
        group = [entry for entry in entries if str(Path(entry["model"]).parent) in folders]
        parts.append(f"## {title}\n\n{text}\n\n| Model | What it is | Properties | Who wrote the proof | Check |\n"
                     "|---|---|---|---|---|\n" + "\n".join(rows(group, what)) + "\n")
    parts.append(TAIL + "\n".join(left(entries)) + "\n")
    return "\n".join(parts)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--only", nargs="+")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--page", action="store_true")
    arguments = parser.parse_args()
    if not arguments.page:
        record(arguments)
    PAGE.write_text(page())
    SITE.write_text(on_site(SITE.read_text(), json.loads(RECORD.read_text())))


if __name__ == "__main__":
    main()
