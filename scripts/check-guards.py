#!/usr/bin/env python3
"""Turn off one check at a time in a copy of formal, and require the named test to fail."""

import argparse
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent


def copy_of_the_tree(into):
    names = subprocess.run(
        ["git", "ls-files", "-z"], cwd=ROOT, check=True, capture_output=True, text=True
    ).stdout.split("\0")
    for name in filter(None, names):
        source = ROOT / name
        if source.is_file():
            target = into / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, target)


def problem_with(guard, tree, env):
    file = tree / guard["file"]
    text = file.read_text()
    found = text.count(guard["old"])
    if found != 1:
        return f"its text occurs {found} times in {guard['file']}, not once"
    command = ["cargo", "test", "--locked", *guard["target"].split()]
    file.write_text(text.replace(guard["old"], guard["new"]))
    try:
        built = subprocess.run(
            [*command, "--no-run"], cwd=tree / "rust", env=env, capture_output=True, text=True
        )
        if built.returncode != 0:
            return f"the code does not compile without it:\n{built.stderr[-3000:]}"
        ran = subprocess.run(
            [*command, "--", "--exact", guard["test"]],
            cwd=tree / "rust",
            env=env,
            capture_output=True,
            text=True,
        )
    finally:
        file.write_text(text)
    verdict = re.search(rf"^test {re.escape(guard['test'])} \.\.\. (.*)$", ran.stdout, re.M)
    if verdict is None and "failures:" not in ran.stdout:
        return f"no test `{guard['test']}` ran"
    if ran.returncode == 0:
        return f"`{guard['test']}` still passes without it"
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", help="run the guards whose name holds this text")
    options = parser.parse_args()
    guards = tomllib.loads((ROOT / "tests/guards.toml").read_text())["guard"]
    chosen = [g for g in guards if options.only is None or options.only in g["name"]]
    if not chosen:
        sys.exit("check-guards: no guard to run")
    target = os.environ.get("CARGO_TARGET_DIR", str(ROOT / "rust/target"))
    project = os.environ.get("LEAN_PROJECT_DIR", str(ROOT / "lean_project"))
    failed = 0
    with tempfile.TemporaryDirectory(prefix="guards-", dir=ROOT.parent) as place:
        tree = pathlib.Path(place)
        copy_of_the_tree(tree)
        env = {
            **os.environ,
            "CARGO_TARGET_DIR": str(pathlib.Path(target) / "guards"),
            "LEAN_PROJECT_DIR": project,
        }
        for guard in chosen:
            problem = problem_with(guard, tree, env)
            failed += problem is not None
            print(f"{'✗' if problem else '✓'} {guard['name']}", flush=True)
            if problem:
                print(f"  {problem}", flush=True)
    print(f"{len(chosen) - failed} of {len(chosen)} guards have a test that fails without them")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
