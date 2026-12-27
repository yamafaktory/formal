#!/usr/bin/env python3
"""Turn off one check at a time in a copy of formal, and require the named test to fail."""

import argparse
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent


def copy_the_tree(into):
    shutil.rmtree(into, ignore_errors=True)
    command = ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"]
    listed = subprocess.run(command, cwd=ROOT, check=True, capture_output=True, text=True)
    names = listed.stdout.split("\0")
    for name in filter(None, names):
        source = ROOT / name
        if source.is_file():
            target = into / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)


def cargo(guard, tree, env, *rest):
    command = ["cargo", "test", "--locked", *guard["target"].split(), *rest]
    return subprocess.run(command, cwd=tree / "rust", env=env, capture_output=True, text=True)


def outcome(guard, tree, env):
    """What the test of a guard says: "ok", "FAILED", or why it says nothing."""
    built = cargo(guard, tree, env, "--no-run")
    if built.returncode != 0:
        return f"the code does not compile:\n{built.stderr[-3000:]}"
    ran = cargo(guard, tree, env, "--", "--exact", guard["test"])
    if "Lean could not compile" in ran.stdout:
        return f"a module of formal does not compile:\n{ran.stdout[-3000:]}"
    if "running 1 test\n" not in ran.stdout:
        return f"no test `{guard['test']}` ran"
    return "ok" if ran.returncode == 0 else "FAILED"


def problem_with(guard, tree, env):
    file = tree / guard["file"]
    text = file.read_text()
    found = text.count(guard["old"])
    if found != 1:
        return f"its text occurs {found} times in {guard['file']}, not once"
    without = text.replace(guard["old"], guard["new"])
    file.write_text(without)
    try:
        said = outcome(guard, tree, env)
    finally:
        file.write_text(text)
        if file.suffix == ".lean":
            forget(file.name, without, env)
    if said == "ok":
        return f"`{guard['test']}` still passes without it"
    return None if said == "FAILED" else said


def forget(name, text, env):
    """Remove the folder where formal compiled this one edited module."""
    for built in pathlib.Path(env["LEAN_PROJECT_DIR"]).glob(f".formal_audit/*/{name}"):
        if built.read_text() == text:
            shutil.rmtree(built.parent)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", help="run the guards whose name holds this text")
    options = parser.parse_args()
    guards = tomllib.loads((ROOT / "tests/guards.toml").read_text())["guard"]
    chosen = [g for g in guards if options.only is None or options.only in g["name"]]
    if not chosen:
        sys.exit("check-guards: no guard to run")
    project = os.environ.get("LEAN_PROJECT_DIR", str(ROOT / "lean_project"))
    if not (pathlib.Path(project) / ".lake").is_dir():
        sys.exit("check-guards: it needs Lean and Mathlib, run `formal setup --mathlib` first")
    place = pathlib.Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "rust/target")) / "guards"
    tree = place / "tree"
    env = {**os.environ, "CARGO_TARGET_DIR": str(place / "target"), "LEAN_PROJECT_DIR": project}
    copy_the_tree(tree)
    before = {(g["target"], g["test"]): g for g in chosen}
    for guard in before.values():
        said = outcome(guard, tree, env)
        if said != "ok":
            sys.exit(f"check-guards: with every check on, `{guard['test']}` says {said}")
    print(f"the {len(before)} tests pass with every check on", flush=True)
    failed = 0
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
