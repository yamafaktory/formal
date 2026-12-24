# /// script
# requires-python = ">=3.12"
# ///
"""Compare formal on Lean with formal on slean: verdict, time and peak memory."""

import argparse
import difflib
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MACHINES = "tests/fixtures/machines"
CASES = {
    "cold": (0, ["lean", "{work}/Cold.lean"]),
    "mathlib": (0, ["sh", "-c", "cd {work}/project && lake env lean ../Mathlib.lean"]),
    "ring": (0, ["{formal}", "check", f"{MACHINES}/Ring.lean"]),
    "two_phase": (0, ["{formal}", "check", f"{MACHINES}/TwoPhaseCommitSafety.lean"]),
    "sharded": (0, ["{formal}", "check", f"{MACHINES}/ShardedKv.lean"]),
    "pystr": (1, ["{formal}", "check", "spec/Pystr.lean"]),
    "hash_table": (1, ["{formal}", "check", "bench/protocols/OpenAddressing.lean"]),
    "etcd_raft": (1, ["{formal}", "check", "bench/protocols/EtcdRaftFull.lean"]),
    "etcd_raft_kept": (
        0,
        ["sh", "-c", "cd bench/protocols && {formal} check EtcdRaftFull.lean"],
    ),
}
COLD = "theorem a (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩\n"
MATHLIB = """import Mathlib

theorem t (a b : ℝ) (h : a < b) : ∃ c, a < c ∧ c < b :=
  ⟨(a + b) / 2, by linarith, by linarith⟩
"""
PEAK = 'cat "/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)/memory.peak" > "$PEAK_FILE"'


def prepare(name, toolchain, args, work):
    project = work / "project"
    (project / "Verify").mkdir(parents=True)
    (project / ".lake" / "packages").mkdir(parents=True)
    (work / "Cold.lean").write_text(COLD)
    (work / "Mathlib.lean").write_text(MATHLIB)
    shutil.copytree(toolchain, work / "toolchain", symlinks=True)
    shutil.copy(args.lean / "bin" / "con-ron", work / "toolchain" / "bin")
    for file in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "Warmup.lean"):
        shutil.copy(args.project / file, project)
    command = ["bwrap", "--die-with-parent", "--new-session", "--unshare-all", "--clearenv"]
    command += ["--ro-bind", "/usr", "/usr", "--ro-bind", "/etc", "/etc"]
    for link in ("bin", "lib", "lib64"):
        command += ["--symlink", f"usr/{link}", f"/{link}"]
    command += ["--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp"]
    for path in (ROOT, args.formal):
        command += ["--ro-bind", path, path]
    packages = project / ".lake/packages"
    command += ["--bind", work, work, "--ro-bind", args.project / ".lake/packages", packages]
    if name == "slean":
        repl = packages / "REPL/.lake/build/bin/repl"
        command += ["--ro-bind", toolchain / "bin/lean", repl]
    environment = {
        "HOME": work,
        "ELAN_HOME": work / "toolchain",
        "PATH": f"{work}/toolchain/bin:/usr/bin",
        "SLEAN_CDN": "0",
        "FORMAL_SANDBOX": "off",
        "LEAN_PROJECT_DIR": project,
        "FORMAL_LANES": args.lanes,
    }
    for key, value in environment.items():
        command += ["--setenv", key, value]
    return [str(part) for part in [*command, "--chdir", ROOT]]


def run(case, sandbox, args, work):
    expected, command = CASES[case]
    command = [part.format(work=work, formal=args.formal) for part in command]
    cache = tempfile.mkdtemp(prefix="cache-", dir=work)
    script = '"$@"; code=$?; ' + PEAK + "; exit $code"
    scope = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={args.memory}"]
    scope += ["-p", "MemorySwapMax=0"]
    with tempfile.TemporaryDirectory() as outside:
        peak = Path(outside) / "peak"
        begin = time.monotonic()
        done = subprocess.run(
            [*scope, "bash", "-c", script, "run"]
            + [*sandbox, "--setenv", "PROOF_CACHE_DIR", cache, *command],
            env=dict(os.environ, PEAK_FILE=str(peak)),
            capture_output=True,
            text=True,
            check=False,
        )
        seconds = time.monotonic() - begin
        if done.returncode != expected or not peak.exists():
            sys.exit(f"{case} ended with {done.returncode}:\n{done.stdout}{done.stderr}")
        return seconds, int(peak.read_text()) / 2**30, done.stdout


def summary(case, found):
    seconds = [statistics.median(r[0] for r in found[name]) for name in ("lean", "slean")]
    memory = [statistics.median(r[1] for r in found[name]) for name in ("lean", "slean")]
    same = len({r[2] for runs in found.values() for r in runs}) == 1
    change = (seconds[1] / seconds[0] - 1) * 100
    row = (
        f"| `{case}` | {seconds[0]:.1f} s | {seconds[1]:.1f} s | {change:+.0f}% "
        f"| {memory[0]:.1f} GB | {memory[1]:.1f} GB | {'yes' if same else 'no'} |"
    )
    return row, same


def differences(case, found):
    outputs = [
        (f"{case} on {name}, run {n}", run[2])
        for name, runs in found.items()
        for n, run in enumerate(runs, 1)
    ]
    first, told = outputs[0]
    return "".join(
        "".join(
            difflib.unified_diff(told.splitlines(True), text.splitlines(True), first, name, n=0)
        )
        for name, text in outputs[1:]
    )


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True, help="the folder of Lean's toolchain")
    parser.add_argument("--slean", type=Path, required=True, help="the unpacked slean release")
    parser.add_argument("--project", type=Path, default=ROOT / "lean_project")
    parser.add_argument("--only", action="append", choices=CASES)
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--lanes", default="4")
    parser.add_argument("--memory", default="48G")
    args = parser.parse_args()
    for name in ("formal", "lean", "slean", "project"):
        setattr(args, name, getattr(args, name).resolve())
    return args


def main():
    args = arguments()
    every_same = True
    with tempfile.TemporaryDirectory(dir=Path.home() / ".cache") as folder:
        works = {name: Path(folder) / name for name in ("lean", "slean")}
        sandboxes = {n: prepare(n, getattr(args, n), args, work) for n, work in works.items()}
        for name, work in works.items():
            seconds, _, _ = run("ring", sandboxes[name], args, work)
            print(f"{name}: {seconds:.1f} s for the first check, which the table leaves out")
        print("\n| Case | Lean | slean | Change | Lean's memory | slean's memory | Same output |")
        print("|---|---|---|---|---|---|---|", flush=True)
        for case in args.only or CASES:
            found = {"lean": [], "slean": []}
            for _ in range(args.repeat):
                for name, runs in found.items():
                    runs.append(run(case, sandboxes[name], args, works[name]))
            row, same = summary(case, found)
            every_same &= same
            print(differences(case, found), end="", file=sys.stderr, flush=True)
            print(row, flush=True)
    sys.exit(not every_same)


if __name__ == "__main__":
    main()
