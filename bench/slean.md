# formal on slean

[slean](https://github.com/vjeux/slean) is a Lean toolchain written in Rust. Issue #231 asks whether
it makes **formal** faster. `slean.py` measures that, and this page holds the result.

**slean gives the verdicts that Lean gives. It is slower in five of nine cases, about equal in two and faster in two, and it
needs many times the memory.** It is clearly faster on the kept proof of etcd's Raft and on two liveness machines. **formal**
does not use it.

## Setup

- slean 1.11.0 for Lean 4.37.0, against Lean 4.37.0, with **formal** 3.19.5.
- A laptop with an Intel Core i9-13900H and 62 GB of memory.
- Both run in the same bubblewrap sandbox, without network, with an empty cache and four lanes.
- Each case runs three times on each, in turn. The table gives the median time and the median of the peak memory.
- The peak is that of the whole control group, without swap. On `Ring.lean` it is the memory of the processes themselves, not of
  files that Linux keeps.
- `SLEAN_CDN=0` turns off slean's prebuilt packs of Mathlib, as issue #231 asks. The Mathlib case could be faster with them.

## Time and memory

| Case | Lean | slean | Change | Lean's memory | slean's memory |
|---|---|---|---|---|---|
| A cold start on one small theorem | 0.1 s | 0.2 s | +71% | 0.0 GB | 0.4 GB |
| One theorem that imports Mathlib | 1.8 s | 3.2 s | +81% | 0.4 GB | 2.2 GB |
| `Ring.lean` | 13.5 s | 17.0 s | +26% | 1.5 GB | 12.8 GB |
| `TwoPhaseCommitSafety.lean` | 38.8 s | 33.4 s | −14% | 1.3 GB | 9.4 GB |
| `ShardedKv.lean` | 15.4 s | 15.8 s | +2% | 1.1 GB | 9.1 GB |
| `spec/Pystr.lean` with its proofs | 25.0 s | 32.8 s | +31% | 4.2 GB | 15.6 GB |
| TLC's hash table, without its proofs | 124.4 s | 145.9 s | +17% | 2.3 GB | 39.7 GB |
| etcd's Raft, without its proof | 142.3 s | 146.9 s | +3% | 2.7 GB | 17.4 GB |
| etcd's Raft with its proof | 31.4 s | 17.4 s | −45% | 1.8 GB | 6.9 GB |

- **The first check of a machine costs more.** It takes 25.5 s on Lean and 32.2 s on slean for `Ring.lean`, because
  **formal** then compiles its own modules. The table leaves it out.
- **With one lane**, the hash table takes 167.0 s on Lean and 186.9 s on slean, in one run each. The peak of slean stays at 39.9 GB.
- **With 16 GB of memory and no swap**, slean cannot check the hash table. The kernel killed it after 34 s for lack of memory. Lean
  finished the same case in 134 s, with a peak of 2.1 GB.
- **The 54 machines** in `tests/fixtures/machines/` took 610 s on Lean and 664 s on slean. That is one run each, with **formal**
  3.19.2, and both ran side by side, so they shared the processor. slean was faster on 8 of them. `FairGrid` took 17.2 s instead of
  26.1 s, and `FairWide` 31.8 s instead of 46.0 s.

What limits these numbers:

- **They vary.** An earlier run of etcd's Raft with its proof gave −37%, not −45%. The hash table gave +17% and then +12%.
- **Time limits hide speed.** Without a proof, **formal** searches for a fixed time on the hash table and on etcd's Raft. So these two
  cases do not show the raw speed.
- **Not measured apart:** a warm check, a native program, and the specs in `spec/` other than `Pystr`.

## Verdicts

Every property gets the same verdict on both, in each case of the table and on the 54 machines. The printed text is the same
too, except on the hash table. One line there depends on a time limit, and two runs of Lean itself differ in it.

The Lean suites on slean, with the code of **formal** 3.19.5:

| Suite | Passed |
|---|---|
| `audit`, the false theorems | 35 of 35 |
| `warm` | 5 of 5 |
| `lean` | 95 of 95 |
| `guide_lemmas` | 2 of 2 |
| `spec` | 6 of 6 |
| `spec_sessions` | 52 of 53 |
| `budget` | 34 of 35 |

- The failure in `spec_sessions` accepts nothing false. The test holds a property whose search kills Lean, and expects
  **formal** to report that. slean finishes the search, so there is nothing to report.
- The failure in `budget` comes from the sandbox around the run. **formal** cannot start its own sandbox inside it, and prints a
  warning that the test does not expect. Without that warning, all recorded outputs match. Lean fails the same test there. We ran only that test on Lean.
- `run_code` fails there on Lean too, so it says nothing about slean. `confinement` tests the sandbox of **formal**, and we did not run it.

These suites do not show that slean's kernel is sound. con-ron from Lean's own toolchain still replays
each proof in them, because slean ships no con-ron.

## What it would take to use slean

Issue #231 wants slean to do the first check only. Lean would then do the second check, and con-ron the replay. This page did
not measure that split. In every run above, slean does both checks. The split needs:

- two toolchains in **formal**, and a cache that keeps their answers apart
- a `repl` of slean's own, because the one that Lean compiles does not run on it
- a rule that says when to use it, because most checks get slower

The kept proof of etcd's Raft and the two liveness machines are the case for it. We did not measure why they are faster. A large
proof alone does not decide it, because `Pystr` with its proofs is slower.

## Run it again

Unpack the slean release first. Its digest (SHA-256) is
`ab67050e2e50644c1552d9884d29e9c2f18ffe05e162341413549ae94c0a507c`. The script needs Linux,
`systemd-run` and `bwrap`, and a project that `formal setup --mathlib` made.

```sh
uv run bench/slean.py --formal <binary> --slean <folder> \
  --lean ~/.elan/toolchains/leanprover--lean4---v4.37.0 --project <lean_project>
```

`--only ring` runs one case, and `--repeat 1` runs each once. When two runs print different text, the script shows the
difference and exits with 1.
