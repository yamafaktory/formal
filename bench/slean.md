# formal on slean

[slean](https://github.com/vjeux/slean) is a Lean toolchain written in Rust. Issues #231 and #294 ask whether
it makes **formal** faster. `slean.py` measures that. This page holds the result.

**slean gives the verdicts that Lean gives. It is clearly faster in five of nine cases, about equal in two, and slower on a
cold start and on one small theorem that imports Mathlib. A `formal check` on it needs 2.4 to 4.4 times the memory.** **formal** does not use it.

## Setup

- slean 1.25.0 for Lean 4.37.0, against Lean 4.37.0, with **formal** 3.35.0, on 2026-12-28.
- A laptop with an Intel Core i9-13900H and 62 GB of memory.
- Both run in the same bubblewrap sandbox, without network, with an empty cache and four lanes.
- Each case runs three times on each, in turn. The table gives the median time and the median of the peak memory. The hash table and
  etcd's Raft without its proof ran once on each.
- The peak is that of the whole control group, without swap. It leaves out mapped files that were already in the page cache. Mathlib's
  `.olean` files are one example.
- `SLEAN_CDN=0` turns off slean's prebuilt packs of Mathlib, as issue #231 asks. The Mathlib cases could be faster with them.

## Time and memory

| Case | Lean | slean | Change | Change with slean 1.23.0 | Change with slean 1.11.0 | Lean's memory | slean's memory |
|---|---|---|---|---|---|---|---|
| A cold start on one small theorem | 0.1 s | 0.1 s | +24% | +14% | +71% | 0.0 GB | 0.2 GB |
| One theorem that imports Mathlib | 1.8 s | 2.0 s | +14% | +59% | +81% | 0.4 GB | 1.4 GB |
| `Ring.lean` | 15.2 s | 8.9 s | −41% | −41% | +26% | 1.2 GB | 4.4 GB |
| `TwoPhaseCommitSafety.lean` | 36.8 s | 24.0 s | −35% | −35% | −14% | 1.4 GB | 5.5 GB |
| `ShardedKv.lean` | 14.2 s | 10.7 s | −25% | −24% | +2% | 1.1 GB | 4.8 GB |
| `spec/Pystr.lean` with its proofs | 26.3 s | 24.1 s | −8% | +6% | +31% | 4.1 GB | 10.9 GB |
| TLC's hash table, without its proofs, one run | 143.7 s | 138.5 s | −4% | −6% | +17% | 2.0 GB | 8.3 GB |
| etcd's Raft, without its proof, one run | 150.9 s | 117.2 s | −22% | −23% | +3% | 2.4 GB | 9.2 GB |
| etcd's Raft with its proof | 32.8 s | 15.2 s | −54% | −53% | −45% | 1.8 GB | 4.4 GB |

Each older version ran on the same laptop: slean 1.23.0 the day before with **formal** 3.35.0, and slean 1.11.0 with **formal** 3.19.5.

- **The first check of a machine costs more.** It takes 31 to 36 s on Lean and 26 to 31 s on slean for `Ring.lean`, because
  **formal** then compiles its own modules. The table leaves it out.
- **The import of Mathlib is the slow part.** A file with only `import Mathlib` takes 1.6 s and 0.3 GB on Lean, and 1.9 s and 1.1 GB
  on slean. That is `lean` itself, without `lake`, in the median of three runs. The very first import takes slean 4.8 s.
- **The memory adds up over processes.** Four imports of Mathlib at once peak at 1.4 GB on Lean and 4.3 GB on slean, and **formal**
  keeps several Lean processes open.
- A separate script measured the two imports above. `slean.py` does not hold these cases.
- We gave the numbers of slean 1.23.0 to the author of slean in
  [vjeux/slean#50](https://github.com/vjeux/slean/issues/50#issuecomment-8123472067).

What limits these numbers:

- **They vary.** With slean 1.11.0, two runs of etcd's Raft with its proof gave −37% and −45%.
- **Time limits hide speed.** Without a proof, **formal** searches for a fixed time on the hash table and on etcd's Raft. So these two
  cases do not show the raw speed.
- **Not measured apart:** a warm check, a native program, and the specs in `spec/` other than `Pystr`.

## Verdicts

Each property gets the same verdict on both, in each case of the table. The printed text is the same too. With slean 1.23.0, one line
differed on the hash table. It depends on a time limit, and with **formal** 3.19.5 two runs of Lean itself differed in it.

The `audit` suite, which holds the false theorems, passes on slean 1.25.0: 41 of 41. We did not run the other suites on this version. With
slean 1.11.0 they gave no verdict that accepts something false.

This does not show that slean's kernel is sound. con-ron from Lean's own toolchain still replays
each proof in the suite, because slean ships no con-ron.

## What it would take to use slean

Issue #231 wants slean to do the first check only. Lean would then do the second check, and con-ron the replay. This page did
not measure that split. In every run above, slean does both checks. The split needs:

- two toolchains in **formal**, and a cache that keeps their answers apart
- a `repl` of slean's own, because the one that Lean compiles does not run on it
- a rule that says when to use it, because a spec that imports Mathlib gains little

The machines in core Lean are the case for it. The memory is the case against it.

## Run it again

Unpack the slean release first. Its digest (SHA-256) is
`49ad3497ba6b418e8445f62007ce742a03cae617c264ed20f836bd6623b79bec`. The script needs Linux,
`systemd-run` and `bwrap`, and a project that `formal setup --mathlib` made.

```sh
uv run bench/slean.py --formal <binary> --slean <folder> \
  --lean ~/.elan/toolchains/leanprover--lean4---v4.37.0 --project <lean_project>
```

`--only ring` runs one case, and `--repeat 1` runs each once. When two runs print different text, the script shows the
difference and exits with 1.
