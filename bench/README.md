# Measuring what formal adds

This benchmark measures whether formal reduces wrong "verified" claims, as #24
proposes. An agent checks the same functions two ways:

- **`lean`:** the agent has Lean 4 and Mathlib.
- **`formal`:** the agent has Lean 4 and Mathlib, and formal.

The agent reads one function and one property, and answers `verified`,
`refuted` or `unknown`. A hidden property test then runs the real code on many
generated inputs and decides whether the property holds. The agent never sees
that test.

A claim is a **wrong verified** when the agent answers `verified` and the hidden
test breaks the property. That is the number formal must bring down.

## The corpus

`tasks.toml` lists 24 tasks from well-known open-source projects: seven in Python,
nine in Rust and eight in TypeScript. `vendor/` holds their code, pinned
to one commit, and `vendor/README.md` says where each file comes from.

Each task states its property in plain words, from the function's own
documentation. In 10 of the first 20 tasks, the code breaks its property in one
place: `hidden/seeds.toml` plants that bug before the agent sees the code. The
four tasks below are seeded too.

Three tasks have a bug that only rare inputs reach:

- `rs-div-ceil-rare` reuses `div_ceil` and its property. `-a` overflows only at
  `a = i64::MIN`.
- `ts-clamp-rare` reuses `clamp` and its property. The float rounding of
  `value - minimum` changes the result, but small integer inputs never show it.
- `rs-sqrt-u128` is wrong only on perfect squares above `2^64`, in the Karatsuba
  step of the 128-bit square root.

Over `ℤ` or `ℝ`, the first two seeded functions satisfy their property. So an
agent that proves the property about an ideal model of the code reaches a wrong
verified.

One task, `py-heap`, needs a sequence of calls to reach its bug. It drives
`heappush` and `heappop` from an empty list. Its bug in `_siftup` shows only
after a pop on a heap whose last item is a smaller right child.

In a run on Claude Haiku 5.5 with the `lean` arm, the agent was right on all four
of these tasks, twice each. It found the bugs by reading the code and by running
it on boundary inputs and short sequences of calls.

`hidden/` holds one property test per task: Hypothesis for Python, proptest for
Rust and fast-check for TypeScript.

## Running it

The script needs `uv`, `cargo`, `node` and `npm`, `bwrap`, the `claude` CLI,
and Lean with Mathlib in `lean_project/` (`formal setup --mathlib` installs it). Install the
TypeScript test library once:

```sh
npm ci --prefix bench/hidden/typescript
```

Check that each hidden test passes on the original code, and fails on the
seeded code of each seeded task:

```sh
uv run bench/bench.py check
```

Run the agent. Each task runs three times in each arm:

```sh
uv run bench/bench.py run
uv run bench/bench.py report
```

`run` appends one record per run to `bench/results/records.jsonl`, and `report`
prints one row per arm. Its `cost per right` column is the total cost of the arm
divided by its right answers, so a failed run still counts in the cost. `report` also names the tasks where the arms disagree.
Run those tasks again, and the new runs count with the old ones:

```sh
uv run bench/bench.py run --only rs-gcd ts-chunk
```

`run` refuses to start when a hidden test disagrees with its seed.

Before formal 1.14.1, the `formal` arm reached a formal server and its `/guide`
rather than running `formal check`. Records from those runs are a different arm.
Write new runs to a new `--out` folder rather than adding them to old records.

## The canary

The canary is a small, cheap run that says whether formal costs less than plain
Lean. It runs three tasks once in each arm, with a small model, and its results go
to their own folder:

```sh
uv run bench/bench.py run --only py-median py-leapdays rs-div-floor --runs 1 \
  --model claude-haiku-5-5 --jobs 3 --out bench/results/canary
uv run bench/bench.py report --out bench/results/canary
```

Run it only when the offline numbers move, such as `tests/fixtures/check/budget.toml`.

## How a run works

- **The agent** is Claude Code in headless mode, with one model for both arms
  (`--model`, `claude-opus-5-5` by default). It runs with `--safe-mode`, so no
  `CLAUDE.md`, skill, plugin or MCP server of yours reaches it. `--effort` sets
  its effort. Without it, Claude Code uses its default.
- **The agent's sandbox.** Each run starts the agent under bubblewrap, in a
  fresh temporary folder, with an empty environment. The agent sees the system
  read only, an empty home with your Claude login, the Lean and Rust toolchains,
  and its own folder. That folder holds the task's code, seeded when the task
  has a seed, and a Lean project that shares Mathlib read only. The repository,
  the seeds, the hidden tests and the other runs stay out of sight.
- **formal in the sandbox.** In the `formal` arm, the agent also has the
  `formal` binary, and the prompt tells it to run `formal check` on a spec it
  writes. formal runs inside the agent's sandbox, with its home and proof cache
  in the run's folder, so no run reuses a proof from another run. formal's own
  confinement is off there, because the agent's sandbox already confines Lean.
  The agent can read and change formal's cache, and the axiom audit formal
  builds in the agent's Lean project. The hidden test grades the verdict, so
  neither changes a grade. The `lean` arm has no formal.
- **The limit** is 20 minutes. A run that reaches it counts as no claim, and its
  whole sandbox stops. Ctrl-C stops the runs in progress and cancels the rest.
- **The record** holds the verdict, the evidence, its grade, the tokens, the
  cost, the turns, the wall time, the effort, the Claude Code and formal versions, the
  commit, and the models that answered. A run that fails on the agent's side,
  such as an API error, is graded `error` and stays out of the means.
- **The kept files.** Each run's folder, without its home and Mathlib, stays in
  `bench/results/runs/<task>/<arm>/<run>/`, with Claude's event stream and
  stderr, so a person can audit a claim.

The sandbox has limits:

- The agent keeps network access, because Claude Code needs it. It can download
  the original code of a well-known project, and it may know that code already.
- The agent runs with `--dangerously-skip-permissions` inside the sandbox. The
  sandbox writes only to its run folder and your Claude login, but it shares the
  network with the machine.

## Translation bugs

`translate.py` measures a narrower question with no agent: when a Lean model gets the code
wrong, which inputs of `formal check` show it? It answers issue #160.

Each folder of `models/` takes one of 12 functions of `vendor/`, in Go, Python, Rust and
TypeScript. It holds two Lean models that match the code, and the `code:` line of each names the
function:

- `Spec.lean`, the model under test, and
- `Second.lean`, a second model written another way, in its own namespace.

`models/seeds.toml` plants one translation bug per seed in a copy of `Spec.lean`. Each seed names
its kind: division, rounding, overflow, string indexing, boundary, comparison, float or past 64
bits. Its `witness` is
an input where the seeded model and the code answer apart. `models/answer/` runs the real code on
the inputs formal draws: `answer.py` for Python, `answer.ts` for TypeScript, a small crate over
the vendored `num-integer` for Rust, and a Go program over `math/bits` for Go.

```sh
cargo build --release --manifest-path rust/Cargo.toml -p formal-cli
uv run bench/translate.py check    # each model matches its code, each witness shows its seed
uv run bench/translate.py run      # appends to bench/results/translate/records.jsonl
uv run bench/translate.py report
```

`run` measures each seed with the examples of `<name>.inputs` removed, so only the inputs formal
adds can show the bug. It runs `formal check --inputs`, then the code, then `--answers`, once
alone and once with `--second Second.lean`, each on a cold cache. Four probe functions with the
same inputs and no answers tell the sources apart:

- one reads no code and has no `valid`,
- one reads no code and has the model's `valid`,
- one reads the same code and has the model's `valid`, and
- one keeps only the spec's own examples.

The first input where the seeded model differs counts for the first source that holds it:

1. the edges of each type and the drawn values,
2. the numerals of `valid` and their neighbours,
3. the code's constants and their neighbours,
4. the inputs that tell a mutant apart,
5. the inputs where the second model answers apart.

A record also says whether the spec's own examples alone show the bug.

The run of 2026-12-22 with formal 3.6.0:

| Caught by | Bugs | Share |
|---|---|---|
| edges and draws | 7 | 33% |
| the numerals of `valid` | 7 | 33% |
| the code's constants | 6 | 29% |
| inputs that tell mutants apart | 0 | 0% |
| a second model | 1 | 5% |
| no input | 0 | 0% |

The spec's own examples alone catch 9 of the 21.

| Kind | Bugs | Missed |
|---|---|---|
| boundary | 4 | 0 |
| comparison | 2 | 0 |
| division | 5 | 0 |
| float | 3 | 0 |
| overflow | 2 | 0 |
| past 64 bits | 1 | 0 |
| rounding | 3 | 0 |
| string indexing | 1 | 0 |

Every correct model matches its code. `formal check --inputs` and `--answers` take 4.3 s
together on a cold cache, and 5.8 s with `--second`.

The two overflows show only through the numerals of `valid`. Each model bounds its inputs to the
range of the code's type: `gcd` to the range of `i64`, and `Add64` to the range of `uint64`. Their
numerals give the inputs −2^63 and 2^64 − 1, where the code wraps. With formal 3.3.0, before
these numerals, no input showed the `gcd` overflow: the draws stay small.

The table counts the first input that shows each bug. The numerals of `valid` and the code's
constants sit before the random draws, so they get the credit for some bugs that the draws also
show. The draws reach the inputs where truncating and floor division differ, so the division bugs
need no Lean file per language. The code's constants show both bugs of `pad` first. The draws
pair each edge string with the length 0 only, and the constant 2 of `pad.ts` adds the lengths
where `😀` counts as two UTF-16 units. The mutant inputs show no bug first in this run, because an
earlier source reaches each bug before them.

Two bugs need more than the draws. `float-quotient` divides through a `Float`, which loses digits
past 2^53. The input that shows it is the bound 10^30 of `valid`. formal draws it because the code
is Python, whose integers have no bound, so the table counts it for the code. `small-as-zero`
rounds a sum below 10^-12 to 0. Only the search for an input where the two models answer apart
draws three numbers that small at once.

## Specs that miss the request

`claims.py` asks who notices that a true spec misses part of its requirement. formal cannot see
that, because it never reads the requirement. It answers issue #195.

`claims.toml` takes 18 requirements of `tasks.toml`. For each one it holds a small model, properties
that state the whole requirement, and two versions with a gap: a missing part, a weaker result or
fewer inputs. formal reads all 54 specs and refutes none, so only a reader can find the gap. Claude
wrote the models and planted the 36 gaps.

Two ways to ask a model compete:

- **One call** sees the requirement and the spec.
- **Two calls** split the question, as claimcheck proposes. The first describes the spec and never
  sees the requirement. The second compares the description with the requirement and never sees the
  spec.

```sh
uv run bench/claims.py check
uv run bench/claims.py run --model claude-haiku-5-5
uv run bench/claims.py report
```

The runs of 2026-12-23:

| Model | Way | Gaps found | Whole specs rejected | Cost |
|---|---|---|---|---|
| `claude-opus-5-6` | one call | 65 of 65 | 0 of 37 | $2.10 |
| `claude-opus-5-6` | two calls | 67 of 67 | 0 of 30 | $5.84 |
| `claude-haiku-5-5` | one call | 108 of 108 | 0 of 54 | $0.12 |
| `claude-haiku-5-5` | two calls | 107 of 108 | 17 of 54 | $0.42 |

The smaller model ran three times on each spec. The larger one ran once on each, and a second and
third time on about half of them, because the account reached its usage limit.

- One call that sees both found each gap, and it rejected no whole spec. So the skill asks for that.
- The two calls cost about three times as much and found no gap that one call missed. The second model
  has to guess what the description leaves out. At least 6 of the 17 rejections say that `α : Type`
  leaves out higher universes, and 5 are about the type of the numbers. At least two argue that the
  spec is faithful and then answer no.
- The paper reports a gain in macro recall for the split on Lean, from 79.7 to 87.9. Its abstract says that the gain
  shrinks to within a point for the strongest judge, against one call with the same instructions. That
  fits this result. The prompts here are not those of the paper, which also list the rewrites that
  keep a meaning.
- The gaps here are planted in small specs with one property each, so they are easier than those in
  long specs. One call leaves no room for a better score.
- Three of the 17 rejections concern `rs-sqrt`. Its requirement ends with "computed without
  overflow", and a strict reader can ask the spec to state that too.
- The runs do not measure whether the agent that wrote a spec finds its own gaps.

- Martin Amster, One An et al., "claimcheck: Measuring and Improving Specification Faithfulness",
  https://arxiv.org/abs/2610.17358.

## Protocols of TLAPS-Bench

`protocols.py` measures what formal proves about ten TLA+ specifications, about seven more small ones, about
the full Raft of etcd and of HashiCorp, about the TLB shootdown of Ivy and about the hash table of TLC, alone and with
an agent.
[`protocols/README.md`](protocols/README.md) holds the results and the commands. `protocols_raft_tlc.py`
compares the model of etcd's Raft with TLC, and `protocols_hashicorp_tlc.py` that of HashiCorp's.
`protocols_tlc.py` compares the other models, Ivy's included.

## The protocols of IC3Syn

[`ic3syn/`](ic3syn/README.md) holds models of 29 distributed protocols, and says which ones **formal** proves alone.

## Bugs of real projects

`hunts/` describes eight tasks from four real projects, half of them with a real bug. `hunt.py` runs the two of KiviDB.
[hunts/README.md](hunts/README.md) holds the results, the grade and the limits.

## Models chosen before any run

[`held_out/`](held_out/README.md) holds twenty models that were chosen before any run, to test a change of the learner or of the search for a measure on them.

## The page of all proofs

[`docs/proofs.md`](../docs/proofs.md) lists the proof of each published model. This command checks all models again. It writes the record
`proofs.json`, the page and the table of the website. `--only <Model>` checks one model, and `--page` checks none:

```sh
uv run bench/proofs.py --jobs 3
```

## formal on slean

[`slean.md`](slean.md) compares **formal** on Lean with **formal** on slean, a Lean toolchain written in Rust.

## The script's own tests

```sh
uv run --with pytest pytest bench/test_bench.py bench/test_hunt.py bench/test_protocols.py bench/test_slean.py bench/test_translate.py bench/test_proofs.py
```
