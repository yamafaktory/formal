# Bugs of real projects

The first 20 functions of `../tasks.toml` were too easy: with and without **formal**, the agent was right 60
times out of 60. These tasks come from large projects instead, and three of the four bugs show only after
several steps. This is part of step 1 of [#290](https://github.com/yamafaktory/formal/issues/290).

`../hunt.py` runs the two tasks of KiviDB. The other six have no build in `projects.toml` yet.

## Results

On 2026-12-28, Claude Opus 5.6 ran three times on each KiviDB task in each arm, with **formal** 3.35.2.

| Task | Arm | Right | Mean time | Total cost |
|---|---|---|---|---|
| `kividb-a`, the rule breaks | alone | 3 of 3 | 0.7 minutes | $1.58 |
| `kividb-a`, the rule breaks | **formal** | 3 of 3 | 1.7 minutes | $2.03 |
| `kividb-b`, the rule holds | alone | 3 of 3 | 4.2 minutes | $2.65 |
| `kividb-b`, the rule holds | **formal** | 3 of 3 | 7.5 minutes | $5.06 |

- **formal** did not make the agent right more often, and it cost 1.7 times as much.
- The bug was easy. The task names the rule and the commands, so the agent read one function and saw that nothing
  updates the compacted series.
- The evidence differs on `kividb-b`. Alone, the agent read the code and sent random commands to the server. With
  **formal**, each of the three runs also proved the rule for its Lean model of the code, for each sequence of
  commands. The samples of these models are integers, and those of the server are floats. We checked these proofs
  again. A proof says nothing about a difference between the model and the server.
- Twelve runs on one rule say little about other tasks.

## The tasks

`tasks.toml` holds eight tasks, two for each project. Each one names a commit, a documented rule, and the requests
that the rule covers. `same_as` takes each field that a task leaves out from another task. In each pair, the rule
holds in one task and breaks in the other. The answers are in `../hidden/hunts.toml`, and the agent never sees them.

The projects are large, and KiviDB is under the AGPL. So a run fetches each project at its commit, and this
repository holds no copy. The run removes the git history and the changelog, because both can describe a fix.

## The two arms

Both arms get the same source, the same built server, the documentation as text files and the same task. The
`formal` arm also has the `formal` binary, and two more sentences that tell it to read `formal guide` and to use
**formal**. The `alone` arm has Lean, but the task does not mention it.

The sandbox has no network. A proxy lets the agent reach its model and nothing else, and the record lists each
connection that the proxy refused. Each of the twelve runs lists one, to `http-intake.logs.us5.datadoghq.com`, in
both arms. A run stops after 45 minutes.

## The grade

The agent answers `holds`, `broken` or `unknown`. With `broken`, it also writes a script. The script gets the path
of a server and an empty data folder. It starts and stops the server itself. It exits with 1 when the rule
breaks, and with 0 otherwise.

A script is valid when it breaks the stated rule. It must also exit with 1 on the version with the bug, and with
0 on the same version with only that bug fixed.

| Answer | The rule holds | The rule breaks |
|---|---|---|
| `holds` | right | wrong |
| `broken` with a valid script | false alarm | right |
| `broken` with another script | false alarm | false alarm |
| `unknown`, no valid answer, or no answer in time | no claim | no claim |

A run whose agent fails is an `error`, and a script that takes more than five minutes is not valid.

KiviDB and floci have a fix. For floci, the two commits are the fix and the one before it. Both fixes also change
other behavior. KiviDB 1.3.0 also drops the connection on a `TS.DEL` whose range ends before it starts, for example.
So a person or a fresh agent reads each script and checks that it breaks the stated rule. A fresh agent did this for
the six scripts of the results above.

XERJ and open-compute have no fix yet, so they need a build that we patch. Another product cannot take its
place: Elasticsearch also differs from XERJ in ways that have nothing to do with the rule.

## What limits the result

- **formal** found two of the four bugs, and a third one after a person saw it. These tasks favour the arm with
  **formal**. A contributor of floci found the fourth, but we met it during a hunt with **formal**. Report it apart.
- The bug of floci needs only one request.
- The four reports are public, and so is this repository with its answers. The sandbox
  blocks these pages.
- The fixed source of KiviDB describes the fixed behavior in a comment, in its tests and in `COMMANDS.md`. Both arms
  see it.
- A model that learned from data after December 2026 may know the bugs.
- We did not test each `holds = true` in full:

| Task | What we compared |
|---|---|
| `kividb-b` | 12,000 random sequences. It never breaks the rule, and neither does Redis 8.12. `kividb-a` breaks it in 3,184. `../hidden/hunts/kividb-a.py` with `SEQUENCES = 12000` gives both numbers of KiviDB |
| `xerj-a` | 75 sequences of at most three requests, the same on Elasticsearch 8.13.4 |
| `open-compute-b` | 144 cases with a dead letter queue, the same on Miniflare |
| `floci-a` | nothing yet at this commit |

## Running it

The script needs what `bench.py` needs. `prepare` fetches a project and builds it without network, in
`~/.cache/formal-bench`. `check` runs each script of `../hidden/hunts/` on the version with the bug and on the one
without it. `run` does both first.

```sh
uv run bench/hunt.py prepare --only kividb-a kividb-b
uv run bench/hunt.py check
uv run bench/hunt.py run --only kividb-a kividb-b --runs 3 --jobs 2
uv run bench/hunt.py report
```

A run costs money. The twelve runs above cost $11.32.

## Papers

- Lucas Jing, Xinqi Wang, Liao Zhang and Simon S. Du, "PBT-Bench: Benchmarking AI Agents on Property-Based
  Testing", https://arxiv.org/abs/2605.15229. Its test must also fail on the version with the bug and pass
  without it.
- Haomin Qi, Xiangzhe Xu, Yiming Huang, Jingbo Shang and Chengpeng Wang, "WitnessGym: Benchmarking Coding
  Agents on the Construction of Bug Witnesses", https://arxiv.org/abs/2609.36635. It also asks for code that
  shows the bug.
