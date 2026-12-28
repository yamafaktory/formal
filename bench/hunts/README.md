# Bugs of real projects

The first 20 functions of `../tasks.toml` were too easy: with and without **formal**, the agent was right 60
times out of 60. These tasks come from large projects instead, and three of the four bugs show only after
several steps. This is part of step 1 of [#290](https://github.com/yamafaktory/formal/issues/290).

**No agent ran on these tasks yet, and no script runs them.** This folder holds the tasks and the method.

## The tasks

`tasks.toml` holds eight tasks, two for each project. Each one names a commit, a documented rule, and the
requests that the rule covers. `same_as` takes each field that a task leaves out from another task. In each pair,
the rule holds in one task and breaks in the other. The answers are in `../hidden/hunts.toml`, and the agent never sees them.

The projects are large, and KiviDB is under the AGPL. So a run fetches each project at its commit, and this
repository holds no copy. The run removes the git history and the changelog, because both can describe a fix.

## The two arms

Both arms get the same source, the same built server and the same text. One arm also has **formal**.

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
| `unknown` | no claim | no claim |

KiviDB and floci have a fix. For floci, the two commits are the fix and the one before it. That fix also changes
other behavior, so a person reads each script and checks that it breaks the stated rule.

XERJ and open-compute have no fix yet, so they need a build that we patch. Another product cannot take its
place: Elasticsearch also differs from XERJ in ways that have nothing to do with the rule.

## What limits the result

- **formal** found two of the four bugs, and a third one after a person saw it. These tasks favour the arm with
  **formal**. A contributor of floci found the fourth, but we met it during a hunt with **formal**. Report it apart.
- The bug of floci needs only one request.
- The four reports are public, and so is this repository with its answers. The agent needs the network for its
  model. So the run must block these pages, or its log must show that the agent did not read them.
- The fixed source of KiviDB names the bug in a comment and in its tests. Both arms see it.
- A model that learned from data after December 2026 may know the bugs.
- We did not test each `holds = true` in full:

| Task | What we compared |
|---|---|
| `kividb-b` | nothing yet. Its pull request reports 12,000 random sequences without a difference from Redis 8.12.2 |
| `xerj-a` | 75 sequences of at most three requests, the same on Elasticsearch 8.13.4 |
| `open-compute-b` | 144 cases with a dead letter queue, the same on Miniflare |
| `floci-a` | nothing yet at this commit |

## Papers

- Lucas Jing, Xinqi Wang, Liao Zhang and Simon S. Du, "PBT-Bench: Benchmarking AI Agents on Property-Based
  Testing", https://arxiv.org/abs/2605.15229. Its test must also fail on the version with the bug and pass
  without it.
- Haomin Qi, Xiangzhe Xu, Yiming Huang, Jingbo Shang and Chengpeng Wang, "WitnessGym: Benchmarking Coding
  Agents on the Construction of Bug Witnesses", https://arxiv.org/abs/2609.36635. It also asks for code that
  shows the bug.
