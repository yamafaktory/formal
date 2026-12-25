# Specifications of TLAPS-Bench

[TLAPS-Bench](https://github.com/specular-org/TLAPS-Bench) collects TLA+ specifications of protocols
and systems, with the theorems they must satisfy. This folder holds Lean models of ten smaller ones and
of four larger ones: [etcd's full Raft](#the-full-raft-of-etcd), [HashiCorp's](#hashicorps-raft),
[Ivy's TLB shootdown](#ivys-tlb-shootdown) and [the hash table of TLC](#the-hash-table-of-tlc). It also holds what **formal** proves about each one, alone and with
an agent. [Seven more small ones](#seven-more-small-ones) come after them.

## Results of the ten

| Specification | What it is | Alone | Time | With an agent | Agent time | Cost |
|---|---|---|---|---|---|---|
| TwoThreadMutex | liveness of a lock | 1 of 1 | 6 s | not needed | |  |
| ReadersWriters | readers and writers | 2 of 2 | 3 s | not needed | |  |
| SimpleAllocator | resource allocator | 1 of 1 | 2 s | not needed | |  |
| Ewd840 | termination detection on a ring | 1 of 1 | 14 s | not needed | |  |
| CigaretteSmokers | cigarette smokers | 2 of 2 | 8 s | not needed | |  |
| LamportMutex | Lamport's distributed lock | 0 of 2 | 413 s | 2 of 2 | 410 s | $0.62 |
| TwoPhase | two-phase commit | 1 of 1 | 18 s | not needed | |  |
| GermanData | cache coherence | 1 of 5 | 223 s | 5 of 5 | 337 s | $0.38 |
| Bosco | Byzantine consensus in one step | 0 of 3 | 70 s | 3 of 3 | 158 s | $0.29 |
| Sailfish | Byzantine consensus on a graph of blocks | 0 of 3 | 58 s | 3 of 3 | 297 s | $0.90 |
| TwoPhaseRefines | two-phase commit refines transaction commit | 1 of 1 | 27 s | not needed | |  |
| Ewd840Refines | the ring refines termination detection | 1 of 1 | 54 s | not needed | |  |
| GermanRefines | the cache with data refines the one without | 0 of 1 | 149 s | 1 of 1 | 442 s | $0.21 |
| **All** | | **11 of 24** | | **24 of 24** | 27 min 24 s | $2.41 |

- **Alone** is one `formal check` with an empty cache, on an Intel i9-13900H laptop with **formal** 3.25.0 and
  Lean 4.37.0. Two checks ran at the same time. The time of `LamportMutex` is from 3.25.1, and that check ran alone.
- **With an agent** is one run of Claude Code with `claude-opus-5-6`, for each specification that
  **formal** left open. The agent got the model and **formal**, and had 40 minutes. It never got the TLA+
  files or the proofs that exist for some of them.
- The cost is what Claude Code reports. The runs used a subscription.
- `proofs/` holds the agents' proofs. Lean checks them without any agent:
  `uv run bench/protocols.py kept`.
- The proofs hold for any number of nodes. `CigaretteSmokers` takes any number of ingredients, and
  `TwoThreadMutex` has two threads, as in the original.

## What the results do not say

- These are ten of the smaller specifications, with at most about 210 lines of model each. The
  benchmark also holds much larger ones. The sections below cover three of them. InVeil reports all 92 tasks of the benchmark that hold, so
  this table does not compare the two tools.
- Claude wrote the Lean models from the TLA+ text, and Claude also ran as the agent. The comparison with
  TLC below is what holds the models to the originals, and it covers small instances only.
- Each agent ran once. Another run can take longer or fail.
- The agent kept its network access, because Claude Code needs it. None of its commands used the
  network. The protocols are well known, so the model may know proofs of them.
- **formal** changed during the trial. Before version 3.13.0 it left `TwoThreadMutex` open, because the
  property needs four fair actions. That gap led to a change that proves it.
- Most type invariants of the originals are not in the table, because Lean's types state what they say.
  Two rows hold a part of one: `dealer_offers` of `CigaretteSmokers`, which **formal** proves alone,
  and `edges_descend` of `Sailfish`. Without these two, **formal** alone proves 10 of 22.
- The two properties of `ReadersWriters` are the two parts of one theorem, `Safety`.
- The last three rows are refinements that `TwoPhase`, `EWD840` and `GermanData` ask for. Each one is
  an invariant that names `step`, on the model of the row with the same protocol. They cover which steps
  the simpler machine allows. The simpler machine of `EWD840` also promises to detect termination in
  the end, and the model leaves that out. The liveness property of `EWD840` is not in the model either.
- An agent also proved `TwoPhaseRefines`, `Ewd840`, `CigaretteSmokers` and `Ewd840Refines`, in 64 to
  196 s and for $0.13 to $0.37 each. Versions 3.15.0 and 3.15.1 then proved them alone. We changed
  the learner after we saw which facts it missed on these models, so these four results say less
  about models it has not met.
- `SimpleAllocator` also has four theorems about liveness, on `ClientsWillReturn`, `ClientsWillObtain`
  and `InfOftenSatisfied`. `ReadersWriters` defines a `Liveness` property without a theorem. Neither
  model holds them.
- `Lemma3_0` and `Lemma3_1` of Bosco say the same thing, so the model states them once.

## Why formal alone left 13 properties open

For each one, the agent proved a stronger invariant that the property does not state.

- In `LamportMutex`, `Bosco` and `Sailfish` the invariant talks about the order of messages, about the
  size of a set of nodes, or about paths in a graph. The clauses of the learner cannot say that.
- In `GermanData` the agent's invariant has 15 parts.
- `GermanRefines` needs the invariants of its protocol, so it stays open for the same reason.

These need richer clauses, or an agent.

## Seven more small ones

These follow seven small state machines that the ten leave out. The main safety property of each one has a proof. **formal** 3.25.0
finds five of the seven alone, and an agent wrote the two others. The rows of `Ticket` and `TicketNested` come from 3.26.0. The time is one `formal check` with an empty cache, on the same laptop. It counts
no proof of an agent.

| Specification | What it is | Alone | Time | With an agent | What stays open |
|---|---|---|---|---|---|
| Peterson | Peterson's lock for two processes | 3 of 3 | 28 s | not needed | |
| SimpleMutex | the first half of that lock, without the turn | 2 of 3 | 5 s | | `preserved`: a step keeps the invariant from any state, not only from a reached one |
| Ticket | a lock that hands out tickets | 2 of 2 | 33 s | not needed | |
| TicketNested | the same, with work inside the critical section | 2 of 2 | 71 s | not needed | |
| AlternatingBit | the alternating bit protocol | 0 of 2 | 52 s | 1 of 2, [the proof](proofs/AlternatingBit/values_from_sender.always.lean) | each value arrives |
| BlockingQueue | a bounded queue between producers and consumers | 1 of 1 | 23 s | not needed | |
| AtomicBakery | Lamport's bakery with atomic reads | 0 of 1 | 195 s | 1 of 1, [the proof](proofs/AtomicBakery/mutual_exclusion.always.lean) | |
| **All** | | **10 of 14** | | **12 of 14** | |

- **formal** changed on four of these models. Version 3.19.6 proved 2 of the 14, both in `SimpleMutex`. `Peterson` led to the proof from
  a list of all states in 3.20.0, and `Ticket` to the comparisons of two numbers in 3.21.0. `TicketNested` and `BlockingQueue` led to
  the changes in 3.25.0. The liveness of `Ticket` and `TicketNested` led to the search for a measure in 3.26.0. So these rows say less about models that **formal** has not met.
- The two agent proofs come from Claude, in the session that also changed **formal**. So they have no time and no cost here.
- `AtomicBakery` needs 18 facts, and the longest ones join six conditions. `AlternatingBit` needs facts about the order of the messages.
  The learner reaches neither.
- The 14 properties stand for 12 theorems. `Peterson` splits its liveness theorem in two. **formal** adds a property to `SimpleMutex`,
  that its invariant holds in each reached state. Counted by theorem, **formal** proves 8 of 12 alone, and 3.19.6 proved 1.
- `Ticket`, `TicketNested`, `BlockingQueue` and `AtomicBakery` hold for any number of threads. `SimpleMutex` and `Peterson` have two
  processes, as in the originals.
- In `Peterson`, `second_enters` waits on the state of the first process. The original writes `pc[0]` in `Wait(i)`, so its second
  liveness goal says that too.
- `AtomicBakery` starts `unread`, `max` and `nxt` at fixed values, where the original allows any. Each process writes them before it
  reads them.
- `BlockingQueue` covers the first of its five theorems. The other four are about two refinements of it.
- `AtomicBakery` covers one of the two versions of that file.

## The same states as TLC

TLC counts the states that it reaches at each depth. `protocols_tlc.py` counts them for the Lean
model on the same small instance, and compares the two lists. They agree on all of these:

| Specification | Instance | States |
|---|---|---|
| TwoThreadMutex | 2 threads | 8 |
| ReadersWriters | 3 actors | 21,527 |
| SimpleAllocator | 3 clients, 2 resources | 400 |
| Ewd840 | 3 nodes | 302 |
| CigaretteSmokers | 3 ingredients | 6 |
| LamportMutex | 3 processes, the first 12 levels | 5,516 |
| TwoPhase | 3 resource managers | 288 |
| GermanData | 2 nodes, 2 values | 3,390 |
| Bosco | 4 processes, 1 faulty, the first 3 levels | 2,984 |
| Sailfish | 4 nodes, 3 rounds, 1 Byzantine node | 6,994 |
| SimpleMutex | 2 processes | 12 |
| Peterson | 2 processes | 58 |
| Ticket | 3 threads, the first 12 levels | 188 |
| TicketNested | 3 threads, the first 12 levels | 176 |
| AlternatingBit | 2 values, the first 8 levels | 1,302 |
| BlockingQueue | 2 producers, 3 consumers, 2 places | 102 |
| AtomicBakery | 2 processes, the first 40 levels | 598 |

A `Small` file holds the model with finite types, for this count alone. Its `step` has the text of
the general model, with one exception. The small `Sailfish` leaves out the check of the assumptions
on quorums, because its instance satisfies them. `SailfishQuorums.lean` holds a proof of that.

Equal counts do not prove that two machines are equal. They catch a guard that is wrong, a missing
action and a wrong update, as long as the small instance reaches it. The instance of `Sailfish` does
not reach all of its code. With 3 rounds, no node follows an earlier leader when it orders the blocks,
and `commits` holds there because no node gets far enough. We compared that part with the original by
reading.

## Running it

```sh
cargo build --release -p formal-cli --manifest-path rust/Cargo.toml
uv run bench/protocols.py alone
uv run bench/protocols.py kept
uv run bench/protocols.py agent --only Bosco
uv run bench/protocols_tlc.py <TLAPS-Bench> <tla2tools.jar> --lean <lean of the toolchain>
```

To check the assumptions of `Sailfish`, give Lean the model and then the proof:
`cat bench/protocols/Sailfish.lean bench/protocols/SailfishQuorums.lean | lean --stdin`.

Without `--only`, `kept` also covers `EtcdRaftFull`, `HashicorpRaft`, `IvyTlb` and `OpenAddressing`, and `alone` and `agent` do not. The seven more small ones run only when `--only` names them. `kept` fails when a
property has no proof left. Each record names the version of **formal**, the version
of Claude Code and the commit. The records behind the table do not, because the script did not write
them yet. `agent` starts Claude Code with your login and costs money or usage. It runs in the sandbox that
[the other benchmark](../README.md) describes. The count needs Java and a clone of TLAPS-Bench. We
used commit `0f56adfcfd21fa314432ddb4246bceb46e6ff935` and TLC 1.8.0.

## The full Raft of etcd

`EtcdRaftFull.lean` is the first large specification. It is not one of the ten. The model states the
eight safety properties. It leaves out the ninth theorem, `CommitLiveness`, and so does the result of
the paper below. Alone, **formal** proves none
of the eight. An agent with **formal** proved all of them, in each of two runs:

| | Agent time | Cost | Main model |
|---|---|---|---|
| **formal** 3.17.0, second run | 27 min | $5.44 | Claude Opus 5.6, maximum effort, no helper agents |
| **formal** 3.16.0, first run | 41 min | $7.43 | Claude Opus 5.6, maximum effort, no helper agents |
| InVeil, from its paper | 2 h 10 min | $21.48 | Claude Opus 5.5, maximum effort, with helper agents |
| TLAPS harness, from the same paper | 11 h 10 min | $110.55 | Claude Opus 5.5, maximum effort |

The proofs hold for any number of servers. `proofs/EtcdRaftFull/invariant.lean` is the proof of the
second run, as the agent wrote it. **formal** checks it from an empty cache in 25 s. An
earlier version of this page said 13 to 25 s. The 13 s came from a setup where **formal** could not search
for counterexamples.

These numbers do not rank the tools:
- Our language model is newer than the paper's, so part of the gap can come from it.
- The machines differ: a laptop here, a server with 128 GiB of memory in the paper.
- We ran the agent twice. The second run had `formal check --draft`, a prompt that no longer asks for one
  file for each property, and a guide that warns against such copies. Two runs do not show how much of
  the gain comes from that.
- The paper uses commit `056dc50` of TLAPS-Bench, and we use `0f56adf`. The property `MoreUpToDateCorrectInv`
  compares two servers in the first and a majority in the second. So one of the eight can differ from the
  paper's.
- The Lean model existed before the runs. As we read the paper, its Veil models did too.
- The proofs are about the model, not about etcd's code.
- **formal** gives no random runs on this model, so the agent wrote its own simulator in both runs.
- The sandbox does not block the network, and InVeil's does. We read the commands of both runs. None used
  the network, except for **formal**'s own local server in the first run. The language model may know
  proofs of Raft.

The paper is by Yueyang Feng et al., "Efficient Multi-modal Verification of Distributed Protocols",
https://arxiv.org/abs/2612.22330. [Issue 225](https://github.com/yamafaktory/formal/issues/225) holds the
report of each run.

These parts differ from the TLA+ text, and none changes what the protocol can do:
- The servers are all numbers, and an action `start` sets the size of the cluster once.
- The configuration, the learners and the type of an entry are left out, because no step changes them.
- The numeric length of the durable log is left out, because it is always the length of the saved log.
- An append request whose entries are already there takes one branch. In TLA+ a second one changes nothing.

`protocols_raft_tlc.py` compares the model with TLC. Both follow one run of 69 steps, with three
elections, a log conflict, a commit, a snapshot and restarts. After each step, both take every
possible next step. The script compares how many states they reach, and a sum over the contents of
these states. It needs `CommunityModules-deps.jar` too. At depth 2, both reach 26,206 states.

```sh
uv run bench/protocols_raft_tlc.py <TLAPS-Bench> <tla2tools.jar> <CommunityModules-deps.jar> --lean <lean of the toolchain>
uv run bench/protocols.py agent --only EtcdRaftFull --minutes 720 --model claude-opus-5-6 --effort max --work <a folder on disk>
```

Two different sets of states can still have the same number and the same sum, but this is unlikely. The
script uses a cluster of three, and it does not check the properties. We compared those with the original
by reading. We planted nine mistakes in the Lean model to test the script, and it found six. This run does
not reach the states where the other three matter, so we compared those lines by reading too.

An agent that runs out of usage waits and goes on in the same session, and the wait is not counted.
An agent that stops with a property still open is told so, and goes on until its time ends.

## HashiCorp's Raft

`HashicorpRaft.lean` is the second large specification, with six safety properties. It adds what the
model of etcd leaves out: a leader changes the set of voters, one server at a time. A server also saves
a vote in two steps, a disk can stall, and a leader steps down when its lease ends.

Alone, **formal** proves none of the six. An agent with **formal** proved all six, in one run from scratch:

| | Agent time | Cost | Main model |
|---|---|---|---|
| **formal** 3.17.3 | 27 min | $6.03 | Claude Opus 5.6, maximum effort, no helper agents |
| InVeil, from its paper | 2 h 32 min | $42.38 | Claude Opus 5.5, maximum effort, with helper agents |
| TLAPS harness, from the same paper | 12 h | $120.09 | Claude Opus 5.5, maximum effort |

The proofs hold for any number of servers. `proofs/HashicorpRaft/safety.lean` is the proof as the agent
wrote it. **formal** checks it from an empty cache in 62 s, with the search for counterexamples.

The limits of the comparison for etcd hold here too: a newer language model, another machine, and a
model that existed before the run. The sandbox does not block the network. We read the agent's commands,
and none used it. The sandbox also hides our other proofs from the agent.

An earlier run does not count. Its login expired after 17 minutes and $4.00, with one of the six
properties proved. The agent of the second run started from an empty folder. Between the two runs we
fixed a fault that let **formal** fill the memory of the laptop on this model.

These parts differ from the TLA+ text, and none changes what the protocol can do:
- The servers are all numbers, and an action `start` sets the size of the cluster once.
- A client value is a number.
- A set of voters is a list in order, so two equal sets are one value.
- `DropStaleMessage` has no action of its own, because `lose` can remove any message.
- The action `refuseVote` is the first branch of `HandleRequestVoteRequest`, where a follower may refuse.

`protocols_hashicorp_tlc.py` compares the model with TLC, with the same arguments as the script above. Its
run has 82 steps. It changes the voters five times, and a leader removes itself. At depth 2, both reach 14,823 states.

We planted nine mistakes in the Lean model to test the script, and it found seven. The other two are a
wrong index for the committed voters after a truncation, and a next index that can reach 0. This run never
reaches a state where they matter, so we compared those lines by reading.

## Ivy's TLB shootdown

`IvyTlb.lean` is a protocol that keeps the address caches of processors in step. A processor that changes a
page map tells each other processor that uses this map. It waits until none of them reads the map. The
model has 28 actions and two properties:

- `no_error`: no processor uses a stale cache entry, and no lock is taken or released out of turn.
- `non_starvation`: each processor comes back to its main check, or to the end of its own refresh, again
  and again. This needs weak fairness for each processor, and strong fairness for three actions that wait
  for a lock.

Alone, **formal** proves neither in 87 s, and refutes neither. An agent with **formal** proved both, in one
run from scratch:

| | Agent time | Cost | Main model |
|---|---|---|---|
| **formal** 3.18.0 | 26 min | $5.60 | Claude Opus 5.6, maximum effort, no helper agents |
| InVeil, from its paper | 1 h 10 min | $19.52 | Claude Opus 5.5, maximum effort, with helper agents |
| TLAPS harness, from the same paper | 3 h 52 min | $48.80 | Claude Opus 5.5, maximum effort |

The proofs hold for any number of processors and page maps. `proofs/IvyTlb/properties.lean` is the proof as
the agent wrote it. **formal** checks it from an empty cache in 52 s.

The limits of the comparison for etcd hold here too: a newer language model, another machine, and a
model that existed before the run. The sandbox does not block the network. We searched the agent's 65
commands for network tools and for the TLA+ files, and found none.

The run found a fault in **formal**. con-ron, the second kernel, declined a correct proof of `no_error`
on its own. The agent worked around it with both theorems in one file, and the comment at the top of the
proof says so. Version 3.18.1 fixes the fault, so the two theorems no longer need one file.

These parts differ from the TLA+ text, and none changes what the protocol can do:

- Processors, page maps and page entries are numbers. An action `start` chooses once which processors and
  maps exist, and the values that `Init` leaves open.
- `non_starvation` starts after `start`. It assumes what the TLA+ text assumes of the constants: at least one
  processor and one map exist, and the first values are among them.
- The set of processors that an initiator still has to visit is a list of the processors that booted.

`protocols_tlc.py` compares `IvyTlbSmall.lean` with TLC, for two processors, two maps and two entries. The
first maps, entries and processors are fixed there. Both reach 218,233 states on 110 levels, with the same
number at each level. We planted twelve mistakes in the Lean model, and the comparison found eleven, on the
first 60 levels. The twelfth lets the responder wait for its action lock. That lock is always free at this
point, so the mistake changes no state.

The comparison covers states, not fairness. TLC also checked `NonStarvation` on the TLA+ text. It holds for two
processors, one map and two entries, and for two of each. With three processors, one map and one
entry, TLC gave no answer within 25 minutes.

## The hash table of TLC

`OpenAddressing.lean` is the table in which TLC stores the states it visits. Several writers insert
fingerprints into one table, without a lock. When a writer finds no free slot, it waits for the other
writers to pause. It sorts the table and merges it into a list on disk. The model has 20 actions and five
safety properties:

- `contains`: a fingerprint is found exactly when a writer inserted it, also in the middle of a sort.
- `duplicates`: no fingerprint is in the table twice, except during an eviction.
- `consistent`: the table and the disk agree on where each fingerprint is, except during an eviction.
- `sorted`: the lists on disk stay in ascending order.
- `complete_as_safety`: once a writer is done, each fingerprint is inserted.

Alone, **formal** proves none of the five in 156 s, and refutes none. It could not search `contains` and
`consistent` for a counterexample. An agent with **formal** proved all five, in one run from scratch:

| | Agent time | Cost | Main model |
|---|---|---|---|
| **formal** 3.19.0 | 22 min | $4.81 | Claude Opus 5.6, maximum effort, no helper agents |
| InVeil, from its paper | 1 h 21 min | $17.38 | Claude Opus 5.5, maximum effort, with helper agents |
| TLAPS harness, from the same paper | 7 h 41 min | $36.61 | Claude Opus 5.5, maximum effort |

The proofs hold for any number of writers and any constants that the TLA+ text allows. They are in
`proofs/OpenAddressing/`, as the agent wrote them. **formal** checks them from an empty cache in 29 s.

The limits of the comparison for etcd hold here too: a newer language model, another machine, and a
model that existed before the run. The sandbox does not block the network. We searched the agent's 29
commands for network tools and for the TLA+ files, and found none.

**What the properties do not cover.** The agent found two limits of the TLA+ text, and we checked both:

- The home slot of a fingerprint comes from an integer division. Either each fingerprint has its own
  home, or all of them share one. We computed the homes for 3,520 choices of the constants and found no
  other case. With homes of their own and at least one probe, the fingerprints do not collide.
- The text counts the readers, but their process is commented out. With a reader, an eviction waits for
  good, and the sort never runs.

These parts differ from the TLA+ text, and none changes what the protocol can do:

- An action `start` chooses the constants once, among those that the TLA+ text allows.
- `min(fps)` and `max(fps)` are two of these constants, `lowest` and `highest`. Each must be in `fps` and
  bound it.
- `pick` is two actions, one for each branch. `finish` is the branch that ends the writer.
- The empty slot is `none`. Fingerprints and positions are integers.
- A frame of the stack leaves out the procedure and the return label, because `Evict` has one caller.
- `sorted` compares each pair of a list. The TLA+ text compares neighbours, which says the same.

`protocols_tlc.py` compares the model with TLC on three instances with two writers. `OpenAddressing` has
two slots and evicts several times. `OpenAddressingWrapped` has four slots, and its fingerprints wrap past the
end of the table. In both, all fingerprints share one home. In `OpenAddressingApart`, each has its own. All
three reach the same number of states as TLC at each level: 13,689, 54,437 and 2,323 in all. We planted
24 mistakes in the Lean model, and the first two comparisons found 20. The other four change no state of these
instances, so we compared those lines by reading.

TLC also checked the five properties on the TLA+ text. They hold on five more instances, the largest
with 5,409,992 states.

## How the ten were chosen

We chose them before the first run, by three rules: an MIT licence, a state machine, and at most
about 140 lines of model. The list mixes kinds of protocol, and we expected Bosco and Sailfish to be
hard. Each one stays in the table whatever **formal** answers.

## Sources

The models of the ten specifications follow these files of TLAPS-Bench, all under the MIT licence.
`LICENSE` holds its text.

- `two_thread_mutex.tla`, after an example of Anvil, Copyright 2022 VMware, Inc.
- The other nine come from the [TLA+ Examples](https://github.com/tlaplus/Examples), Copyright (c)
  2016 The TLA+ project and other contributors. Igor Konnov, Thanh Hai Tran and Josef Widder wrote
  `bosco.tla`. Giuliano Losa wrote `Sailfish.tla`.

The seven more small ones follow these files. We rewrote each one in Lean:

- `SimpleMutex.tla`, `Peterson.tla` and `AtomicBakery.tla` come from the examples of the
  [TLA+ Proof System](https://github.com/tlaplus/tlapm), Copyright (c) 2008 INRIA and Microsoft Corporation and (c) 2023 Linux
  Foundation, under the BSD 2-Clause licence, in `LICENSE-BSD-2-Clause`.
- `ivy_examples_ticket.tla`, `ivy_examples_ticket_nested.tla` and `ivy_examples_alternating_bit_protocol.tla` translate examples of
  [Ivy](https://github.com/kenmcmil/ivy), Copyright (c) Microsoft Corporation, under the MIT licence, in `LICENSE`.
- `BlockingQueue.tla` comes from [lemmy/BlockingQueue](https://github.com/lemmy/BlockingQueue), Copyright (c) 2020 Markus A. Kuppe,
  under the MIT licence, in `LICENSE`.

`EtcdRaftFull.lean` follows a larger one, `etcd_raft.tla`. We rewrote it in Lean and changed what
the section on the model lists. The original is Copyright 2024 The etcd Authors, under the Apache
License 2.0, in `LICENSE-Apache-2.0`. It builds on a specification of Raft that is Copyright 2014
Diego Ongaro, 2015 Brandon Amos and Huanchen Zhang, 2016 Daniel Ricketts, 2021 George Pîrlea and
Darius Foo, under the Creative Commons Attribution 4.0 licence, in `LICENSE-CC-BY-4.0`.

`HashicorpRaft.lean` follows `HashicorpRaftRuntime.tla`. We rewrote it in Lean and changed what its
section lists. TLAPS-Bench adapted that file from the
[Specula case studies](https://github.com/specular-org/specula-case-studies/tree/8885d2c0687d1e197f261585919718a035ce4464/systems/hashicorp-raft).
That repository states no licence, as of 23 December 2026. The case study follows a fork of
[hashicorp/raft](https://github.com/hashicorp/raft), and no code of it is here.

`IvyTlb.lean` follows `ivy_examples_tlb.tla` of TLAPS-Bench, which translates `tlb.ivy` of
[Ivy](https://github.com/kenmcmil/ivy). We rewrote it in Lean and changed what its section lists. The
original is Copyright (c) Microsoft Corporation, under the MIT licence, in `LICENSE`.

`OpenAddressing.lean` follows `OpenAddressing.tla` of TLAPS-Bench, which comes from the `mku-OA` branch of a
[fork of the TLA+ Examples](https://github.com/lemmy/Examples). Markus A. Kuppe wrote it. We rewrote it in
Lean and changed what its section lists. The original is Copyright (c) 2016 The TLA+ project and other
contributors, under the MIT licence, in `LICENSE`.

Papers:

- Qian Cheng et al., "TLAPS-Bench: Formally Proving Correctness of Real-World System Specifications
  with TLA+ Proof System", https://arxiv.org/abs/2611.02849.
- Yueyang Feng, Qiyuan Zhao, Dipesh Kafle, George Pîrlea, Vasilii Nesterov, Riyaz Ahuja, Linard
  Arquint and Ilya Sergey, "Efficient Multi-modal Verification of Distributed Protocols",
  https://arxiv.org/abs/2612.22330.
- Martín Abadi and Leslie Lamport, "The Existence of Refinement Mappings", Theoretical Computer
  Science 82(2), 1991, https://doi.org/10.1016/0304-3975(91)90224-P. We know of no arXiv version.
- Yee Jiun Song and Robbert van Renesse, "Bosco: One-Step Byzantine Asynchronous Consensus", DISC
  2008. We know of no arXiv version.
