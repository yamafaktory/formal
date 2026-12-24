# The 29 protocols of IC3Syn

[IC3Syn](https://arxiv.org/abs/2605.24619) finds the inductive invariants of a protocol with a language
model. Its Table 1 covers 29 distributed protocols. This folder holds Lean models of them, and the two
proofs that an agent wrote. Six of the models are in [`tests/fixtures/machines`](../../tests/fixtures/machines), because the
tests check them.

**All 29 are proved.** **formal** proves **27 of the 29** alone. An agent wrote the proofs of the two others, and **formal** checks
them. `LearningSwitchFlood` takes 206 s, `SimpleRegular` 88 s, `TwoPhaseCommit` 79 s, `LearningSwitch` 65 s and
`ShardedKvNoLostKeys` 43 s. Each of the others takes less than 17 s.

| | Name in the paper | Model | Proved alone | Time |
|---|---|---|---|---|
| 1 | `tla-consensus` | [`Consensus`](Consensus.lean) | yes | 1.5 s |
| 2 | `tla-tcommit` | [`TransactionCommit`](TransactionCommit.lean) | yes | 2.8 s |
| 3 | `i4-lock-server` | [`LockServer`](LockServer.lean) | yes | 4.0 s |
| 4 | `ex-quorum-leader-election` | [`QuorumLeaderElection`](../../tests/fixtures/machines/QuorumLeaderElection.lean) | yes | 2.7 s |
| 5 | `pyv-toy-consensus-forall` | [`ToyConsensusForall`](ToyConsensusForall.lean) | yes | 2.7 s |
| 6 | `tla-simple` | [`Simple`](Simple.lean) | yes | 16.1 s |
| 7 | `ex-lockserv-automaton` | [`LockservAutomaton`](LockservAutomaton.lean) | yes | 7.0 s |
| 8 | `tla-simpleregular` | [`SimpleRegular`](SimpleRegular.lean) | yes | 87.9 s |
| 9 | `pyv-sharded-kv` | [`ShardedKv`](../../tests/fixtures/machines/ShardedKv.lean) | yes | 15.8 s |
| 10 | `pyv-lockserv` | [`Lockserv`](../../tests/fixtures/machines/Lockserv.lean) | yes | 7.0 s |
| 11 | `tla-twophase` | [`TwoPhase`](TwoPhase.lean) | yes | 12.5 s |
| 12 | `i4-learning-switch` | [`LearningSwitchFlood`](LearningSwitchFlood.lean) | yes | 206 s |
| 13 | `ex-simple-decentralized-lock` | [`DecentralizedLockToken`](DecentralizedLockToken.lean) | yes | 11.2 s |
| 14 | `i4-two-phase-commit` | [`TwoPhaseCommit`](TwoPhaseCommit.lean) | yes | 78.6 s |
| 15 | `pyv-consensus-wo-decide` | [`ConsensusWithoutDecide`](ConsensusWithoutDecide.lean) | yes | 3.9 s |
| 16 | `pyv-consensus-forall` | [`ConsensusForall`](../../tests/fixtures/machines/ConsensusForall.lean) | yes | 4.5 s |
| 17 | `pyv-learning-switch` | [`LearningSwitch`](LearningSwitch.lean) | yes | 65 s |
| 18 | `pyv-sharded-kv-no-lost-keys` | [`ShardedKvNoLostKeys`](ShardedKvNoLostKeys.lean) | yes | 42.9 s |
| 19 | `ex-naive-consensus` | [`NaiveConsensus`](NaiveConsensus.lean) | yes | 2.9 s |
| 20 | `pyv-client-server-ae` | [`ClientServer`](ClientServer.lean) | yes | 4.4 s |
| 21 | `ex-simple-election` | [`SimpleElection`](../../tests/fixtures/machines/SimpleElection.lean) | yes | 2.8 s |
| 22 | `pyv-toy-consensus-epr` | [`ToyConsensusEpr`](ToyConsensusEpr.lean) | yes | 2.8 s |
| 23 | `ex-toy-consensus` | [`ToyConsensus`](ToyConsensus.lean) | yes | 2.5 s |
| 24 | `pyv-client-server-db-ae` | [`ClientServerDb`](ClientServerDb.lean) | yes | 6.7 s |
| 25 | `pyv-firewall` | [`Firewall`](Firewall.lean) | yes | 9.5 s |
| 26 | `ex-majorityset-leader-election` | [`MajoritysetLeaderElection`](MajoritysetLeaderElection.lean) | yes | 2.9 s |
| 27 | `pyv-consensus-epr` | [`ConsensusEpr`](../../tests/fixtures/machines/ConsensusEpr.lean) | yes | 4.1 s |
| 28 | `mldr` | [`MongoLoglessDynamicRaft`](MongoLoglessDynamicRaft.lean) | no, [an agent wrote the proof](proofs/MongoLoglessDynamicRaft/safety.always.lean) | 7 s |
| 29 | `pyv-paxos-epr` | [`PaxosEpr`](PaxosEpr.lean) | no, [an agent wrote the proof](proofs/PaxosEpr/safety.always.lean) | 6 s |

- **Proved alone** is one `formal check` with an empty cache and no proof file. **formal** uses no language model.
- **Time** is one run, and the median of three for `TransactionCommit` and `TwoPhaseCommit`,
  on an Intel i9-13900H laptop with Lean 4.37.0. One check ran at a time.
- For the two protocols with a proof of an agent, the time is the time to check that proof. Without the proof, **formal** gives up
  after 49.5 s and 69.4 s, and finds no counterexample.
- `LearningSwitch` and `LearningSwitchFlood` have four properties each, and `TwoPhaseCommit` has three. The other models have one.

## How this compares with the paper

IC3Syn finds an invariant for each of the 29 with a language model. **formal** finds one for 27 without a language model. These times do not
compare with the times of the paper, for three reasons:

- The hardware differs, and IC3Syn waits for a language model.
- The result differs. IC3Syn gives an invariant. Agents then prove it with TLAPS, mostly without human help. **formal** gives a
  proof that Lean checks.
- Some models are smaller than the TLA+ files. The next section lists each difference.

## How the models differ from the TLA+ files

TLA+ leaves the sets of nodes, keys and values open, and a set can be infinite in Lean. These are the differences:

- **3 nodes.** The models with a quorum fix 3 nodes, because a quorum is a list of distinct nodes with more than half of
  them. `MongoLoglessDynamicRaft` is the exception, because each configuration there is a list of its own. `TransactionCommit`,
  `TwoPhase`, `Simple` and `SimpleRegular` fix 3 nodes too.
- **Any finite number of nodes.** In `TwoPhaseCommit` nodes join before the protocol starts. With all numbers as nodes, the vote
  never ends, so no node ever commits.
- **A setup before the start.** TLA+ starts from any value of some variables. `Firewall`, `ClientServer`, `ClientServerDb` and
  `LearningSwitchFlood` choose these values one by one, before an action `start`. In `LearningSwitchFlood` this includes the
  links. The TLA+ file links the nodes in pairs. In the model, each node links to any one node, so the
  proof covers more networks.
- **One fixed start.** `ConsensusWithoutDecide` and `ConsensusForall` start with the quorum `[0, 1]`, not with any quorum.
  `MongoLoglessDynamicRaft` starts with the configuration `[0, 1, 2]`. In `ShardedKv` and `ShardedKvNoLostKeys`, node `k` owns key
  `k` at the start. In `DecentralizedLockToken`, node 0 holds the lock.
- **A repaired Paxos.** `PaxosEpr` differs from `paxos_epr.tla` in four places, and follows *Paxos Made EPR* in the first
  three. The file never records that a node leaves a round. Its `Next` calls `Decide` with the round and the value swapped, so
  no node decides anything. Its `Propose` compares the wrong round when it looks for the latest vote. The model also leaves out
  `one_b_max_vote`, which the file writes and never reads. The authors of IC3Syn take this protocol from the IC3PO repository instead.

## The two that need an agent

`PaxosEpr` and `MongoLoglessDynamicRaft` are the two hardest protocols of the paper too. IC3Syn takes 1,806 s and 4,525 s for them.
Both need a fact about each quorum, and **formal** does not learn such a fact yet. An agent wrote both proofs, in
[`proofs/`](proofs). The proof of `MongoLoglessDynamicRaft` holds for any number of nodes. The proof of `PaxosEpr` holds for 3 nodes.

## What the learner needed

- `ShardedKvNoLostKeys`, `Simple` and `SimpleRegular` state that something exists. **formal** proves them since 3.23.0, because its
  learner names constants of the spec and two unknowns.
- `LearningSwitch` and `LearningSwitchFlood` state that each routing table of a network is an order. **formal** proves them since
  3.24.0. Its learner reads the states of long runs faster, and learns which node a number of the state names.
  The model of `LearningSwitchFlood` changed in 3.24.0 too. Before, its links were fixed.

## Where the models come from

We wrote each model from the TLA+ file of the protocol in the benchmarks of
[Endive](https://github.com/will62794/endive), at commit `8b6f2ab`. That repository states no licence, so we copied no text from it.

## Sources

- Weining Cao, Guangyuan Wu, Yuan Yao, Hengfeng Wei, Taolue Chen, Xiaoxing Ma, *Synthesizing Inductive Invariants
  for Distributed Protocols via IC3 and Large Language Models*, https://arxiv.org/abs/2605.24619
- Oded Padon, Giuliano Losa, Mooly Sagiv, Sharon Shoham, *Paxos Made EPR: Decidable Reasoning about
  Distributed Protocols*, OOPSLA 2017, https://arxiv.org/abs/1710.07191
- William Schultz, Ian Dardik, Stavros Tripakis, *Plain and Simple Inductive Invariant Inference for Distributed
  Protocols in TLA+*, https://arxiv.org/abs/2205.06360
