# The 29 protocols of IC3Syn

[IC3Syn](https://arxiv.org/abs/2605.24619) finds the inductive invariants of a protocol with a language
model. Its Table 1 covers 29 distributed protocols. This folder holds Lean models of them, and what **formal** proves about
each one without help. Seven of the models are in [`tests/fixtures/machines`](../../tests/fixtures/machines), because the
tests check them.

**formal** proves **22 of the 29** alone, each in less than 27 s.

| | Name in the paper | Model | Proved alone | Time |
|---|---|---|---|---|
| 1 | `tla-consensus` | [`Consensus`](Consensus.lean) | yes | 1.5 s |
| 2 | `tla-tcommit` | [`TransactionCommit`](TransactionCommit.lean) | yes | 1.8 s |
| 3 | `i4-lock-server` | [`LockServer`](LockServer.lean) | yes | 4.0 s |
| 4 | `ex-quorum-leader-election` | [`QuorumLeaderElection`](../../tests/fixtures/machines/QuorumLeaderElection.lean) | yes | 2.7 s |
| 5 | `pyv-toy-consensus-forall` | [`ToyConsensusForall`](ToyConsensusForall.lean) | yes | 2.7 s |
| 6 | `tla-simple` | [`Simple`](Simple.lean) | no | 55.5 s |
| 7 | `ex-lockserv-automaton` | [`LockservAutomaton`](LockservAutomaton.lean) | yes | 7.0 s |
| 8 | `tla-simpleregular` | [`SimpleRegular`](SimpleRegular.lean) | no | 58.5 s |
| 9 | `pyv-sharded-kv` | [`ShardedKv`](../../tests/fixtures/machines/ShardedKv.lean) | yes | 15.8 s |
| 10 | `pyv-lockserv` | [`Lockserv`](../../tests/fixtures/machines/Lockserv.lean) | yes | 7.0 s |
| 11 | `tla-twophase` | [`TwoPhase`](TwoPhase.lean) | yes | 12.5 s |
| 12 | `i4-learning-switch` | [`LearningSwitchFlood`](LearningSwitchFlood.lean) | 2 of 4 | 282.0 s |
| 13 | `ex-simple-decentralized-lock` | [`DecentralizedLockToken`](DecentralizedLockToken.lean) | yes | 11.2 s |
| 14 | `i4-two-phase-commit` | [`TwoPhaseCommit`](../../tests/fixtures/machines/TwoPhaseCommit.lean) | yes | 5.0 s |
| 15 | `pyv-consensus-wo-decide` | [`ConsensusWithoutDecide`](ConsensusWithoutDecide.lean) | yes | 3.9 s |
| 16 | `pyv-consensus-forall` | [`ConsensusForall`](../../tests/fixtures/machines/ConsensusForall.lean) | yes | 4.5 s |
| 17 | `pyv-learning-switch` | [`LearningSwitch`](LearningSwitch.lean) | 3 of 4 | 157.7 s |
| 18 | `pyv-sharded-kv-no-lost-keys` | [`ShardedKvNoLostKeys`](ShardedKvNoLostKeys.lean) | no | 37.7 s |
| 19 | `ex-naive-consensus` | [`NaiveConsensus`](NaiveConsensus.lean) | yes | 2.9 s |
| 20 | `pyv-client-server-ae` | [`ClientServer`](ClientServer.lean) | yes | 4.4 s |
| 21 | `ex-simple-election` | [`SimpleElection`](../../tests/fixtures/machines/SimpleElection.lean) | yes | 2.8 s |
| 22 | `pyv-toy-consensus-epr` | [`ToyConsensusEpr`](ToyConsensusEpr.lean) | yes | 2.8 s |
| 23 | `ex-toy-consensus` | [`ToyConsensus`](ToyConsensus.lean) | yes | 2.5 s |
| 24 | `pyv-client-server-db-ae` | [`ClientServerDb`](ClientServerDb.lean) | yes | 26.2 s |
| 25 | `pyv-firewall` | [`Firewall`](Firewall.lean) | yes | 9.5 s |
| 26 | `ex-majorityset-leader-election` | [`MajoritysetLeaderElection`](MajoritysetLeaderElection.lean) | yes | 2.9 s |
| 27 | `pyv-consensus-epr` | [`ConsensusEpr`](../../tests/fixtures/machines/ConsensusEpr.lean) | yes | 4.1 s |
| 28 | `mldr` | [`MongoLoglessDynamicRaft`](MongoLoglessDynamicRaft.lean) | no | 25.2 s |
| 29 | `pyv-paxos-epr` | [`PaxosEpr`](PaxosEpr.lean) | no | 62.9 s |

- **Proved alone** is one `formal check` with an empty cache and no proof file. **formal** uses no language model.
- **Time** is one run on an Intel i9-13900H laptop with Lean 4.37.0. One check ran at a time.
- The time of a protocol that stays open is the time until **formal** gives up. It found no counterexample to any of them.
- `LearningSwitch` and `LearningSwitchFlood` have four properties each. The other models of this folder have one.

## How this compares with the paper

IC3Syn finds an invariant for each of the 29, so it does more than **formal** does alone. These times do not
compare with the times of the paper, for three reasons:

- The hardware differs, and IC3Syn waits for a language model.
- The result differs. IC3Syn gives an invariant, which its authors then prove with TLAPS. **formal** gives a proof that
  Lean checks.
- Some models are smaller. The models with a quorum fix 3 nodes, because a quorum is a list of
  distinct nodes with more than half of them. So does `TwoPhase`, and so do `Simple` and `SimpleRegular`. TLA+ leaves the
  number open.

## The seven that stay open

- `ShardedKvNoLostKeys`, `Simple` and `SimpleRegular` state that something exists. The learner of **formal** finds few invariants of that kind.
- `LearningSwitch` and `LearningSwitchFlood` state that each routing table of a network is an order.
- `PaxosEpr` and `MongoLoglessDynamicRaft` are the two hardest protocols of the paper too. IC3Syn takes 1,806 s and 4,525 s for them.

An agent can still write these proofs. Nobody tried that here.

## Where the models come from

We wrote each model from the TLA+ file of the protocol in the benchmarks of
[Endive](https://github.com/will62794/endive), at commit `8b6f2ab`. That repository states no licence, so we copied no text from it.

`PaxosEpr` differs from the file `paxos_epr.tla` there in two places. The file never records that a node leaves a round.
Its `Next` also calls `Decide` with the round and the value swapped, so no node decides anything. Our model does
both as *Paxos Made EPR* describes. The authors of IC3Syn take this protocol from the IC3PO repository instead.

## Sources

- Weining Cao, Guangyuan Wu, Yuan Yao, Hengfeng Wei, Taolue Chen, Xiaoxing Ma, *Synthesizing Inductive Invariants
  for Distributed Protocols via IC3 and Large Language Models*, https://arxiv.org/abs/2605.24619
- Oded Padon, Giuliano Losa, Mooly Sagiv, Sharon Shoham, *Paxos Made EPR: Decidable Reasoning about
  Distributed Protocols*, OOPSLA 2017, https://arxiv.org/abs/1710.07191
- William Schultz, Ian Dardik, Stavros Tripakis, *Plain and Simple Inductive Invariant Inference for Distributed
  Protocols in TLA+*, https://arxiv.org/abs/2205.06360
