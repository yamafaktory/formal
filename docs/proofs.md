# The proofs that formal checks

This page lists the models in this repository whose properties are proved. **formal** proves 73 of these properties alone,
with no proof file and no language model. An agent wrote the proofs of the other 50. In all, 123 properties hold.

**formal** trusts no solver: Lean's kernel checks every proof, and a second kernel replays the ones your agent writes.

- **Check** is the time of one `formal check` of the whole model with an empty cache, on an Intel i9-13900H laptop with Lean 4.37.0.
  For **formal** alone the check runs without any proof file. For an agent it runs with the proof files. Up to three checks ran side by side.
- A property that ends in `.always` holds in every state the model can reach. The others say what must happen in the end.
  `preserved` of `SimpleMutex` is the exception: it says that one step from any state keeps the invariant.
- Each proof is about the model, not about the program that the model describes. Some models with a quorum fix 3 nodes.
- `uv run bench/proofs.py` runs all checks again. It writes [the record](../bench/proofs.json) and this page.
- Two folders are not on this page. [`proofs/`](../proofs) holds the proofs about the code of **formal** itself.
  [`tests/fixtures/machines`](../tests/fixtures/machines/README.md) holds the models of the tests. Only six of them are here, under IC3Syn.

## Locks and other models from outside

[`bench/held_out`](../bench/held_out/README.md) says where each model comes from, and how **formal** first did on it.

| Model | What it is | Properties | Who wrote the proof | Check |
|---|---|---|---|---|
| [`Anderson`](../bench/held_out/Anderson.lean) | a lock where each thread waits at its own place of an array | `mutual_exclusion.always` | **formal** alone | 63 s |
| [`Anderson`](../bench/held_out/Anderson.lean) | a lock where each thread waits at its own place of an array | `served` | [an agent](../bench/held_out/proofs/Anderson) | 72 s |
| [`Aravind`](../bench/held_out/Aravind.lean) | a lock with a date for each thread | `mutual_exclusion.always` | **formal** alone | 74 s |
| [`Aravind`](../bench/held_out/Aravind.lean) | a lock with a date for each thread | `served` | [an agent](../bench/held_out/proofs/Aravind) | 78 s |
| [`AravindAlt`](../bench/held_out/AravindAlt.lean) | the same lock with the change of the paper | `mutual_exclusion.always` | **formal** alone | 78 s |
| [`AravindAlt`](../bench/held_out/AravindAlt.lean) | the same lock with the change of the paper | `served` | [an agent](../bench/held_out/proofs/AravindAlt) | 77 s |
| [`Arbiter`](../bench/held_out/Arbiter.lean) | a turn that goes around, and that an idle thread passes on | `mutual_exclusion.always`, `served` | **formal** alone | 14 s |
| [`Bakery`](../bench/held_out/Bakery.lean) | the bakery algorithm, where a thread takes its number in one step | `mutual_exclusion.always`, `served` | [an agent](../bench/held_out/proofs/Bakery) | 9 s |
| [`Barriers`](../bench/held_out/Barriers.lean) | a barrier that threads use again and again | `one_holds_the_lock.always`, `the_lock_is_taken.always` | **formal** alone | 210 s |
| [`BurnsLynch`](../bench/held_out/BurnsLynch.lean) | the lock of Burns and Lynch | `mutual_exclusion.always` | **formal** alone | 45 s |
| [`Clh`](../bench/held_out/Clh.lean) | a lock where each thread waits for the one before it in a queue | `mutual_exclusion.always`, `served` | [an agent](../bench/held_out/proofs/Clh) | 11 s |
| [`Dijkstra`](../bench/held_out/Dijkstra.lean) | Dijkstra's lock | `mutual_exclusion.always` | **formal** alone | 73 s |
| [`InternalMemory`](../bench/held_out/InternalMemory.lean) | a memory that answers each request | `served` | **formal** alone | 13 s |
| [`KState`](../bench/held_out/KState.lean) | Dijkstra's ring of nodes with a value each, from a start with one privilege | `one_privilege.always`, `served` | **formal** alone | 53 s |
| [`Knuth`](../bench/held_out/Knuth.lean) | Knuth's lock | `mutual_exclusion.always` | **formal** alone | 83 s |
| [`Knuth`](../bench/held_out/Knuth.lean) | Knuth's lock | `served` | [an agent](../bench/held_out/proofs/Knuth) | 92 s |
| [`LamportOneBit`](../bench/held_out/LamportOneBit.lean) | Lamport's lock with one bit | `mutual_exclusion.always` | **formal** alone | 57 s |
| [`LamportOneBitFair`](../bench/held_out/LamportOneBitFair.lean) | Lamport's lock with one bit, made fair | `mutual_exclusion.always` | **formal** alone | 126 s |
| [`LamportOneBitFair`](../bench/held_out/LamportOneBitFair.lean) | Lamport's lock with one bit, made fair | `served` | [an agent](../bench/held_out/proofs/LamportOneBitFair) | 114 s |
| [`LamportThreeBit`](../bench/held_out/LamportThreeBit.lean) | Lamport's lock with three bits | `mutual_exclusion.always`, `served` | [an agent](../bench/held_out/proofs/LamportThreeBit) | 14 s |
| [`SingleLaneBridge`](../bench/held_out/SingleLaneBridge.lean) | cars that cross a bridge with one lane | `one_car_in_each_place.always`, `one_direction.always` | **formal** alone | 52 s |
| [`SzymanskiFlag`](../bench/held_out/SzymanskiFlag.lean) | Szymanski's lock with a waiting room | `served` | [an agent](../bench/held_out/proofs/SzymanskiFlag) | 251 s |

## TLAPS-Bench

[`bench/protocols`](../bench/protocols/README.md) holds models of specifications of [TLAPS-Bench](https://github.com/specular-org/TLAPS-Bench).

| Model | What it is | Properties | Who wrote the proof | Check |
|---|---|---|---|---|
| [`AlternatingBit`](../bench/protocols/AlternatingBit.lean) | the alternating bit protocol | `values_from_sender.always` | [an agent](../bench/protocols/proofs/AlternatingBit) | 11 s |
| [`AtomicBakery`](../bench/protocols/AtomicBakery.lean) | Lamport's bakery with atomic reads | `mutual_exclusion.always` | [an agent](../bench/protocols/proofs/AtomicBakery) | 15 s |
| [`BlockingQueue`](../bench/protocols/BlockingQueue.lean) | a bounded queue between producers and consumers | `deadlock_freedom.always` | **formal** alone | 31 s |
| [`Bosco`](../bench/protocols/Bosco.lean) | Byzantine consensus in one step | `lemma3.always`, `lemma4_0.always`, `lemma4_1.always` | [an agent](../bench/protocols/proofs/Bosco) | 6 s |
| [`CigaretteSmokers`](../bench/protocols/CigaretteSmokers.lean) | cigarette smokers | `dealer_offers.always`, `one_smokes.always` | **formal** alone | 11 s |
| [`EtcdRaftFull`](../bench/protocols/EtcdRaftFull.lean) | the full Raft of etcd | `committed_is_durable.always`, `election_safety.always`, `leader_completeness.always`, `log_inv.always`, `log_matching.always`, `more_than_one_leader.always`, `more_up_to_date.always`, `quorum_log.always` | [an agent](../bench/protocols/proofs/EtcdRaftFull) | 16 s |
| [`Ewd840`](../bench/protocols/Ewd840.lean) | termination detection on a ring | `detection.always` | **formal** alone | 19 s |
| [`Ewd840Refines`](../bench/protocols/Ewd840Refines.lean) | the ring refines termination detection | `refines.always` | **formal** alone | 78 s |
| [`GermanData`](../bench/protocols/GermanData.lean) | cache coherence | `transaction_consistency.always` | **formal** alone | 222 s |
| [`GermanData`](../bench/protocols/GermanData.lean) | cache coherence | `data_prop.always`, `directory_accurate.always`, `exclusive_isolation.always`, `writeback_carries_latest.always` | [an agent](../bench/protocols/proofs/GermanData) | 17 s |
| [`GermanRefines`](../bench/protocols/GermanRefines.lean) | the cache with data refines the one without | `refines.always` | [an agent](../bench/protocols/proofs/GermanRefines) | 6 s |
| [`HashicorpRaft`](../bench/protocols/HashicorpRaft.lean) | HashiCorp's Raft | `committed_entries_preserved.always`, `configuration_safety.always`, `election_safety.always`, `leader_completeness.always`, `log_matching.always`, `state_machine_safety.always` | [an agent](../bench/protocols/proofs/HashicorpRaft) | 32 s |
| [`IvyTlb`](../bench/protocols/IvyTlb.lean) | Ivy's TLB shootdown | `no_error.always`, `non_starvation` | [an agent](../bench/protocols/proofs/IvyTlb) | 50 s |
| [`LamportMutex`](../bench/protocols/LamportMutex.lean) | Lamport's distributed lock | `bounded_network.always`, `mutex.always` | [an agent](../bench/protocols/proofs/LamportMutex) | 12 s |
| [`OpenAddressing`](../bench/protocols/OpenAddressing.lean) | the hash table of TLC | `complete_as_safety.always`, `consistent.always`, `contains.always`, `duplicates.always`, `sorted.always` | [an agent](../bench/protocols/proofs/OpenAddressing) | 21 s |
| [`Peterson`](../bench/protocols/Peterson.lean) | Peterson's lock for two processes | `first_enters`, `mutual_exclusion.always`, `second_enters` | **formal** alone | 28 s |
| [`ReadersWriters`](../bench/protocols/ReadersWriters.lean) | readers and writers | `not_both.always`, `one_writer.always` | **formal** alone | 3 s |
| [`Sailfish`](../bench/protocols/Sailfish.lean) | Byzantine consensus on a graph of blocks | `agreement.always`, `commits.always`, `edges_descend.always` | [an agent](../bench/protocols/proofs/Sailfish) | 8 s |
| [`SimpleAllocator`](../bench/protocols/SimpleAllocator.lean) | resource allocator | `mutex.always` | **formal** alone | 3 s |
| [`SimpleMutex`](../bench/protocols/SimpleMutex.lean) | the first half of that lock, without the turn | `inductive_invariant.always`, `mutual_exclusion.always` | **formal** alone | 6 s |
| [`Ticket`](../bench/protocols/Ticket.lean) | a lock that hands out tickets | `mutual_exclusion.always`, `non_starvation` | **formal** alone | 30 s |
| [`TicketNested`](../bench/protocols/TicketNested.lean) | the same, with work inside the critical section | `mutual_exclusion.always`, `non_starvation` | **formal** alone | 76 s |
| [`TwoPhase`](../bench/protocols/TwoPhase.lean) | two-phase commit | `consistent.always` | **formal** alone | 30 s |
| [`TwoPhaseRefines`](../bench/protocols/TwoPhaseRefines.lean) | two-phase commit refines transaction commit | `refines.always` | **formal** alone | 26 s |
| [`TwoThreadMutex`](../bench/protocols/TwoThreadMutex.lean) | liveness of a lock | `termination` | **formal** alone | 6 s |

## IC3Syn

[`bench/ic3syn`](../bench/ic3syn/README.md) holds models of the 29 protocols of [IC3Syn](https://arxiv.org/abs/2605.24619), under their names in the paper.

| Model | What it is | Properties | Who wrote the proof | Check |
|---|---|---|---|---|
| [`ClientServer`](../bench/ic3syn/ClientServer.lean) | `pyv-client-server-ae` | `safety.always` | **formal** alone | 6 s |
| [`ClientServerDb`](../bench/ic3syn/ClientServerDb.lean) | `pyv-client-server-db-ae` | `safety.always` | **formal** alone | 10 s |
| [`Consensus`](../bench/ic3syn/Consensus.lean) | `tla-consensus` | `safety.always` | **formal** alone | 3 s |
| [`ConsensusWithoutDecide`](../bench/ic3syn/ConsensusWithoutDecide.lean) | `pyv-consensus-wo-decide` | `safety.always` | **formal** alone | 6 s |
| [`DecentralizedLockToken`](../bench/ic3syn/DecentralizedLockToken.lean) | `ex-simple-decentralized-lock` | `safety.always` | **formal** alone | 15 s |
| [`Firewall`](../bench/ic3syn/Firewall.lean) | `pyv-firewall` | `safety.always` | **formal** alone | 12 s |
| [`LearningSwitch`](../bench/ic3syn/LearningSwitch.lean) | `pyv-learning-switch` | `antisymmetric.always`, `linear.always`, `reflexive.always`, `transitive.always` | **formal** alone | 83 s |
| [`LearningSwitchFlood`](../bench/ic3syn/LearningSwitchFlood.lean) | `i4-learning-switch` | `antisymmetric.always`, `linear.always`, `reflexive.always`, `transitive.always` | **formal** alone | 239 s |
| [`LockServer`](../bench/ic3syn/LockServer.lean) | `i4-lock-server` | `safety.always` | **formal** alone | 5 s |
| [`LockservAutomaton`](../bench/ic3syn/LockservAutomaton.lean) | `ex-lockserv-automaton` | `safety.always` | **formal** alone | 8 s |
| [`MajoritysetLeaderElection`](../bench/ic3syn/MajoritysetLeaderElection.lean) | `ex-majorityset-leader-election` | `safety.always` | **formal** alone | 5 s |
| [`MongoLoglessDynamicRaft`](../bench/ic3syn/MongoLoglessDynamicRaft.lean) | `mldr` | `safety.always` | [an agent](../bench/ic3syn/proofs/MongoLoglessDynamicRaft) | 7 s |
| [`NaiveConsensus`](../bench/ic3syn/NaiveConsensus.lean) | `ex-naive-consensus` | `safety.always` | **formal** alone | 5 s |
| [`PaxosEpr`](../bench/ic3syn/PaxosEpr.lean) | `pyv-paxos-epr` | `safety.always` | [an agent](../bench/ic3syn/proofs/PaxosEpr) | 7 s |
| [`ShardedKvNoLostKeys`](../bench/ic3syn/ShardedKvNoLostKeys.lean) | `pyv-sharded-kv-no-lost-keys` | `safety.always` | **formal** alone | 37 s |
| [`Simple`](../bench/ic3syn/Simple.lean) | `tla-simple` | `correct.always` | **formal** alone | 19 s |
| [`SimpleRegular`](../bench/ic3syn/SimpleRegular.lean) | `tla-simpleregular` | `correct.always` | **formal** alone | 147 s |
| [`ToyConsensus`](../bench/ic3syn/ToyConsensus.lean) | `ex-toy-consensus` | `safety.always` | **formal** alone | 8 s |
| [`ToyConsensusEpr`](../bench/ic3syn/ToyConsensusEpr.lean) | `pyv-toy-consensus-epr` | `safety.always` | **formal** alone | 8 s |
| [`ToyConsensusForall`](../bench/ic3syn/ToyConsensusForall.lean) | `pyv-toy-consensus-forall` | `safety.always` | **formal** alone | 5 s |
| [`TransactionCommit`](../bench/ic3syn/TransactionCommit.lean) | `tla-tcommit` | `safety.always` | **formal** alone | 5 s |
| [`TwoPhase`](../bench/ic3syn/TwoPhase.lean) | `tla-twophase` | `consistent.always` | **formal** alone | 15 s |
| [`TwoPhaseCommit`](../bench/ic3syn/TwoPhaseCommit.lean) | `i4-two-phase-commit` | `aborted_flag.always`, `agreement.always`, `committed_all_yes.always` | **formal** alone | 60 s |
| [`ConsensusEpr`](../tests/fixtures/machines/ConsensusEpr.lean) | `pyv-consensus-epr` | `safety.always` | **formal** alone | 5 s |
| [`ConsensusForall`](../tests/fixtures/machines/ConsensusForall.lean) | `pyv-consensus-forall` | `safety.always` | **formal** alone | 5 s |
| [`Lockserv`](../tests/fixtures/machines/Lockserv.lean) | `pyv-lockserv` | `mutex.always` | **formal** alone | 7 s |
| [`QuorumLeaderElection`](../tests/fixtures/machines/QuorumLeaderElection.lean) | `ex-quorum-leader-election` | `inv.always` | **formal** alone | 5 s |
| [`ShardedKv`](../tests/fixtures/machines/ShardedKv.lean) | `pyv-sharded-kv` | `safety.always` | **formal** alone | 12 s |
| [`SimpleElection`](../tests/fixtures/machines/SimpleElection.lean) | `ex-simple-election` | `safety.always` | **formal** alone | 5 s |

## With a stated measure

Two of the models above, with a measure that an agent wrote in the spec, and for `SzymanskiFlag` with nine invariants. **formal** writes these proofs itself. The numbers at the top of this page leave them out.

| Model | What it is | Properties | Who wrote the proof | Check |
|---|---|---|---|---|
| [`Snapshot`](../bench/held_out/stated/Snapshot.lean) | transactions on a snapshot of a store | `served` | **formal**, from a stated measure | 25 s |
| [`SzymanskiFlag`](../bench/held_out/stated/SzymanskiFlag.lean) | Szymanski's lock with a waiting room | `after.always`, `below.always`, `flags.always`, `follows.always`, `four.always`, `held.always`, `moving.always`, `mutual_exclusion.always`, `noStep.always`, `served`, `shut.always` | **formal**, from a stated measure | 119 s |

## What is not proved

A refuted property is false: **formal** shows a run that breaks it. For an open one, there is neither a proof nor such a run.
The open properties of `Snapshot` and `SzymanskiFlag` are proved when the spec states a measure, as the section above shows.

| Model | Property | Result |
|---|---|---|
| [`Barriers`](../bench/held_out/Barriers.lean) | `one_chamber_is_empty.always` | open |
| [`Boulanger`](../bench/held_out/Boulanger.lean) | `mutual_exclusion.always` | open |
| [`Boulanger`](../bench/held_out/Boulanger.lean) | `served` | refuted |
| [`BurnsLynch`](../bench/held_out/BurnsLynch.lean) | `served` | refuted |
| [`Dijkstra`](../bench/held_out/Dijkstra.lean) | `served` | refuted |
| [`DiningPhilosophers`](../bench/held_out/DiningPhilosophers.lean) | `no_deadlock.always` | open |
| [`LamportOneBit`](../bench/held_out/LamportOneBit.lean) | `served` | refuted |
| [`Snapshot`](../bench/held_out/Snapshot.lean) | `served` | open |
| [`SzymanskiFlag`](../bench/held_out/SzymanskiFlag.lean) | `mutual_exclusion.always` | open |
| [`AlternatingBit`](../bench/protocols/AlternatingBit.lean) | `data_delivery` | open |
| [`SimpleMutex`](../bench/protocols/SimpleMutex.lean) | `preserved` | open |
