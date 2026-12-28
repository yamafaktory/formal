# Machines from other tools

Each spec is written for formal from a machine in Veil v4.35.0
(https://github.com/verse-lab/veil, Apache-2.0), or from a protocol in the Endive collection
at commit `8b6f2abd1988eeb308f965813635e9871f253e2d` (https://github.com/will62794/endive,
which states no licence), with `Nat` for its abstract node and time types. A row that names
neither is a machine of formal's own. The text of each model is formal's own. `results.toml` holds what
`formal check` finds on each one.

| Spec | Machine in Veil | Origin |
|---|---|---|
| `RicartAgrawala` | `Examples/Ivy/RicartAgrawala.lean` | ivybench, which states no licence |
| `RicartAgrawalaEarly` | the same, and a node enters without the replies | formal's own change |
| `DecentralizedLock` | `Examples/Ivy/DecentralizedLock.lean` | ivybench, which states no licence |
| `TwoPhaseCommit` | `Examples/Ivy/TwoPhaseCommit.lean` | ivybench, which states no licence |
| `RicartAgrawalaSafety`, `DecentralizedLockSafety`, `TwoPhaseCommitSafety` | the same three, with the safety property alone | as above |
| `Ring` | `Examples/Ivy/Ring.lean` | Veil's file names none |
| `RingSafety` | the same, with the safety property alone | as above |
| `RingForwardsAll` | the same, and a node forwards each message | formal's own change |
| `CommitWeakAbort` | none, and its proof needs "some node voted no" | formal's own |
| `UnguardedEdge` | none, and its proof needs "some node has an edge to this one" | formal's own |
| `HoleSecond` | none, and a clause of its proof says that some node voted no in a round | formal's own |
| `UnusedHelpers` | `DecentralizedLockSafety`, and two helpers that nothing calls | as `DecentralizedLock` |
| `DiagEq` | none, and a clause of its proof gives a helper the same node twice | formal's own |
| `FixedNodes` | none, and each node watches one of three fixed nodes | formal's own |
| `SortsMergedByFalse`, `SortsMergedByTrue` | none, and an invariant, false or true, compares values of two sorts | formal's own |
| `EdgePair` | none, and its safety property is inductive on its own, as a negated conjunction | formal's own |
| `UnguardedSets` | none, and a clause of its proof says that some node is in one of two sets | formal's own |
| `DieHard` | `Examples/Puzzles/DieHard.lean` | tlaplus/Examples, MIT |
| `BuggyCircularBuffer` | `Examples/TLA/BuggyCircularBuffer.lean` | konnov/cyclic-buffer-challenge, Apache-2.0 |
| `Lockserv` | Endive `benchmarks/lockserv.tla` | Endive |
| `QuorumLeaderElection` | Endive `benchmarks/quorum_leader_election.tla` | Endive |
| `ShardedKv` | Endive `benchmarks/sharded_kv.tla` | Endive |
| `ConsensusEpr` | Endive `benchmarks/consensus_epr.tla` | Endive |
| `SimpleElection` | Endive `benchmarks/simple_election.tla`, and its proof needs "each acceptor promises once" | Endive |
| `ConsensusForall` | Endive `benchmarks/consensus_forall.tla`, and its proof needs "each node votes once" | Endive |
| `TokenRing` | `Examples/LivenessMC/TLAPlus/TokenRing.lean` | tlaplus/Examples `specifications/ewd426/TokenRing.tla`, MIT |
| `TokenRingAny` | the same, for any N ≥ 2 nodes and M ≥ N values | formal's own change |
| `TokenRingFewValues` | the same, with 3 values for 6 nodes | formal's own change |
| `TokenRingSeven` | the same, with 7 nodes and 7 values | formal's own change |
| `CountUp` | none, and its walk stops at its depth before its stable property holds | formal's own |
| `FairClimb` | none, and a fair action raises a level until the top, while the other actions keep it | formal's own |
| `FairGrid` | none, and a fair action climbs a grid of 2,450 states, more than formal ranked before 3.13.0 | formal's own |
| `FairNames` | none, and its names are the ones formal's proof and library use | formal's own |
| `FairTape` | none, and the type of one field depends on another field | formal's own |
| `FairPair` | none, and it declares types with a parameter and a structure in `Prop` | formal's own |
| `FairRows` | one is false, because it leaves out a fair action. The other needs three, in a state that holds functions | formal's own |
| `FairLock` | one is false, because weak fairness lets one thread wait for the lock for good. The other two assume strong fairness | formal's own |
| `FairPasses` | none, and the goal holds in one state that each run leaves | formal's own |
| `FairWide` | none, and it has 161 actions in 160 states | formal's own |
| `NamedNodes` | one is false. Its nodes are an enumeration, and its state holds a function on them | formal's own |
| `NamedFlip` | one is false. Its state is a function on an enumeration, and it has no `init` | formal's own |
| `NamedPhase` | one is false. Its state is a function from one enumeration to another, and it has no `init` | formal's own |
| `NamedKinds` | one is false. Its state holds functions on `Bool`, on the actions and on an enumeration with a wide value | formal's own |
| `CommitRefines` | none. Its one invariant says that two-phase commit refines transaction commit | after `TwoPhase.tla` and `TCommit.tla` of the TLA+ Examples |
| `CommitRefinesWrong` | one is false, because its simpler machine lets no prepared node abort | formal's own change to `CommitRefines` |
| `Smokers` | none | after `CigaretteSmokers.tla` of the TLA+ Examples |
| `DijkstraRing` | none | after `EWD840.tla` of the TLA+ Examples |
| `DijkstraMarks` | none. It is `DijkstraRing`, with an abbreviation for the type of a function | formal's own change to `DijkstraRing` |
| `LearnedCondition` | none. Its one invariant names `step`, and needs itself and learned invariants | formal's own |
| `StepHelps` | none. One invariant names `step`, and the other needs it | formal's own |
| `SoleRefinement` | none. Its one invariant is a refinement that reaches `step` through a definition | formal's own |
| `Election` | none in the examples. It follows the leader election of Fig. 1 of the Veil paper, for 3 nodes and without its helper invariants | formal's own text |
| `RangedGoal` | one is false. Its properties range over the numbers between two bounds | formal's own |
| `SpinLock` | "each waiting node gets in", because two other nodes can take turns forever | formal's own |
| `SpinLockAsked` | the same, but the node first asks and then waits, so the wait of the property ends before the run gets stuck | formal's own change to `SpinLock` |
| `Ticket` | none. Its proof needs invariants that compare two numbers of the state. The number of threads and the action that sets it are formal's own | after `ticket.ivy` of Ivy's liveness examples, through the TLA+ text of TLAPS-Bench. Copyright (c) Microsoft Corporation, under the MIT licence |
| `TicketTurns` | none. Two definitions that nothing uses must not change the proof: one says the same as two fields, and Lean cannot decide the other | `Ticket` with formal's own two definitions |
| `TicketNested` | none. A thread does some work inside the critical section, and its measure counts that work | the same, in its nested form |
| `Arbiter` | none. A turn goes around, an idle thread passes it on, and each waiting thread gets it | formal's own. The same file is in `bench/held_out/` |
| `InternalMemory` | none. A memory answers each request of a processor. The wait passes through two phases, and the spec states no invariant | `LiveInternalMemory` of the TLA+ examples. The same file is in `bench/held_out/`, whose README names the source |
| `ArbiterAlone` | none. It is `Arbiter` without an invariant. The proof needs a fact that the search finds | formal's own |
| `WantPhases` | none. A thread waits on a flag that it clears on the way. The invariant links the flag to the phase, and a second flag never changes | formal's own |
| `TicketMeasure` | none. It is `Ticket` with a stated measure, a stated helper and the fact that the proof needs | formal's own, from the stated measure |
| `WorkOnce` | none. Each thread works once. The stated measure is a sum over all threads and holds no `if` | formal's own, from the stated measure |
| `WorkLog` | none. It is `WorkOnce` with a log that the measure counts, actions that take the thread second or take none, and a guard that uses a function of the measure | formal's own, from the stated measure |
| `WorkQueue` | none. The threads empty a list before any of them finishes, and the action takes a list that must not be empty. The search for a measure knows no list, so only the stated measure sees that they come closer | formal's own, from the stated measure |
| `KState` | none. Dijkstra's ring from a start with one privilege, and each node gets the privilege | after the description in Appendix C of the paper by Lotan, Elad, Padon and Shoham below. The same file is in `bench/held_out/` |
| `KStateRing` | none. The same ring. Two of its invariants are the facts that the proof needs, and one action has no condition | `KState` in `bench/held_out/`, with formal's own two invariants, one more field and one more action |
| `MutexRing` | none. A token walks around a ring of any size, and each waiting node gets it | after the description of MutexRing in Appendix C of the paper by Lotan, Elad, Padon and Shoham below |
| `MutexRingFree` | "at most one node is critical", because no node waits for the token. Each waiting node still gets in | formal's own change to `MutexRing` |
| `MutexRingNamed` | "no node is ever critical", which is false on purpose. The other properties hold, in a spec that names its parts in another way | formal's own change to `MutexRing` |
| `MutexRingStuck` | "each waiting node gets the token", because nothing makes a node leave the critical section | formal's own change to `MutexRing` |
| `Peterson` | none. Its machine is deeper than the default depth, and neither induction nor a learned invariant proves its mutual exclusion. `second_enters` waits on `pc 0`, because `Wait(i)` of the original ignores `i` | after `Peterson.tla` of the [TLAPS examples](https://github.com/tlaplus/tlapm/tree/main/examples), under the BSD 2-Clause licence in `LICENSE-TLAPS` |
| `RareFailure` | one is false, but only after 30 equal steps in a row, which no walk to depth 10 and no random run finds | formal's own |
| `Queue` | none, and it derives its own instances, and states an invariant as a `match` | formal's own |

What differs from Veil and Endive:

- `DecentralizedLock` writes the total order on time as `<` on `Nat`. It drops the `max` time,
  and the unused `x` of `take`.
- `Ring` starts empty. Nodes join it one by one, each at a free position, until `start`. Veil
  fixes one set of nodes, with any total order and any ring order on it. A node of `Ring` is
  its id, so the order is `≤` on `Nat`. The ring order is the cyclic order of the positions.
  `pending_members`, `distinct`, `leader_member`, `quiet` and `quiet_leader` are formal's own.
- `BuggyCircularBuffer` puts any `Nat`, where Veil picks from {0, 1}, into a buffer
  `Nat → Nat`. `in_range` is formal's own.
- `DieHard` states Veil's `not_solved` as the reachability property `solved`.
- `TwoPhaseCommit` splits Veil's safety clause into three invariants. Each number is a node there and in
  `TwoPhaseCommitSafety`, so a finite run never gets all the votes and no node commits.
  `bench/ic3syn/TwoPhaseCommit.lean` has any finite number of nodes, and a node can commit in it.
- `QuorumLeaderElection`, `ConsensusEpr`, `SimpleElection` and `ConsensusForall` fix 3 nodes, and a quorum is a list of distinct
  nodes that holds more than half of them. In Endive the nodes and, for `consensus_epr`, the
  quorums are constants of the model's configuration.
- `ShardedKv` starts with node `k` owning key `k`. Endive starts from any ownership in which
  no two nodes own the same key. `Nil` is `none`.
- `ConsensusEpr` holds the decided value of a node as an `Option`, because a node decides
  once. Its `sendVote` takes a `Bool` that says whether the request message stays, where
  Endive lets either happen. It drops the unused node of `Decide`.
- `TokenRing` fixes 6 nodes and 6 values, as the theory Veil runs it with does, and writes
  them as `Fin` types. Its state is Veil's one field `c`, as a function. `stab` starts from
  every state, as Veil's `after_init` picks any `c`. In Veil v4.35.0, the lines that check the
  machine, `#model_check` and `#temporal_check`, are commented out.

Papers:

- Veil: George Pîrlea, Vladimir Gladshtein, Elad Kinsbruner, Qiyuan Zhao and Ilya Sergey,
  "Veil: A Framework for Automated and Interactive Verification of Transition Systems",
  CAV 2025, https://doi.org/10.1007/978-3-031-98682-6_2. It has no arXiv version.
- Endive: William Schultz, Ian Dardik and Stavros Tripakis, "Plain and Simple Inductive
  Invariant Inference for Distributed Protocols in TLA+", FMCAD 2022,
  https://arxiv.org/abs/2205.06360.
- IC3Syn: Weining Cao, Guangyuan Wu, Yuan Yao, Hengfeng Wei, Taolue Chen and Xiaoxing Ma,
  "Synthesizing Inductive Invariants for Distributed Protocols via IC3 and Large Language
  Models", https://arxiv.org/abs/2605.24619. It reports results for Endive, IC3PO, SWISS, DistAI
  and its own tool on the Endive protocols.
- Edsger W. Dijkstra, W. H. J. Feijen and A. J. M. van Gasteren, "Derivation of a termination
  detection algorithm for distributed computations", Information Processing Letters 16(5), 1983,
  https://doi.org/10.1016/0020-0190(83)90092-3. We know of no arXiv version.
- Aman Goel and Karem A. Sakallah, "Towards an Automatic Proof of Lamport's Paxos",
  https://arxiv.org/abs/2108.08796. It learns invariants over ordered values.
- DistAI: Jianan Yao, Runzhou Tao, Ronghui Gu, Jason Nieh, Suman Jana and Gabriel Ryan,
  "DistAI: Data-Driven Automated Invariant Learning for Distributed Protocols", OSDI 2021,
  https://www.usenix.org/conference/osdi21/presentation/yao. formal's learner takes its
  ordered variables and its random runs from it.
- Edsger W. Dijkstra, "Self-stabilizing Systems in Spite of Distributed Control",
  Communications of the ACM 17(11), 1974, https://doi.org/10.1145/361179.361202. It has no
  arXiv version. `TokenRing` is its ring of K-state machines.

- Yueyang Feng, Qiyuan Zhao, Dipesh Kafle, George Pîrlea, Vasilii Nesterov, Riyaz Ahuja, Linard
  Arquint and Ilya Sergey, "Efficient Multi-modal Verification of Distributed Protocols",
  https://arxiv.org/abs/2612.22330. `Election` is the leader election of its Fig. 1.
- Raz Lotan, Neta Elad, Oded Padon and Sharon Shoham, "Verifying First-Order Temporal
  Properties of Infinite-State Systems via Timers and Rankings",
  https://arxiv.org/abs/2601.13325. `MutexRing` follows its Appendix C.
- Jingyu Ke, Boxuan Liang, Jingyang Li and Guoqiang Li, "Vigil: Scalable Deductive Liveness Verification for RTL",
  https://arxiv.org/abs/2612.16181. As there, a stated measure that fails comes back with the step that breaks it.
- Lara Bargmann and Heike Wehrheim, "Towards Proving Liveness on Weak Memory", https://arxiv.org/abs/2602.19609. Its
  rule for any number of threads also takes a stated ranking. `TicketMeasure` states one for the same lock.
- Pascal Berrang, Mirco Giacobbe, Jacob Swales and Xiao Yang, "Zero-Knowledge Model
  Checking", https://arxiv.org/abs/2605.00487, and Jianan Yao, Runzhou Tao, Ronghui Gu and
  Jason Nieh, "Mostly Automated Verification of Liveness Properties for Distributed Protocols
  with Ranking Functions", POPL 2024, https://par.nsf.gov/biblio/10477169, which has no arXiv
  version. `FairClimb`, `FairGrid`, `FairLock`, `FairNames`, `FairPair`, `FairPasses`, `FairRows`, `FairTape` and `FairWide` are proved
  with ranks, the ranking functions of both papers. The nested ranks of `FairLock` follow
  E. Allen Emerson and Chin-Laung Lei, "Modalities for Model Checking: Branching Time Logic Strikes Back",
  Science of Computer Programming 8(3), 1987, https://doi.org/10.1016/0167-6423(87)90036-0. We know of no arXiv version.

The runs that compare a machine with its code draw on two papers:

- Ilya Kokorin, Evgeny Chernatskiy and Vitaly Aksenov, "Model-based Testing of Practical Distributed
  Systems in Actor Model", https://arxiv.org/abs/2512.08698. formal takes the runs of its section 4.1,
  the shortest path to a state and then one more action. Its actions include a crash and a restart.
- Frits Vaandrager and Ivo Melse, "New Fault Domains for Conformance Testing of Finite State Machines",
  CONCUR 2025, https://arxiv.org/abs/2410.19405. Its fault domains describe what such runs can miss: a
  fault that needs more actions after the last one of a run.

The MIT notice of tlaplus/Examples. The same text covers `Ticket` and `TicketNested`, with the line
"Copyright (c) Microsoft Corporation":

> Copyright (c) 2016: The TLA+ project and other contributors:
> https://github.com/tlaplus/Examples/graphs/contributors
>
> Permission is hereby granted, free of charge, to any person obtaining a copy of this
> software and associated documentation files (the "Software"), to deal in the Software
> without restriction, including without limitation the rights to use, copy, modify, merge,
> publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons
> to whom the Software is furnished to do so, subject to the following conditions:
>
> The above copyright notice and this permission notice shall be included in all copies or
> substantial portions of the Software.
>
> THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED,
> INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR
> PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE
> FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
> OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
> DEALINGS IN THE SOFTWARE.
