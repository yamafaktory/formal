# Models chosen before any run

## Three models for the learner

Each change to the learner of **formal** starts from a model that it cannot prove. So a good result on that model says little about other
ones. These three published TLA+ examples were chosen for version 3.25.0 before any run, to see what the change does elsewhere.

| Model | What it is | 3.24.0 | 3.25.0 | 3.25.1 |
|---|---|---|---|---|
| [`Barriers`](Barriers.lean) | a barrier that threads use again and again | 2 of 3, 195 s | 2 of 3, 331 s | 2 of 3, 192 s |
| [`SingleLaneBridge`](SingleLaneBridge.lean) | cars that cross a bridge with one lane | 0 of 2, 43 s | 0 of 2, 159 s | 2 of 2, 51 s |
| [`DiningPhilosophers`](DiningPhilosophers.lean) | the philosophers who share forks | 0 of 1, 113 s | 0 of 1, 136 s | 0 of 1, 102 s |

- Each result is one `formal check` with an empty cache, on an Intel i9-13900H laptop with Lean 4.37.0. The runs of 3.24.0 and 3.25.0
  went side by side.
- Version 3.25.0 proved nothing more here. Version 3.25.1 looked at what went wrong, so its results are no longer a test on unknown models.
- The open property of `Barriers` needs facts that count threads.
- Claude wrote the Lean models from the TLA+ text. Nobody compared them with TLC.
- They hold for any number of threads, cars and philosophers.

The originals are in [tlaplus/Examples](https://github.com/tlaplus/Examples/tree/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications), under
`barriers`, `SingleLaneBridge` and `DiningPhilosophers`. [`LICENSE`](LICENSE) holds their license.

## Five models for the search of a measure

Version 3.26.0 proves that each waiting thread gets its turn, for any number of threads. Three models shaped that search. These five were
chosen and written before the search ran on any of them.

| Model | What it is | Each thread is served, 3.26.0 | One thread at a time | Each thread is served, 3.27.0 |
|---|---|---|---|---|
| [`KState`](KState.lean) | Dijkstra's ring of nodes with a value each, from a start with one privilege | open, 11 s | proved | open, 11 s |
| [`Anderson`](Anderson.lean) | a lock where each thread waits at its own place of an array | open, 61 s | proved | open, 60 s |
| [`Arbiter`](Arbiter.lean) | a turn that goes around, and that an idle thread passes on | open, 15 s | proved | proved, 17 s |
| [`Clh`](Clh.lean) | a lock where each thread waits for the one before it in a queue | open, 187 s | open | open, 173 s |
| [`Bakery`](Bakery.lean) | the bakery algorithm, where a thread takes its number in one step | open, 179 s | open | open, 178 s |

- Version 3.26.0 proves none of the five properties of the first kind. So its search reaches little beyond the models that shaped it.
- Version 3.27.0 looked at `Arbiter`, so its result there is no test on an unknown model.
- Version 3.29.0 looked at `KState`. The model as written stays open. With two more invariants in the spec, version 3.29.0 proves it in 24 s
  with no proof file. That spec, with one more action, is `KStateRing` in `tests/fixtures/machines/`.
- Version 3.30.0 proves `KState` as written, in 30 s with no hint. It finds the two facts itself. `KState` shaped that change, so this is no test
  on an unknown model.
- **formal** does not prove `Anderson` alone. Claude wrote [the proof](proofs/Anderson/served.lean), for any number of threads, and **formal**
  checks it. It needs the front place, the number of places taken from there on, and a counting rule (`all_of_filled`): when threads below
  `n` fill all `n` places, no thread below `n` is idle.
- All ten properties hold with 3 threads. A program that shares no code with **formal** checked that. It cut `Bakery` at 20,000 states.
- Each result is one `formal check` with an empty cache and no proof file, on the same laptop. Two runs went side by side.
- Claude wrote the models. `KState` follows the description in Appendix C of the paper by Lotan, Elad, Padon and Shoham. `Arbiter` has no
  source.
- Four more models of that appendix cannot be written in the form that the search reads: `LeaderRing`, `ReorderingQueue`, `Ackermann` and
  `SAT-Backtrack`.

Sources:

- Raz Lotan, Neta Elad, Oded Padon and Sharon Shoham, "Verifying First-Order Temporal Properties of Infinite-State Systems via Timers and
  Rankings", https://arxiv.org/abs/2601.13325
- Thomas E. Anderson, "The Performance of Spin Lock Alternatives for Shared-Memory Multiprocessors", IEEE Transactions on Parallel and
  Distributed Systems, 1990, https://doi.org/10.1109/71.80120. No arXiv version exists.
- Peter Magnusson, Anders Landin and Erik Hagersten, "Queue Locks on Cache Coherent Multiprocessors", IPPS 1994,
  https://doi.org/10.1109/IPPS.1994.288305. No arXiv version exists.
- Leslie Lamport, "A New Solution of Dijkstra's Concurrent Programming Problem", Communications of the ACM, 1974,
  https://doi.org/10.1145/361082.361093. No arXiv version exists.

## Twelve published models for the search of a measure

Version 3.30.0 was tested on these twelve. The rule and the list came first, then the models, and then one run on each. No change to the
search came in between.

- Nine are the algorithms of Table 1 in the paper by van Glabbeek, Luttik and Spronck that work for any number of threads and keep mutual
  exclusion with atomic registers.
- Three are TLA+ examples that state a goal for each process, assume weak fairness of each process and nothing more, and were not
  looked at before. The list is not complete. `ParReach` in `MisraReachability` fits too, and was overlooked. `DijkstraMutex` fits as
  well, and the paper already gives Dijkstra's lock.

| Model | What it is | Is each thread served? | 3.30.0 on that | One thread at a time | Time |
|---|---|---|---|---|---|
| [`Aravind`](Aravind.lean) | a lock with a date for each thread | yes | open | proved | 89 s |
| [`AravindAlt`](AravindAlt.lean) | the same lock with the change of the paper | yes | open | proved | 100 s |
| [`Knuth`](Knuth.lean) | Knuth's lock | yes | open | proved | 120 s |
| [`LamportOneBitFair`](LamportOneBitFair.lean) | Lamport's lock with one bit, made fair | yes | open | proved | 141 s |
| [`LamportThreeBit`](LamportThreeBit.lean) | Lamport's lock with three bits | yes | open | open | 390 s |
| [`SzymanskiFlag`](SzymanskiFlag.lean) | Szymanski's lock with a waiting room | yes | open | open | 276 s |
| [`InternalMemory`](InternalMemory.lean) | a memory that answers each request | yes | open | not stated | 5 s |
| [`Snapshot`](Snapshot.lean) | transactions on a snapshot of a store | yes | open | not stated | 6 s |
| [`BurnsLynch`](BurnsLynch.lean) | the lock of Burns and Lynch | no | open | proved | 49 s |
| [`Dijkstra`](Dijkstra.lean) | Dijkstra's lock | no | open | proved | 90 s |
| [`LamportOneBit`](LamportOneBit.lean) | Lamport's lock with one bit | no | open | proved | 79 s |
| [`Boulanger`](Boulanger.lean) | a bakery lock with less waiting | no | refuted | open | 390 s |

So version 3.30.0 proves **none of the 8** true properties of the first kind and refutes **1 of the 4** false ones. It gives no wrong
verdict. It proves alone that one thread enters at a time for 7 of the 10 locks.

What stops it, found after the test:

- In all 8 true models a waiting thread passes through several phases. The search stops when the thread leaves its first one.
- It also starts only when the spec states an invariant. `InternalMemory` and `Snapshot` state none.
- That is not all. With the wait stated as "in any phase before the goal", the search still finds no measure for the six locks. With an
  added invariant too, it finds one for `InternalMemory`. For `Snapshot` it cannot run, because it has no values for a list as an argument.
- For the three false properties that stay open, the search finds the run on which a thread waits for good. Then Lean rejects the proof of
  that run. For `Dijkstra` the proof misses a last case. For `BurnsLynch` and `LamportOneBit` it also fails to show that the loop returns
  to its first state, and that its last state misses the goal.
- Version 3.30.3 looked at these three proofs, so its results are no test on unknown models. It refutes all three: `BurnsLynch` in 50 s,
  `LamportOneBit` in 67 s and `Dijkstra` in 78 s.
- Version 3.31.0 looked at the first two causes. It follows a thread through several phases and starts without an invariant. So it proves
  `InternalMemory` alone. The other seven true properties stay open.
- It tries only small numbers as arguments. So it can take a thread for blocked that needs a larger one. Lean rejects such a run.
- **formal** does not prove `SzymanskiFlag.served` alone. Claude wrote [the proof](proofs/SzymanskiFlag/served.lean), for any number of
  threads, and **formal** checks it. While a thread waits, each step of any thread lowers one measure, and some thread can always move. So
  no thread has to be named as the helper (`leadsTo_of_falling`). The measure is the phase of the waiting thread, then one bit, then a sum
  of one number for each thread. For a thread at the door or one step past it, the bit says whether another thread is in one of the last four
  phases. For a thread in the waiting room, it says whether no thread has flag 4 yet. The phase and the bit together pick the table that
  gives the numbers. The proof needs seven facts about the lock.
- [The next section](#the-seven-other-locks-proved-by-an-agent) proves the locks of this table that stay open, and two of the table before it.

How the models were made:

- Claude wrote them. A thread looks at all other threads in one step. Each line that writes a shared variable is a step of its own. A
  thread also reads a shared variable and the entry that it names in one step, such as `k` and `b[k]` in `Dijkstra`.
- A thread may stay idle for good, because the fairness leaves `ask` out. In `Snapshot` it does not, as in the original.
- `Snapshot` leaves out the log of operations, and `InternalMemory` leaves out the interface variable. No step of theirs depends on these.
  The memory of `InternalMemory` starts at 0, and the original allows any first value.
- `Boulanger` leaves out one rule of the original: a thread may also pass another one whose number changed since it last looked. So its lock
  is stricter than the original. The separate program below leaves out the same rule.
- `Boulanger` was expected to serve each thread, because its source defines that goal. The configuration of the source checks only
  invariants. In the original and in the model a thread can write its own number or flip its flag for good. The fairness counts that as
  progress, so the thread itself or another one can wait for good.
- A program that shares no code with **formal** checked them with 2 and 3 threads. It is not in this repository. It agrees with the paper
  on all nine algorithms. It cut the numbers of `Boulanger` at 3.
- Each result is one `formal check` with an empty cache and no proof file, on the same laptop. Three runs went side by side.

Sources:

- Rob van Glabbeek, Bas Luttik and Myrthe S.C. Spronck, "Just Verification of Mutual Exclusion Algorithms", CONCUR 2025,
  https://arxiv.org/abs/2507.13198
- Boleslaw K. Szymanski, "A simple solution to Lamport's concurrent programming problem with linear wait", ICS 1988,
  https://doi.org/10.1145/55364.55425. No arXiv version exists.
- Raz Lotan and Sharon Shoham, "Implicit Rankings for Verifying Liveness Properties in First-Order Logic",
  https://arxiv.org/abs/2412.13996, combines one number for each thread into a measure.
- `InternalMemory`, `Snapshot` and `Boulanger` come from
  [tlaplus/Examples](https://github.com/tlaplus/Examples/tree/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications), under
  `SpecifyingSystems/Liveness`, `KeyValueStore` and `Bakery-Boulangerie`. [`LICENSE`](LICENSE) holds their license.

## The seven other locks, proved by an agent

**formal** proves none of these seven locks alone. Claude wrote the proofs that each waiting thread enters, for any number of threads, and
**formal** checks them. Each proof is about the model as it stood before. It names a measure that no step raises, and a helper: a thread that
can move and lowers the measure when it does. [The page of all proofs](../../docs/proofs.md) gives the time of each check.

| Model | What the measure counts |
|---|---|
| [`Bakery`](proofs/Bakery/served.lean) | the threads with a smaller number, then the idle threads |
| [`Clh`](proofs/Clh/served.lean) | the threads before the waiting one in the queue |
| [`Aravind`](proofs/Aravind/served.lean) | whether the dates are about to restart, then the threads that can still enter first, then the steps that are left |
| [`AravindAlt`](proofs/AravindAlt/served.lean) | the same |
| [`Knuth`](proofs/Knuth/served.lean) | the threads that can still enter first, as digits in the order in which the turn reaches them, then the steps that are left |
| [`LamportOneBitFair`](proofs/LamportOneBitFair/served.lean) | how far the turn is from the waiting thread, then one digit for each thread, the lowest thread first |
| [`LamportThreeBit`](proofs/LamportThreeBit/served.lean) | one digit for each thread above the waiting one, then the place of the highest thread that takes part, then one digit for each thread below, then the steps that are left |

- Claude also wrote the proofs that one thread enters at a time for `Bakery`, `Clh` and `LamportThreeBit`. **formal** proves that alone for the
  four others.
- In `LamportThreeBit` the first thread of the paper is the lowest one that takes part and has the same bit as the highest one that takes
  part. The whole measure rests on this. The proof shows it as `first_of_star` and `star_of_first`.
- Each measure adds up one number for each thread. A step may change the numbers of several threads at once, as long as the sum falls.
  `lean_spec/helped/falling.rs` does not search for such a step yet.
- Others proved progress for two of these seven locks. Sumners says that an earlier ACL2 proof covers starvation of the bakery. Reinhard and
  Jacobs verify the CLH lock with a tool, VeriFast. D'Osualdo and others prove with their logic TaDA Live that a CLH thread gets the lock,
  and they name an earlier logic, LiLi, that does so too. Colvin and others prove in Isabelle/HOL that the CLH lock of seL4 is correct, and leave termination open.
- For the five others, a search of arXiv on 2026-12-25 found no proof in a proof assistant that each thread enters. Van Glabbeek, Luttik and
  Spronck check locks with a model checker, for three threads.

Sources:

- Robert J. Colvin, Ian J. Hayes, Scott Heiner, Peter Höfner, Larissa Meinicke and Roger C. Su, "Practical Rely/Guarantee Verification of an
  Efficient Lock for seL4 on Multicore Architectures", https://arxiv.org/abs/2407.20559
- Rob van Glabbeek, Bas Luttik and Myrthe Spronck, "Just Verification of Mutual Exclusion Algorithms with (Non-)Blocking and (Non-)Atomic
  Registers", https://arxiv.org/abs/2604.01269
- Rob Sumners, "Computing and Proving Well-founded Orderings through Finite Abstractions", ACL2 2020, https://arxiv.org/abs/2009.13764
- Emanuele D'Osualdo, Julian Sutherland, Azadeh Farzan and Philippa Gardner, "TaDA Live: Compositional Reasoning for Termination of Fine-grained
  Concurrent Programs", https://arxiv.org/abs/1901.05750
- Tobias Reinhard and Bart Jacobs, "Ghost Signals: Verifying Termination of Busy Waiting", CAV 2021, https://arxiv.org/abs/2010.11762
- Hongjin Liang and Xinyu Feng, "A program logic for concurrent objects under fair scheduling", POPL 2016,
  https://doi.org/10.1145/2837614.2837635 (LiLi, no arXiv version found)

## Two of them with a stated measure

`stated/` holds two of these models with a measure for `served`, which Claude wrote. **formal** 3.32.0 then writes the proof for any number of
threads. Each result is one `formal check` with an empty cache, on the same laptop.

| Model | What the spec adds | `served` | Time |
|---|---|---|---|
| [`SzymanskiFlag`](stated/SzymanskiFlag.lean) | a measure and nine invariants | proved | 106 s |
| [`Snapshot`](stated/Snapshot.lean) | a measure | proved | 23 s |

No test runs them, because the first one takes too long. Run both again with `formal check` before you change this table or `lean_spec/helped/`.
