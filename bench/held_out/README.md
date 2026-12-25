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
