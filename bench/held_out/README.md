# Three models chosen before any run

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
