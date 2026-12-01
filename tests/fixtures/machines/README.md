# Machines from other tools

Each spec is written for formal from a machine in Veil v4.35.0
(https://github.com/verse-lab/veil, Apache-2.0), with `Nat` for its abstract node and
time types. A row that names no machine in Veil is a machine of formal's own. The text of each model is formal's own. `results.toml` holds what
`formal check` finds on each one, without a proof file.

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

What differs from Veil:

- `DecentralizedLock` writes the total order on time as `<` on `Nat`. It drops the `max` time,
  and the unused `x` of `take`.
- `Ring` starts empty. Nodes join it one by one, each at a free position, until `start`. Veil
  fixes one set of nodes, with any total order and any ring order on it. A node of `Ring` is
  its id, so the order is `≤` on `Nat`. The ring order is the cyclic order of the positions.
  `pending_members`, `distinct`, `leader_member`, `quiet` and `quiet_leader` are formal's own.
- `BuggyCircularBuffer` puts any `Nat`, where Veil picks from {0, 1}, into a buffer
  `Nat → Nat`. `in_range` is formal's own.
- `DieHard` states Veil's `not_solved` as the reachability property `solved`.
- `TwoPhaseCommit` splits Veil's safety clause into three invariants.

The MIT notice of tlaplus/Examples:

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
