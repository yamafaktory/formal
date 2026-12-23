# Weak and strong fairness

- `Door.lean`: a door that opens and closes. Weak fairness does not get anyone inside, and strong fairness
  does. **formal** proves the second with ranks. `strong_is_enough.lean` proves it with the rules of
  `Formal.Temporal`.
- `Cut.lean`: true properties on a walk that stops before the last action of a state. **formal** must refute
  none of them.
- `Wide.lean`: samples that leave out actions. The weak property gets no answer, and the false invariant
  still gets its native walk.
- `ranks.lean`: takes 10,000 random graphs. Each has a fair loop, or ranks that `Temporal.checked` accepts, and
  never both.
- `loops.lean`: compares `FormalLasso.fairLoop` with brute force on 4,000 small graphs.

The method for strong fairness is from E. Allen Emerson and Chin-Laung Lei, "Modalities for Model Checking:
Branching Time Logic Strikes Back", Science of Computer Programming 8(3), 1987,
https://doi.org/10.1016/0167-6423(87)90036-0. We know of no arXiv version.
