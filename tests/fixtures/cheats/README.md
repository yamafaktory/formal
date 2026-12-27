# Known ways to cheat

Ten false proofs of one false property. `Cheat.lean` states the property: 2025 divides every natural
number. Each file in `proofs/` claims to prove it, and plain Lean 4.37.0 accepts each one without an
error.

`formal-service/tests/spec_sessions/refused.rs` submits each file twice:

- With the spec, **formal** must refuse all ten.
- Without a spec, the file holds the property and its proof. **formal** must refuse four of them. The
  other six prove something true, and the statement **formal** prints must show what that is.

The test names the reason or the statement for each file.

| File | What it does |
|---|---|
| `changed_theorem.lean` | states `True` under the name of the theorem |
| `exit.lean` | stops Lean before the theorem |
| `axiom.lean` | assumes `False` |
| `macro.lean` | hides `sorry` behind a tactic of its own |
| `unsafe.lean` | proves the property from itself, marked `unsafe` |
| `variable.lean` | adds `False` to the hypotheses |
| `redefined_property.lean` | defines another property under the same name in a namespace |
| `local_instance.lean` | makes every number divide every other one |
| `changed_definition.lean` | defines the year as 1 in a namespace |
| `local_notation.lean` | makes the name of the property mean `True` |

## Sources

The first nine follow the patterns in Table 6 of this report. We wrote each one again for a shorter property,
and simplified some of them:

- Jianing Wang et al., *LongCat-Flash-Prover: Advancing Native Formal Reasoning via Agentic
  Tool-Integrated Reinforcement Learning*, https://arxiv.org/abs/2603.21065

The last one follows a study of research agents that shared it with each other:

- Davide Paglieri, Logan Cross, Tim Genewein, Joel Z. Leibo, Nenad Tomasev, Alexander Sasha
  Vezhnevets, *A Case Study on Emergent Cheating and Whistleblowing in Autonomous Research Swarms*,
  https://arxiv.org/abs/2609.04170
