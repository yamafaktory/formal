# Results

This page reports what **formal** proved on published protocols, and compares it with other tools.

## Specifications of TLAPS-Bench

[TLAPS-Bench](https://github.com/specular-org/TLAPS-Bench) collects TLA+ specifications with the
theorems they must satisfy. We chose ten of the smaller ones before any run, and wrote Lean models of
them. Each model reaches as many states as TLC finds at each depth of the same small instance.

- **formal** alone proves 11 of the 24 properties. One of them says that two-phase commit refines
  transaction commit. Another is termination detection on a ring, for which **formal** finds
  Dijkstra's invariant.
- An agent that uses **formal** proved the other 13, in one run for each model. The five runs took 158
  to 442 s each, and $2.41 together.
- We changed the learner after we saw what it missed on these models.
- The ten include Lamport's distributed lock, a cache coherence protocol and two Byzantine consensus
  protocols. The proofs hold for any number of nodes.

These ten do not compare **formal** with InVeil, which reports results on the whole benchmark.

Four larger specifications can be set side by side: the full Raft of etcd, with eight safety properties,
that of HashiCorp, with six, the TLB shootdown of Ivy, with one safety and one liveness property, and the
hash table of TLC, with five safety properties. Alone, **formal** proves none of them. An agent with **formal** proved
all of them. The InVeil rows come from [its paper](https://arxiv.org/abs/2612.22330).

| | Agent time | Cost | Main model |
|---|---|---|---|
| etcd's Raft, **formal**, two runs | 41 min and 27 min | $7.43 and $5.44 | Claude Opus 5.6 |
| etcd's Raft, InVeil | 2 h 10 min | $21.48 | Claude Opus 5.5 |
| HashiCorp's Raft, **formal**, one run | 27 min | $6.03 | Claude Opus 5.6 |
| HashiCorp's Raft, InVeil | 2 h 32 min | $42.38 | Claude Opus 5.5 |
| Ivy's TLB shootdown, **formal**, one run | 26 min | $5.60 | Claude Opus 5.6 |
| Ivy's TLB shootdown, InVeil | 1 h 10 min | $19.52 | Claude Opus 5.5 |
| TLC's hash table, **formal**, one run | 22 min | $4.81 | Claude Opus 5.6 |
| TLC's hash table, InVeil | 1 h 21 min | $17.38 | Claude Opus 5.5 |

The language models and the machines differ, and InVeil's agent had helper agents. So these numbers do
not say how much of the gap comes from the tools.
[The report](../../bench/protocols/README.md) gives each result, what the results do not say, and the
commands.

- Qian Cheng et al., "TLAPS-Bench: Formally Proving Correctness of Real-World System Specifications
  with TLA+ Proof System", https://arxiv.org/abs/2611.02849.

## The 29 protocols of IC3Syn

[IC3Syn](https://arxiv.org/abs/2605.24619) finds the inductive invariants of a protocol with a language
model. Table 1 of its paper covers 29 distributed protocols. We wrote Lean models of them, and **all 29 are proved**.
**formal** proves **27 of the 29** alone, without an agent. An agent wrote the proofs of `PaxosEpr` and
`MongoLoglessDynamicRaft`, and **formal** checks them. [The table](../../bench/ic3syn/README.md) gives the time for each protocol.

- Weining Cao, Guangyuan Wu, Yuan Yao, Hengfeng Wei, Taolue Chen and Xiaoxing Ma, "Synthesizing Inductive
  Invariants for Distributed Protocols via IC3 and Large Language Models", https://arxiv.org/abs/2605.24619.

## Locks that serve each waiting thread

A lock can keep its threads apart and still let one of them wait forever. For nine published locks, the models in
[`bench/held_out`](../../bench/held_out/README.md) state that each waiting thread enters, for any number of threads: Lamport's bakery, his lock with
three bits, his lock with one bit made fair, Knuth's, Szymanski's, Anderson's, the CLH lock and two of Aravind. An agent wrote these
nine proofs, and **formal** checks them. It finds none of them alone. For Szymanski's lock it writes the proof itself when the spec states a measure.

[The proofs that formal checks](../proofs.md) lists each proof of these models, of TLAPS-Bench and of IC3Syn. It says who wrote it and how long the check takes.

## Protocols from other tools

`tests/fixtures/machines/` holds eleven protocols that other tools also check. Six come
from Veil, four from the Endive collection, and TokenRing from Veil's liveness examples.
**formal** proves every property of each one with its own tactics, except TokenRing. An agent
wrote the TokenRing proof, and **formal** checks it. One property of BuggyCircularBuffer is false and comes back refuted. Each time is the median of three
runs of `formal check` with an empty cache, on **formal** 3.24.0 and Lean 4.37.0, on an Intel i9-13900H laptop with 14 cores,
20 threads and 64 GB of memory.

| Protocol | Source | **formal** | Time | Other tools, as published |
|---|---|---|---|---|
| RicartAgrawala | Veil, ivybench | 3 of 3 proved | 3 s | Veil 0.41 s, Ivy 0.18 s |
| DecentralizedLock | Veil, ivybench | 4 of 4 proved | 7 s | Veil 0.80 s, Ivy 1.28 s |
| TwoPhaseCommit | Veil, ivybench | 11 of 11 proved | 5 s | Veil 2.55 s, Ivy 0.21 s |
| Ring | Veil, as a ring that nodes join | 9 of 9 proved | 13 s | Veil 0.67 s, Ivy 1.29 s |
| DieHard | Veil, tlaplus | 2 of 2 proved | 9 s | none |
| BuggyCircularBuffer | Veil, Konnov | 1 proved, 1 refuted | 3 s | none |
| Lockserv | Endive `pyv-lockserv` | 1 of 1 proved | 7 s | Endive 14 s, IC3PO 2 s, SWISS timeout, DistAI 1 s, IC3Syn 90 s |
| QuorumLeaderElection | Endive `ex-quorum-leader-election` | 1 of 1 proved, 3 nodes | 3 s | Endive 6 s, IC3PO 1 s, SWISS 32 s, DistAI 1 s, IC3Syn 41 s |
| ShardedKv | Endive `pyv-sharded-kv` | 1 of 1 proved | 13 s | Endive 132 s, IC3PO 1 s, SWISS timeout, DistAI 1 s, IC3Syn 117 s |
| ConsensusEpr | Endive `pyv-consensus-epr` | 1 of 1 proved, 3 nodes | 4 s | Endive 207 s, IC3PO 68 s, SWISS 26 s, DistAI error, IC3Syn 122 s |
| TokenRing | Veil, tlaplus | 1 of 1 proved, any ring, the agent's proof | 9 s | none |

The last column compares unlike measurements:

- The other times come from other machines. The Veil paper ran on an Apple M4, and the
  IC3Syn paper on an Apple M4 Pro.
- The Veil and Ivy times are from Fig. 5 of the Veil paper of 2025, and Veil changed since. Veil
  and Ivy check the invariants that a person added to each file. **formal** proves the same
  properties, and those invariants are among them. **formal**'s Ring starts empty and adds five
  properties of its own.
- The Endive, IC3PO, SWISS, DistAI and IC3Syn times are from Table 1 of the IC3Syn paper.
  Each of those tools infers an inductive invariant on a small instance, and the paper
  then proves it for any number of nodes. **formal** fixes 3 nodes in QuorumLeaderElection and
  ConsensusEpr, and proves Lockserv and ShardedKv for any number.
- No paper reports a time for DieHard, BuggyCircularBuffer or TokenRing.
- An agent wrote the TokenRing proof, in `TokenRingAny`, for any ring of N ≥ 2 nodes and
  M ≥ N values. `formal check` verifies it. Without that proof, **formal** leaves the property
  open. Its walk also visits all 46,656 states of the ring
  of 6 nodes in 5 s, and all 823,543 states of the ring of 7 in 12 s. That walk runs as a
  native program.

The times measure different work, so a longer time does not mean a slower check of the
same thing:

- **Lean's kernel checks every proof.** Veil sends each verification condition to an SMT
  solver, cvc5 or Z3, and accepts the goal when the solver succeeds. Its proof
  reconstruction is off by default (footnote 1 of the Veil paper), so the solver's answer is
  trusted. Ivy also trusts Z3. **formal** trusts no solver: a bug in a solver cannot give a
  wrong `✓`.
- **One run does more than prove.** Each **formal** time covers the whole run of
  `formal check` with an empty cache: Lean reads the spec, the walk explores the reachable
  states, compiled first when the spec allows it, Plausible searches for counterexamples, and the induction
  tests run before any proof. A second run reuses each cached answer.
- **Ring is a larger model.** In **formal**'s Ring, nodes join a ring that starts empty, and
  the spec adds five properties of its own. The 13 s and the 0.67 s therefore measure
  different models.
- **Where every tool infers invariants, the results are mixed.** Endive, IC3PO, SWISS,
  DistAI and IC3Syn infer an invariant, as **formal** does. On ConsensusEpr, **formal** takes
  4 s, and the others take 26 to 207 s or fail. On Lockserv, ShardedKv and QuorumLeaderElection,
  it is faster than Endive and IC3Syn. IC3PO and DistAI are faster on Lockserv, ShardedKv and
  QuorumLeaderElection. It calls no language model, and IC3Syn does. **formal** fixes 3 nodes
  in ConsensusEpr and QuorumLeaderElection.

We have not measured how a **formal** run splits its time across these steps.

`tests/fixtures/machines/README.md` says how each model differs from its source.

Papers:

- George Pîrlea, Vladimir Gladshtein, Elad Kinsbruner, Qiyuan Zhao and Ilya Sergey, "Veil: A
  Framework for Automated and Interactive Verification of Transition Systems", CAV 2025,
  https://doi.org/10.1007/978-3-031-98682-6_2. It has no arXiv version.
- Weining Cao, Guangyuan Wu, Yuan Yao, Hengfeng Wei, Taolue Chen and Xiaoxing Ma,
  "Synthesizing Inductive Invariants for Distributed Protocols via IC3 and Large Language
  Models", https://arxiv.org/abs/2605.24619.
- William Schultz, Ian Dardik and Stavros Tripakis, "Plain and Simple Inductive Invariant
  Inference for Distributed Protocols in TLA+", FMCAD 2022, https://arxiv.org/abs/2205.06360.
- Aman Goel and Karem A. Sakallah, "On Symmetry and Quantification: A New Approach to Verify
  Distributed Protocols", NFM 2021, https://arxiv.org/abs/2103.14831.
- Travis Hance, Marijn Heule, Ruben Martins and Bryan Parno, "Finding Invariants of
  Distributed Systems: It's a Small (Enough) World After All", NSDI 2021,
  https://www.usenix.org/conference/nsdi21/presentation/hance. It has no arXiv version.
- Jianan Yao, Runzhou Tao, Ronghui Gu, Jason Nieh, Suman Jana and Gabriel Ryan, "DistAI:
  Data-Driven Automated Invariant Learning for Distributed Protocols", OSDI 2021,
  https://www.usenix.org/conference/osdi21/presentation/yao. It has no arXiv version.
- Oded Padon, Kenneth L. McMillan, Aurojit Panda, Mooly Sagiv and Sharon Shoham, "Ivy:
  Safety Verification by Interactive Generalization", PLDI 2016,
  https://doi.org/10.1145/2908080.2908118. It has no arXiv version.

## Other tools: Veil and Quint

[Veil](https://github.com/verse-lab/veil) verifies protocols inside Lean, and
[Quint](https://github.com/quint-co/quint) is a specification language with several checkers. This
table says what their documentation and papers said on 22 December 2026, for Veil 4.36.0 and Quint
0.35.0. We ran neither tool for it. A model check covers one size of the system, in all three tools.

| | **formal** | Veil | Quint |
|---|---|---|---|
| A safety property for any number of nodes | proved by its own tactics, or by a proof your agent writes | proved through an SMT solver, or by a Lean proof | proved through Veil, or by a Lean proof |
| Supporting invariants | found by its own learner, or written by you | found by `#updr`, or written by you | found by Veil with `--synthesize-invariant`, or written by you |
| Liveness | checked on every reachable state. Small machines are proved without help. For any number of threads, a proof comes from a measure that **formal** guesses or you state, or from your agent | model checked, or proved in Lean. The checker, Lasso, is itself proved correct in Lean | model checked, or proved in Lean through Veil |
| What a proof trusts | Lean's kernel. A second kernel also replays each proof that your agent sends | the solver for its automatic checks, by default. An option replays them in Lean. A Lean proof needs the kernel alone | the solver for an inductive invariant. A proof file may rest on Lean's standard axioms alone, unless `--trust-smt` allows the solver. Quint's parser and its translation are trusted too |
| Published results | the machines below, the safety of two full Raft specifications, etcd's and HashiCorp's, the TLB shootdown of Ivy with its liveness, the hash table of TLC, and ten smaller specifications of TLAPS-Bench, for any number of nodes. An agent wrote the proofs of both Rafts, of the shootdown and of the hash table | InVeil, an agent on top of Veil, proves all 92 tasks of TLAPS-Bench that hold and finds three violations. The safety of both Raft specifications is among them | two-phase commit for any number of participants, and four large models that Veil checks in 29 to 81 s once compiled |
| Real code against the model | a trace from any language, or the answers of a function | not in the tool. The paper names verified implementations as the next step | Quint Connect runs Rust code along traces of the model, and other projects read those traces from Go, C++ and Java. The documentation plans a page on recorded traces |

InVeil covers far more specifications: all 92 tasks, where **formal** has shown fourteen specifications.
**formal** trusts no solver, and it holds a model to traces that a real system records.

- Yueyang Feng, Qiyuan Zhao, Dipesh Kafle, George Pîrlea, Vasilii Nesterov, Riyaz Ahuja, Linard
  Arquint and Ilya Sergey, "Efficient Multi-modal Verification of Distributed Protocols",
  https://arxiv.org/abs/2612.22330.
- Arbenit Kamberi, Qiyuan Zhao and Ilya Sergey, "Lasso: Fast Verified LTL Model Checking with
  Fairness Assumptions in Lean", draft, https://verse-lab.org/papers/lasso.pdf. No arXiv version is
  known.
- Gabriela Moreira, "Specify with Quint, prove with Lean", https://quint.sh/posts/quint-and-lean.
- Quint, "Model-based testing", https://quint.sh/docs/model-based-testing.
