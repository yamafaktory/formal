# State machines

This page says how **formal** proves the invariants and the promises of a state machine, and how it holds a machine to a real system.

## Invariants without a proof

`formal check` proves the invariants of a machine on its own. It inducts on the list of
actions, with all invariants together, by case on the action. When Lean rejects the initial state
or a step of one, **formal** drops it and tries the rest, until they hold together. A tactic in core
Lean, `formal_ground`, instantiates the hypotheses that quantify, and then `grind` closes the
case. It needs no external solver, and Lean's kernel checks each proof.

An invariant that is not inductive needs supporting invariants. **formal** learns them: it reads from
`step` which positions hold the same kind of value, finds the clauses that are true in each
state a small instance reaches, and picks those that block the bad steps. When those do not
suffice, it also learns clauses that say that some value satisfies a relation. That value can lie at
or below a field. For termination detection on a ring, **formal** learns the invariant of Dijkstra,
Feijen and van Gasteren this way: each node above the token is passive, or some node at or below it
is black, or the token itself is black. When that does not suffice either, it learns clauses that compare two
numbers of the state. For a ticket lock, it learns that two waiting threads never hold the same ticket. After that, it learns clauses that name a constant of the spec,
and, when an invariant says "there is", clauses with two unknowns. Last, it learns clauses that say which
node a number of the state names, such as "the source of packet p is node v". Lean then proves the
clauses together with the invariant. A wrong guess therefore costs time, never a wrong `✓`. The
learned invariants are part of the proof, and **formal** prints them on the run that learns them.
For each kind of clause, a check starts no new learning after one minute. An unsettled search is tried again after an
hour.

The learner runs as a native program. **formal** compiles the spec and the learner with the C
compiler that Lean ships, so the learner needs no extra install. The program runs where Lean runs:
in the sandbox, or outside it on a Linux machine without bubblewrap. When a spec
does not compile, **formal** runs the learner in Lean's interpreter, which is slower and leaves out the last kind of clause. The program
only guesses clauses. Lean still proves each clause that **formal** uses.

The papers behind these clauses:

- Edsger W. Dijkstra, W. H. J. Feijen and A. J. M. van Gasteren, "Derivation of a termination
  detection algorithm for distributed computations", Information Processing Letters 16(5), 1983,
  https://doi.org/10.1016/0020-0190(83)90092-3. We know of no arXiv version.
- Aman Goel and Karem A. Sakallah, "Towards an Automatic Proof of Lamport's Paxos",
  https://arxiv.org/abs/2108.08796. It learns invariants over ordered values.

A relation over any number of nodes is a function such as `Nat → Bool`. For an invariant
that **formal** neither proves nor explores, it searches a small instance of the machine, where
`Nat` stands for a few values. It covers actions over `Nat`, `Int`, `Bool`, `Fin`, options,
pairs and the types the spec defines. A type that a guard compares needs
`deriving DecidableEq`. The search may be wrong about the real machine, so **formal**
reports a trace only when Lean proves that the invariant breaks on it. When it finds none, it
shows up to how many actions, at most 10, it could
prove the invariant, whatever their arguments. The invariant may hold for longer.
[Protocols from other tools](results.md#protocols-from-other-tools) compares **formal** with other tools.

The library is core Lean, in `rust/formal-core/lean/Temporal.lean`. To compile a spec
without **formal**, paste the file in place of the import. **formal** refuses any other `Formal.`
import, and leaves out a `Formal.` or `Spec.` import that a proof repeats.

When the session opens, **formal** also searches for a run that breaks each liveness property. It
checks a property written as `Temporal.leadsTo init step A p q` or
`Temporal.eventually init step A q`, where `A` is `Temporal.fair a`, `Temporal.weak init step group` or
`Temporal.strong init step group`, several of them joined with `∧`, or `fun _ => True`. On the states
the bounded walk reaches, a violation is a loop that meets these conditions and never reaches `q`. With
weak or strong fairness, the property gets no answer unless Lean proves that the list of actions is
complete. It comes back under `refuted`:

```json
{"id": "Live.a_reset_empties_the_count_without_fairness", "counterexample": ["actions := [Live.Action.inc, Live.Action.inc]", "then forever := [Live.Action.inc]"], "issue": "on this fair run, what the property promises never comes"}
```

A property that held comes back under `bounded` only when the walk reached every state its
actions lead to, and `formal check` prints `held in all <n> states the machine reaches`. A
walk cut at its depth gives no answer, since the loop may lie past it. `formal check` then still tries the
proof below, whose own walk goes past that depth. A fair action that
`<Action>.samples` leaves out also gives no answer, since the walk never takes it. In both
cases `formal check` prints `not settled` under the property, unless it proves the property. Any other shape is left to its
proof.

`formal check` then tries to prove a property that held, when the machine has at most
10,000 states. It gives a rank to each state that still waits for `q`, and names one fairness
condition that helps there. No action raises the rank before `q` holds. An action that keeps the rank
keeps the condition too.

- **`Temporal.fair a`** helps when `a` lowers the rank or reaches `q`.
- **`Temporal.weak`** helps when its group can act in each state of the rank. A step of the group lowers
  the rank or reaches `q`.
- **`Temporal.strong`** helps in the same way, but its group may be unable to act in some of the states. These
  states get a second rank and a second condition, which lead to a state where the group can act. A second
  strong condition can need a third rank, and so on.

The ranks come from the graph of the walk. States that reach each other without `q` share a rank. Some
condition fails on each loop among them, since otherwise a fair run could avoid `q` for good. So such ranks
exist for each property that held, with any number of conditions. A state gets no
such proof yet when it holds a subtype, a function on a type other than
`Fin n`, `Bool` or an enumeration of the spec, or an inductive
type with a function in one of its constructors.

**formal** writes the table of states and ranks into the proof, with `Temporal.leadsTo_of_checked`. That rule proves
`Temporal.checked` correct, and Lean's kernel runs this function over the table by `decide +kernel`.
Both are in `rust/formal-core/lean/Ranked.lean`. Only these proofs contain that file, so it slows down no other check.
On a grid of 9,800 states, a run with an empty cache takes about 80 s on an Intel i9-13900H laptop.
Lean gets at most 5 minutes to check the table, so a machine with many states and many actions can stay open.
Before 3.19.0, `Formal.Temporal` held `leadsTo_of_checked`, `checked`, `Table` and `row`. The
[changelog](../../CHANGELOG.md) says what to use instead.

**formal** also proves some properties of each thread, for any number of threads. A ticket lock that serves each waiting thread is one
example. Write such a property in this form:

```lean
def non_starvation : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .waiting) (fun s => s.pc t = .critical)
```

Here `begun n` is the start with `n` threads, and `moves u` holds the actions of thread `u`. The spec also needs an action that takes the machine from `init` to
`begun n`. `start n` is one. **formal** looks for a
number that says how far the waiting thread is from its goal, and for the thread that brings it closer. It guesses both on an instance with
3 threads. Lean then proves that they work for each number of threads, or the property stays open. The search knows few kinds of
numbers, so many properties of this form stay open.

You can state that number yourself, as `<property>.measure`. This spec gives each phase the number of steps that are left, and adds them up
over all threads:

```lean
def left : Phase → Nat
  | .ready => 2
  | .working => 1
  | .done => 0

def finishes.measure (_ : Thread) (s : State) : Nat :=
  Temporal.total (fun u => left (s.pc u)) s.n
```

A measure takes the waiting thread and the state. It is a `Nat` or a tuple of them, and in a tuple the first number counts most. Each step
that changes the state must lower it while the thread waits. When some steps leave it equal, also state the thread that lowers it, as
`<property>.helper (t : Thread) (s : State) (u : Thread) : Prop`. Facts that the proof needs are normal invariants of the spec.
Without a helper, a field of the state must give each thread a phase from an enumeration.

**formal** first tries the measure on the instance with 3 threads. When a step breaks it, `formal check` prints that step, with the
state and the numbers before and after. Otherwise it writes the proof for any number of threads, and Lean checks it. When Lean
accepts no proof, the property stays open and `formal check` says so. The measure itself proves nothing and needs no trust.
From such a measure and ten invariants, **formal** proves that
[Szymanski's lock](../../bench/held_out/stated/SzymanskiFlag.lean) serves each waiting thread, in about two minutes. For the
[transactions of a TLA+ example](../../bench/held_out/stated/Snapshot.lean) it needs the measure only.

The same instance can also refute such a property. **formal** looks for a run on which each thread acts when it can, but one thread waits
forever. It prints the run only when Lean proves that the run refutes the property.

An invariant can get a proof from a table of states too. **formal** tries it last, on an invariant that neither induction nor the
learned invariants prove. The machine needs at most 10,000 states and a list of actions that Lean proves complete. **formal** writes each
state that the machine reaches into the proof. Lean's kernel then checks that the invariant holds in each of them, and that no action
leaves the table (`rust/formal-core/lean/Closed.lean`). It gets at most 5 minutes for that. When an invariant fails in one of the states, **formal**
refutes it with the actions that lead there. Peterson's algorithm has 58 states, and
**formal** proves its mutual exclusion this way.

The ranks follow these papers:

- Pascal Berrang, Mirco Giacobbe, Jacob Swales and Xiao Yang, "Zero-Knowledge Model
  Checking", https://arxiv.org/abs/2605.00487. A ranking function there is the certificate
  that a liveness property holds.
- Jianan Yao, Runzhou Tao, Ronghui Gu and Jason Nieh, "Mostly Automated Verification of
  Liveness Properties for Distributed Protocols with Ranking Functions", POPL 2024,
  https://par.nsf.gov/biblio/10477169. It has no arXiv version.
- Raz Lotan, Neta Elad, Oded Padon and Sharon Shoham, "Verifying First-Order Temporal
  Properties of Infinite-State Systems via Timers and Rankings",
  https://arxiv.org/abs/2601.13325.
- Jingyu Ke, Boxuan Liang, Jingyang Li and Guoqiang Li, "Vigil: Scalable Deductive Liveness Verification for RTL",
  https://arxiv.org/abs/2612.16181. A model writes the ranking there, and the checker returns the step that breaks it.
- Lara Bargmann and Heike Wehrheim, "Towards Proving Liveness on Weak Memory", https://arxiv.org/abs/2602.19609. Its
  rule for any number of threads also takes a ranking that a person states.
- E. Allen Emerson and Chin-Laung Lei, "Modalities for Model Checking: Branching Time Logic
  Strikes Back", Science of Computer Programming 8(3), 1987,
  https://doi.org/10.1016/0167-6423(87)90036-0. We know of no arXiv version. The inner ranks
  follow its search, which removes the states where a strong condition can act.
- A. Baanen, A. Bentkamp, J. Blanchette, X. Généreux, J. Hölzl and J. Limperg, "The
  Hitchhiker's Guide to Logical Verification", 2025 Desktop Edition, §10.8,
  https://lean-forward.github.io/hitchhikers-guide/2025. It has no arXiv version.

When the session opens, **formal** also searches each property for a counterexample with
Plausible. A false property comes back under `refuted`, with the value of each variable
and the statement that fails. For this false property in a spec with the namespace `Demo`:

```lean
def double (n : Nat) : Nat := n + n

def double_odd : Prop := ∀ n, double n % 2 = 1
```

the session answers:

```json
"refuted": [{"id": "Demo.double_odd", "counterexample": ["n := 0"], "issue": "0 = 1 does not hold"}]
```

The property stays under `work`. Fix the spec, and open the session again. A property the
search cannot test refutes nothing, and its proof decides it. Random values rarely hit a
rare input, so a spec can list values for a type, as `def <Type>.samples : List <Type>`.
The search then draws half of the values of that type from that list. `spec/Pystr.lean`
lists its `alphabet` as `Char.samples`.

A hypothesis of a property can also fail on each input the search draws. The session then
names the property under `vacuous`, and `formal check` prints `maybe vacuous` under it.
Hypotheses that contradict each other prove anything, so a part of a property behind them
proves nothing. A rare input gives the same answer, and so does a case split joined with
`∧`. So the line is advice and fails nothing.

The search can also give no answer: Lean runs out of time, dies, or cannot test the property. The
session names the property under `unsearched`, with the reason. `formal check` prints
`not searched for a counterexample` under a property whose search ran out of time. For another
reason, it prints that line only when no proof and no walk looked at the property. formal tries a
search that ran out of time again after an hour, or at once when you change `LEAN_TIMEOUT`.

## A model held to a real system

[etcd-io/raft](https://github.com/etcd-io/raft) is a Raft library in Go. `tests/fixtures/etcd_raft/`
holds a model of its leader election and 17 traces recorded from the scenarios that the library
tests itself with. **formal** proves that the model never has two leaders in one term, for a cluster
of any size, and the model allows each trace:

```
$ formal check EtcdElection.lean --trace traces.json
✓ EtcdElection.one_leader.always  verified by formal's own tactics
  maybe vacuous: on each input the search drew, a hypothesis failed
…
4 of 4 properties hold, 17 of 17 traces allowed
```

The property is not vacuous: the random search drew no state with a leader, but each trace reaches
one. The proof covers the model, and the traces cover those 17 runs. Neither proves the Go code.
The model leaves out log replication and the pre vote, and the 11 scenarios that change the cluster
are not checked.

A second model, `EtcdRaft.lean`, adds log replication. Its proof states that no two leaders share a
term at once, and that no two nodes disagree on an entry both committed, for a cluster of any size.
An agent wrote the proof, 1,786 lines. **formal** alone proves the property only for runs of one action.
It checks the proof and 15 recorded traces in about 30 seconds on an Intel Core i9-13900H:

```
$ formal check EtcdRaft.lean --trace log_traces.json
✓ EtcdRaft.safe.always  verified
  maybe vacuous: on each input the search drew, a hypothesis failed
…
1 of 1 properties hold, 15 of 15 traces allowed
```

One of those traces first departed. It showed that the model was too strict about what a follower may
commit after a change of leader, so the model and its proof changed.

In this model an entry is only the term of its leader, so a wrong command in an entry passes. The
model has no messages, no restart and no disk. `tests/fixtures/etcd_raft/README.md` lists each limit.

To do the same for your own system:

1. Record each event of the system with the state after it. One added test file does it for etcd.
2. Turn each event into an action of the model, as `convert.py` does in Python.
3. Run `formal check <spec> --trace <file>`. For a trace that departs, **formal**
   names the first step where the states differ.
4. Plant a mistake in a trace and check that **formal** rejects it. Six such traces are in
   `wrong.json`.

[The README of the example](../../tests/fixtures/etcd_raft/README.md) gives the commands and the papers.
