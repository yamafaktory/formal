# How formal answers a liveness, reachability or stable property

`import Formal.Temporal` resolves to `rust/formal-core/lean/Temporal.lean`, which formal
puts before the spec as it does a spec import. It is part of formal's trusted base: core
Lean, with its rules proved in the file, and every proof that uses it is checked against it.
A `Formal.` import formal does not ship is refused.

A liveness property is a `def <name> : Prop` written as `Temporal.leadsTo init step A p q`
or `Temporal.eventually init step A q`, where `A` is `Temporal.fair a`, `Temporal.weak init step group`,
`Temporal.strong init step group`, several of them joined with `∧`, or `fun _ => True`. With a weak or
strong condition the walk uses `FormalLasso.searchFair`. It gives no answer unless Lean proves the list of
actions complete, because a missing action can make a group look unable to act. For the same reason it
drops a state that the walk left before its last action. `tests/fixtures/fairness/loops.lean` holds its
`fairLoop` to brute force. `LeanSpec::exploration` checks each one on the graph
of the same walk: a reachable loop that takes every fair action and never reaches `q`
becomes a refutation, with the actions to the loop and then the loop. A property that held
becomes a bound only when the walk reached every state. On a walk cut at its depth, or with
a fair action the actions leave out, it gets no answer, and `Session::stopped` says `not settled`.
Any other shape is left to its proof.

When such a walk reached at most `RANKED_STATES` states, or gave no answer (`Stop::Unsettled`), `formal check` tries a proof first. The
file of `LeanSpec::ranking` walks past the spec's `depth`, up to `RANKED_STATES` states. When the first walk missed a part of the machine,
that file gets 10 seconds (`DEEPER_LIMIT`), because an infinite machine can take all the time and memory it gets. The one file of
`LeanSpec::closing`, for all open invariants, gets the same limit.
`LeanSpec::ranking` builds one file that walks the machine again. `FormalRank.ranks` ranks each state
that waits for `q`, and names the condition of `A` that helps there (`Need`). States that reach each
other without `q` share both. Under a strong condition, a state where its group cannot act gets more ranks inside
that one. A state where the group can act has none, and `Temporal.descends` accepts a step into it. An empty inner
rank is sound only there, because the check then requires that the group can act.
The table stores the index of each successor, and `Temporal.checked` goes over the actions of a state once.
Keep it so, because the time limit of the proof counts each pair of a state and an action once. Under a weak
or strong condition, `Temporal.apart` compares the successors through the actions of its group with all the
successors of the state. Never compare each pair of successors: a machine with 231 actions then
runs out of time. `FormalRank.ranks` calls itself once for each strong condition at most, with
the states of all the groups together.
`tests/fixtures/fairness/ranks.lean` checks on random graphs that there is a fair loop or a table the checker accepts.
`LeanSpec::ranked_proof` writes the reached states and their ranks as a
`Temporal.Table`, and proves the property with `Temporal.leadsTo_of_checked` and `decide +kernel`,
which runs `Temporal.checked` once over the table. `Table.lean` and `Ranked.lean` hold these. They go only into the
ranked proof, because Lean elaborates `Temporal.lean` again in each file of such a spec. So keep a long proof out of
`Temporal.lean` when only a generated file needs it. Each entry of the table starts a line, because
Lean's parser counts the columns of a line again for each record in it. A function on `Fin n` in a
state is written with `Temporal.row`. `LeanSpec::kernel_equality` compares a structure through its
fields, because the kernel gets stuck in the equality Lean derives when a field is a function.
The check of that proof gets 30 ms for each state
and 10 ms for each state and action, and at most 5 minutes.

A property of each thread, for any number of them, is written as `∀ n t, t < n → Temporal.leadsTo (start n) step A p q`.
Here `A` is `fun run => ∀ u, u < n → Temporal.weak (start n) step (group u) run`. `lean_spec/helped/` reads this shape (`Served`), and
reads no other one. No walk answers it, because the number of threads has no limit. `Session::prove` tries it last, in
two steps (`by_help`).

First `LeanSpec::helping` builds a file that imports `FormalHelp` and searches an instance with 3 threads and at most 1,000 states. The
search wants a helper and a measure. The helper is a condition on a thread `u`, such as `s.m u = s.service`. The measure is a list of numbers, and
the first one counts most. A step may end the wait only at the goal, and three
things must hold in each state that waits:
- Some thread is a helper, and it can act.
- No step raises the measure.
- A step that keeps the measure is no step of a helper, and each helper stays one.

A waiting thread can pass through several phases before its goal, and the property names only the first one. When a step leaves the phases
that the property names, `widened` collects the values of one field of the thread from there up to the goal. It takes the field whose values
hold in the fewest states. It reads them from the states that the search visits, so it can miss a phase when the search stops at its limit.
The search and the proof then use these phases as the wait (`waits`), and `Temporal.leadsTo_of_wider` gives the property from it. When the
waiting thread is its own helper, the search tries the numbers of that thread first, such as its phase.

Before it guesses, the search looks for a run on which a thread waits for good (`stuck`). It asks `FormalLasso.searchFair` for a loop on
which each thread acts, or cannot act at some place. States count as equal there when they agree on the 3 threads, so the loop is only
a guess too. The property says when the wait starts, not that it lasts, so the run may leave `p` before the loop (`lead`, `before`). `LeanSpec::unserved` states with `Temporal.not_leadsTo_of_loop` from `Loop.lean` that the run refutes the property. Only then
does a refutation go into the session. A property with such a loop gets no guess of a measure.

`formal_words` reads the parts from the fields of the state: numbers, a number for each thread, and an enumeration for each thread. A
measure takes differences of two numbers, the distance on a ring, whether some thread meets a condition, a number of the
helper itself, its phase, and how far its place is from the one of the waiting thread on a ring (`own`). A predicate `P s u` of the spec
can name the helper, when Lean can decide it. The search tries it after all conditions on the fields, because `heldFacts` reads only those. The
proof adds `u < size` to such a helper, because the predicate can also hold past the last thread. A new kind of part belongs there. The search also writes facts that say why a helper exists (`heldFacts`).

Then `LeanSpec::helped_proof` writes a proof from one guess, from the invariants of the spec that hold, and from the facts that the learner
found. An invariant that is false or open stays out, because it would fail the whole proof. So does one
with a proof file that induction alone does not prove (`closed`). The variables of the proof have names of
their own (`formal_n`, `formal_t`, `formal_u`), so no name of the spec meets them. It proves the facts of the
guess by induction, and uses `Temporal.leadsTo_of_helper` from `Helped.lean`. That file goes only into these proofs. A guess on a small
instance says nothing about a larger one, so only Lean's verdict on the proof counts. The proof gets the same screen and
checks as any other, so it can hold no `macro`. A fact that names a thread for each number from some point on (`low`) stays out of the
other lemmas (`known`), because `grind` applies it again to each thread that it names.

The search also proposes facts about a spec predicate that can name the helper (`placed`): some thread satisfies it, and the places below or
above that thread hold equal values. They hold in the states of the small instance only. So `closed` in `session/prove.rs` asks Lean which
invariants and facts hold by induction together, and only those go into the proof. When an invariant that **formal** proved is not among
them, for example because Lean ran out of time, the proof gets no proposed fact and no invariant with a proof file.

A step can take the help away from a thread. When the measure counts something of the helper, `formal_passes` compares the old helper with
the next one. The facts hold in the next state too, so they name that helper. `formal_one` says that there is only one.
Each spec predicate stays folded in `formal_one` and `formal_some` first, because `grind` otherwise splits the cases of each use.

A spec can state the measure as `<property>.measure`, and the helper as `<property>.helper` (`LeanSpec::stated`). The search then guesses
nothing. `breaking` in `FormalHelp.lean` checks the three conditions above on the small instance and returns the first state or step
that breaks one (`Breaks`). `Session::measures` keeps it, or another reason why no proof came out
(`MeasureStop`). A stated measure that breaks gets no proof attempt. The search merges states that agree on the fields it knows. A stated
measure can read any field, so the search then uses a graph whose states differ when they print differently. When that graph has more than
`HELPED_STATES` states, `stuck` and `breaking` also look at the merged one, which reaches further. `Helped::whole` says whether the search saw each
state that the tried arguments lead to, and the reason says so when it did not. A number that `formal_samples` does not try can still break the
measure. A run on a graph that is not whole can be wrong. So when Lean rejects the run, the measure still gets its proof attempt. When a file with the measure gives no answer, the search runs again without it (`helping_unstated`), so
that a malformed measure hides no refutation.

With a stated helper, the proof is the one described above. Without one, each step that changes the state must lower the measure, so the
helper is each thread that can act. `lean_spec/helped/falling.rs` writes that proof:
- `formal_falls_k` says that the action `k` lowers the measure. For each sum over the threads (`Temporal.total`), the proof says that it stays
  the same, or that it changes only by the number of the acting thread. Any number among the arguments can be that thread, so each one gets a
  try. `Temporal.total_change` says how a sum gets smaller. `Temporal.total_balance` gives the exact change, and `grind` gets it only when
  the rest fails, because it doubles the time. `formal_terms` reads these sums from the text of the measure.
- `formal_some` says that some thread can move. It assumes that none can, and rules out each phase from the lowest thread in it
  (`Temporal.least_or_none`), in `ROUNDS` rounds. There each step is taken with any
  arguments, and once with defaults: `[default]` for a list. So a guard that needs a longer list, or that
  compares an argument with the state, can leave the property open.

The functions that the measure uses stay folded in this proof (`Proof::folded`). Lean otherwise splits the cases of each of them in every
hypothesis, and Szymanski's lock then runs out of time. A `grind` in a `try` must not sit in a `by` with braces, because Lean then
recovers from the error with a `sorry`.

A reachability property is a `def <name> : Prop` written as `Temporal.reachable init step p`,
which states `∃ actions, p (actions.foldl step init)`. The same exploration looks for `p` on
the graph of the walk. A trace it finds becomes the first proof `formal check` tries for the
property (`LeanSpec::witness`). Lean must accept that the goal formal copied is the
property, by `rfl`, and states merge only when `DecidableEq` says they are equal. It refutes the property only when the walk reached every state with
every constructor as an action. The exploration also answers for `<Namespace>.step`: the
actions that change no reached state, which are advice and fail nothing.

A stable property is a `def <name> : Prop` written as `Temporal.stable initial step p`. It
states that `p` holds for good after some point, on each run from a state where `initial`
holds, when the run moves while some action can move it (`Temporal.progress`). Such a machine
needs no `init`, and formal reads its state type from `step`. `LeanSpec::exploration` walks it
from each state of that type where `initial` holds. `FormalAll` lists those states, for `Bool`,
`Fin n` and `Fin n → β`. `LISTED_WALK` adds the enumerations of the spec. A state where `p` fails refutes the property when it sits on a loop
of steps that change the state, or when no step changes it. The refutation gives the start,
the actions to the loop and the loop. The walk needs a complete list of actions, so Lean proves
`<Action>.samples` complete before the walk uses it. A property that held becomes a bound only
when the walk reached every state.
