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
