# How formal walks a state machine

A spec with `def init : <State>`, `def step`, and at least one invariant, liveness or
reachability property in its namespace, or a property that each thread is served, describes a state machine. When the machine has an invariant,
`LeanSpec::source` ends with what formal defines for it: `run`, the fold of
`step` from `init`, and `<name>.always : Prop := ∀ actions, <name> (run actions)` for each
`def <name> : <State> → Prop` or `def <name> (s : <State>) : Prop`. Each
`<name>.always` is a property, written from the root, so an unclosed namespace changes
nothing. The search derives
`Repr`, `Arbitrary` and `Shrinkable` for the spec's types, so a broken invariant comes back
as a trace. formal derives no class that the spec derives for the type itself: Lean declares
`<Type>.ofNat` once for each `DecidableEq` on an enum, so a second one fails.

`LeanSpec::exploration` builds one file that walks the machine breadth first from
`init`, up to the spec's `depth` (10 by default), once per invariant, and visits each state
once. The actions are the constructors of the action type, or `<Action>.samples`. formal
runs it when the session opens. A violation becomes a refutation with a shortest trace,
an invariant that held becomes a bound, and each answer Lean gave is cached. The walk stops
after 2,000,000 states in a native program, or after the numeral in the spec's
`def states : Nat`, and after 100,000 in the interpreter. It reports the depth it finished.
The native walk gets 2 minutes for each 2,000,000 states, and never less than 2 minutes.
After each depth, the native walk of an invariant writes a `bounded` line to stderr. When the
walk runs out of time, the last line becomes the bound, and the cache keeps no such answer.
When the native walk of an invariant stops before it reaches every state, the program makes
random runs from `init`, each 100 times the walk's depth and 1,000,000 actions in all, with a
fixed seed (`FormalBounded.wander`). A run that comes back to a state goes on from the state
its trace reaches, so that the trace replays to the violation even when `BEq` merges two states. Each run drops the actions between two visits to one state, so a
violation it finds comes back as a trace without a loop, not a shortest one. Runs that break
nothing add their count and length to the bound, and prove nothing.
`Session::stopped` says why a walk stopped, or why no walk answered, and `formal check`
prints it under the property.
`LeanSpec::native_budget` is the limit, and the exploration key holds it. Lean proves a list of
constructors complete before the walk uses it. A `code:` line on `step` makes `<Namespace>.run` a
compared function. Its inputs are the empty trace, and one trace for each action in each state that
the walk reached before its last depth (`FormalBounded.traces`). An action that leads to a known
state, or changes nothing, must keep its trace: a code that handles it wrong differs there and
nowhere else. The answer holds only the last state of a trace, so no trace can stand in for a
shorter one. The evaluation derives `Lean.ToJson` for the spec's types. That walk runs in the
interpreter, so it stops after 100,000 states even when the native walk goes on. The traces stop at
the same number, the shortest first, so that a large machine still replays each action.
`LeanSpec::code_advice` prints the number of runs and the length of the longest, and says when the
limit left the longer ones out.

`LeanSpec::exploration_program` is the same walk as a program. `Runner::compute` compiles and
runs it, and the session runs the interpreter file only when there is no program or the program
fails. Each walk caches its answers under a key of its own.

`LeanSpec::trace_check` builds one file that runs `step` from `init` along the actions of each
trace and prints the states. `check_traces` compares them with the states the trace records,
and caches the states of each trace. A trace may leave out fields and states, so `cover` compares
what it records and counts the rest (`Partial`), and a trace that records no value fails. Only the
fields of a structure can be left out: a missing key of a map or of a constructor is a departure.
JSON does not tell these apart, so Lean marks them. `formal_view%`, in
`formal-core/lean/FormalTrace.lean`, prints a state from its type. It marks each structure of the
spec (`STRUCTURE_MARK`), and prints each function at the recorded
arguments only (`FUNCTION_MARK`). So the trace check gets the recorded states too (`Recorded`), and
its key digests them. After each step `formal_keep%` puts each function of the state behind a table of
its values. Without it, a step that reads a function twice takes time exponential in the trace. A function
gets no table when its argument type has no `DecidableEq` that Lean can derive, or when a proof in
the state is about it. The table hashes its arguments, so a file that uses it derives `Hashable` for
the types of the spec. `keeper?` builds each constructor again from its fields, and leaves out a
field whose type needs another field. It gives no table to a function inside a recursive type
other than `List`, or inside a library type that it does not list.
The search has the same problem, because it runs the machine on random lists of actions. So
`#formal_fold` gives `run` a compiled version with those tables. Only the files that search have it
(`LeanSpec::search_prelude`), so no proof sees it. They have it only when a type of the spec may
hold a function (`names_a_function_type`), because a file with it cannot use the warm Lean.
A step without an action stands for one unknown action. `explain` keeps every state that fits the
log so far, and merges two states only when `DecidableEq` says that they are equal: `none` and
`some none` print the same JSON. It tries `LeanSpec::known_actions`, and stops after
`TRACE_BUDGET` steps. Lean compares there with `fits`, and Rust compares the chosen path again with
`cover`, so a green line never rests on `fits` alone. `lean_and_rust_agree_on_what_fits` holds the
two together. Eight such traces share a Lean run (`SEARCHED_TOGETHER`), apart from the traces that name
every action, because each can take the whole budget.
When nothing fits, the states end at that step.

A type whose constructors take no argument is an enumeration. When the spec takes a function of one,
quantifies over one or states a stable property (`Machine::listed`), each file that walks the machine starts with
`LISTED_HELPERS` and the list of its values, which Lean proves complete. From that list Lean
compares, hashes, prints and decides functions on the type. A function of `Bool` gets the same. An
enumeration of an imported spec does not. Other specs get no such text, so their
keys stay.
