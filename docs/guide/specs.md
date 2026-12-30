# Writing a spec

This page says what a spec holds, how **formal** compares it with the code, and how much it pins down.

## A Lean spec

A spec file asks each proof to bring its own Lean model of the code. Two proofs can
therefore model the same function differently. A Lean spec fixes one model for all of
them. It defines the model in one namespace and states each property as
`def <name> : Prop`.
This excerpt is shortened from `spec/Pystr.lean`:

```lean
namespace Pystr

def rstrip (s : List Char) : List Char := (s.reverse.dropWhile isSpace).reverse

def rstrip_idempotent : Prop :=
  ∀ s, rstrip (rstrip s) = rstrip s

end Pystr
```

Open a session with `{"spec": "/abs/path/to/Pystr.lean"}`. Each property comes back as
work under `<Namespace>.<name>`, here `Pystr.rstrip_idempotent`. Its proof leaves the
spec out and declares `theorem Pystr.rstrip_idempotent.holds : Pystr.rstrip_idempotent`.
**formal** puts the spec before the proof and holds the proof to the spec's own statement.
A proof that redefines a name of the spec fails. The cache key covers the whole spec, so
an edit to the spec sends every property back as work. A comment, a blank line or a space at
the end of a line moves no key, since Lean reads the spec the same way without it.

A spec can reuse another spec's definitions. `import Spec.Pystr` in its header makes **formal**
read `Pystr.lean` from the directory of the spec the session opens on, and put it before the
spec. Nested imports resolve from that same directory, as Lean resolves modules from one
root. A dotted name, such as `Spec.Lib.Text`, reads from a subdirectory. Properties come only from the spec the
session opens on. The cache key covers every imported spec too, and **formal** refuses an
import it cannot find, a cycle, and an imported spec that can run code.

A Lean spec can also hold the code to its model. A function names the code it describes
in a `code:` line of its doc comment, and `def <name>.inputs` lists the inputs:

```lean
/-- code: rust/formal-core/src/pystr.rs rstrip -/
def rstrip (s : List Char) : List Char := (s.reverse.dropWhile isSpace).reverse

def rstrip.inputs : List (List Char) := words 4
```

**formal** evaluates the inputs in Lean when the session opens. It adds to the listed inputs:

- edge values of each type: 0, ±1 and ±2, empty and one element lists, and text with a
  tab, a newline and characters outside ASCII,
- the constants of the code, as the next paragraphs say,
- the integer numerals of `<name>.valid`,
- 100 inputs that Plausible draws from a fixed seed, for each type it can draw. **formal** draws a
  `Float` itself: half of the draws lie between 0 and 1, and the others are small or negative.
  Large ones come only when the spec defines `<name>.valid`. A 32 bit float holds each of them.
  **formal** draws no NaN and no infinity.

A pair takes the edge values of each side with the default value of the other side. An input
that appears twice is compared once. `def <name>.valid : <Input> → Bool` keeps only the
inputs it holds for. Define it when the code accepts fewer inputs than the model: `%` in
Python raises on a divisor of 0. When `valid` accepts no input, the function does not match and
`formal check` fails. When `valid` refuses some of the inputs, `formal check` prints how many, with one
of them. **formal** looks at up to 1,000 of them for one that holds a constant of the code. It
compares nothing there, so a `valid` that is too narrow can hide a wrong model.
Each integer numeral of `valid`, and of the spec's functions it
calls, joins the inputs with its two neighbours and their negatives, and `valid` keeps those it
accepts. So `n < 9223372036854775808` gives the inputs 2^63 − 1 and −2^63, where a 64 bit
integer wraps. `2 ^ 63` and `Int64.maxValue.toInt` count as numerals too, because Lean computes
them. A number that `valid` computes from its input is not one. **formal** reads the first 16
numbers, and `formal check` says when there are more. **formal** draws no such input
below −2^63 or above 2^64 − 1 unless it knows that the code can read one. Python, Ruby and Elixir
can. In another language, a parameter must name a 128 bit type or one of these types, and not only through an alias:

- `BigInteger` in Java, Kotlin, C# and Scala, and `BigInt` in Scala, Swift, Dart, Julia and Rust
- `BigUint` in Rust, `big.Int` in Go, `bigint` in TypeScript, and `mpz_class` in C++
- `Integer` and `Natural` in Haskell, `Z.t` in OCaml, and `GMP` in PHP

For any other code, such as JavaScript on `BigInt`, list the larger inputs in `<name>.inputs`.

A model that recurses up to a bound can crash Lean there, or run out of time. **formal** then
draws the function's inputs without its bounds, and `formal check` prints
`no input drawn at the bounds of <name>.valid`. A second model that fails there is searched
without them too. The HTTP session draws the same inputs, and does not say so.

The session lists each such function under `compare`, with its inputs as JSON. Inputs and answers cross through
Lean's `ToJson`, and a `List Char` crosses as a JSON string. An integer keeps every digit, at any size,
and matches only when every digit does. A `Float` of the spec
matches by its value, so `2` and `2.0` both match it. JSON has no number for an infinity or a NaN:
send the text `"Infinity"`, `"-Infinity"` or `"NaN"`. Core Lean has instances for
`Nat`, `Int`, `Bool`, `String`, lists, pairs and options. **formal** adds one for each type the
spec defines, and draws inputs of that type:

| Lean | JSON |
|---|---|
| `structure Point where x : Int; y : Int`, `⟨1, 2⟩` | `{"x": 1, "y": 2}` |
| `inductive Shape \| dot \| box (w h : Int) \| tag : Nat → Shape`, `.dot` | `"dot"` |
| `.box 3 4` | `{"box": {"w": 3, "h": 4}}` |
| `.tag 5` | `{"tag": 5}` |

Lean derives no JSON for a type that holds a function, a proof, or a type outside this list, such
as `Fin 5`. **formal** cannot compare a function on such a type, so it refuses the spec and names
the type. Each constant of the code reaches each field of a structure and each side of a pair, next
to the default value of the others, and next to a value that is not the default. **formal** adds
up to 2,000 combinations of constants and edge values. It starts no
new pass over the constants once the passes added more than 60,000 inputs. When Lean rejects what this takes for a
type, `formal check` names the type.
With `--second`, both specs must import a type of their own from one shared file.
The caller runs its own code on each input and sends the answers to
`POST /session/{id}/compare`. **formal** does not reveal the spec's answers. It answers with
the functions that `matched`. Each function that `differed` comes with the first input
where the two disagree, the spec's answer and the code's answer. `uncompared` lists the functions
with no input to compare, which do not match.

**formal** also reads the code. The `code:` line names a file and a function. **formal** looks
for the file in the directory of the spec, then in each directory above it, and parses it with
tree-sitter. The path cannot start at the root or climb with `..`. It has grammars for C, C#, C++, Dart, Elixir, Fortran, Go, Haskell, Java,
JavaScript, Julia, Kotlin, Lua, OCaml, PHP, Python, R, Ruby, Rust, Scala, Swift, TypeScript and
Zig. It never runs the code. From the function it takes:

- its float constants, when the spec names `Float`. Each one joins the drawn inputs with the
  floats just below and just above it, and with their negations, because a wrong `<` or `≤` shows
  only there. Those floats are 32 bit ones when the code names only 32 bit floats, and of both
  widths when it names both. Clemens Bauer, Johann Glock and Martin Pinzger keep that boundary as a
  property of its own in [Generating Property-Based Regression Tests from Source Code
  Semantics](https://arxiv.org/abs/2611.32636) (2026),
- its integer and text constants. Each integer joins the drawn inputs with its two neighbours
  and their negations, so `n < 60` in the code gives the inputs 59, 60 and 61. Text with an escape
  stays out.
- the fixed-width integer types it names, such as `i64` or `u32`. When the spec defines no
  `<name>.valid` for the function, `formal check` prints `code names <type>: define
  <name>.valid with the inputs the model holds for, and formal draws integer inputs at its
  bounds`. When the spec defines one, and no input reaches a bound of any of those types,
  `formal check` prints `code names <type>, and no input reaches a bound of it`. The narrow
  range can be deliberate, so the line fails nothing.
  **formal** draws no input at the bounds of a type by itself: code that loops up to such an
  input would not stop.
- the other functions of the same file that it names, as a call or as a value. For each one
  that no spec function is compared with, `formal check` prints
  `code uses <name> from the same file, which no spec function is compared with`. In JavaScript,
  Python, Rust and TypeScript, a bare `min(a)` does not name a method `min`, and `x.min(a)` does.
- a digest of the whole file. A match is kept under that digest and the spec, until a later
  comparison differs. While neither changes, `formal check` reports the match without new
  answers, and the session lists the function with `"kept": true`. Code that the file imports
  from another file is not in the digest, so run the code again after you change it.

When **formal** cannot read the code, the comparison works as before, and `formal check` prints
`code not read:` and the reason. Diffo takes constants from the code in the same way (Yifeng He,
Yinzhe Zhao, Hao Chen, "Diffo: Differential Auditing of Formalizations of Code",
[arXiv 2612.15219](https://arxiv.org/abs/2612.15219)).

A model can copy a mistake from the code it reads, or add one of its own. A second model,
written by a fresh agent run from the code alone, makes many of those mistakes visible.
`formal check Ring.lean --second RingSecond.lean` pairs each function of the first spec with the
function of the second whose `code:` line names the same code. The second spec opens a namespace
of its own, and the two functions of a pair must have the same type. A spec file both read, such
as `Formal.Temporal`, is read once. When the first spec defines `<name>.valid`, the pair must
agree only on the inputs it accepts. For each pair:

- Lean tries to prove that the two give the same answer on every input. The proof goes through
  the same checks as any other.
- Otherwise **formal** runs both on the drawn inputs and on 1,000 larger ones, and keeps up to
  10 inputs where they answer apart. Those inputs join the ones the code answers, so the code's
  answer says which model is wrong. A match is kept only for the inputs it was compared on.

Two models can still share a mistake, so the comparison with the code still counts. Clover
checks code, formal annotations and a docstring against each other in the same spirit (Chuyue
Sun, Ying Sheng, Oded Padon, Clark Barrett, "Clover: Closed-Loop Verifiable Code Generation",
SAIV 2024, [arXiv 2310.17807](https://arxiv.org/abs/2310.17807)).

A spec can describe a state machine. It defines `init : State`,
`step : State → Action → State` and at least one invariant in its namespace. An invariant
is a `def <name> : State → Prop`, or a `def <name> (s : State) : Prop`. **formal** defines
`run`, the fold of `step` over a list of actions from `init`, and registers each invariant
as `<Namespace>.<name>.always`, which says that it holds in every reachable state:

```lean
def count_at_most_two : State → Prop := fun s => s.count ≤ 2
```

In a spec with the namespace `Bounded`, **formal** registers `Bounded.count_at_most_two.always`,
which states `∀ actions, count_at_most_two (run actions)`. Its proof declares
`theorem Bounded.count_at_most_two.always.holds : Bounded.count_at_most_two.always`. The
search derives generators for the spec's types, so a broken invariant comes back with the
list of actions that breaks it.

When the actions are known, **formal** also explores every reachable state up to a depth,
10 unless the spec defines `def depth : Nat`. The actions are the constructors of the
action type when none takes an argument, else `<Action>.samples`. **formal** visits each
state once, so a violation comes back under `refuted` with a shortest trace. An invariant
that held comes back under `bounded`, with the depth and the number of states:

```json
"bounded": [{"id": "Bounded.count_at_most_two.always", "depth": 10, "states": 3, "runs": 0, "steps": 0}]
```

The walk stops after 2,000,000 states as a native program and after 100,000 states in
Lean's interpreter. `bounded` then gives the last depth it explored in full. A spec raises or
lowers the native limit with `def states : Nat := 5000000` in its namespace, written as a
numeral. The native walk then gets 2 minutes for each 2,000,000 states, and never less than 2
minutes. Each state the walk keeps costs memory, so a high limit needs the memory to match. A
limit below 100,000 only shortens the walk, because the native answer then stands in for the
interpreter's.

When the native walk stops before it reaches every state, **formal** goes past its depth with
random runs from `init`, each 100 times the walk's depth and 1,000,000 actions in all: 1,000
runs at the default depth. Each run drops the actions
between two visits to the same state. A violation then comes back under `refuted` with a trace
that holds no loop, though it may not be the shortest. When no run breaks the invariant, the
bound gives `runs` and `steps`, the number of runs and the actions in each. Those runs prove
nothing, and on a walk that reached every state both are 0. Lean proves
the list of constructors complete before the walk uses it, so a missed action can only
skip the walk, never claim a bound. An invariant Lean cannot
decide is left out of the check. Only a proof settles it.

A `code:` line on `step` holds the code to the machine. The session lists `Bounded.run`
under `compare`, with one trace of actions for each state the bounded walk reached. Each other
action in a state that a shorter trace reaches gets a trace too. So a restart, or a command that
the model refuses, still reaches the code. There are at most 100,000 traces, the shortest first.
The caller replays each trace on its code and sends the last state to `POST /session/{id}/compare`, and **formal** names the first trace where the code's state differs from the spec's. Actions
and states cross in Lean's derived JSON:

```json
{
  "inputs": [[], ["inc"], ["reset"], ["inc", "inc"], ["inc", "reset"],
    ["inc", "inc", "inc"], ["inc", "inc", "reset"]],
  "answers": {"Bounded.run": [{"count": 0}, {"count": 1}, {"count": 0}, {"count": 2}, {"count": 0},
    {"count": 2}, {"count": 0}]}
}
```

A structure crosses as an object of its fields, and text as a string. A constructor with
no argument crosses as its name, one with named arguments as `{"add": {"n": 1}}`, one with
one anonymous argument as `{"one": 1}`, and one with several as `{"two": [2, false]}`.
`Option.none` crosses as `null`. A trace of `Char` actions crosses as a string.

The choice of the traces follows section 4.1 of Ilya Kokorin, Evgeny Chernatskiy and Vitaly Aksenov,
["Model-based Testing of Practical Distributed Systems in Actor Model"](https://arxiv.org/abs/2512.08698):
the shortest path to a state, then one more action.

A trace recorded from the real system is checked in the other direction. Each step holds an
action and the state the system recorded after it, from `init`. Send the traces to
`POST /session/{id}/trace`, or pass the file to `formal check --trace`. **formal** runs `step`
along the actions in Lean and compares each state with the recorded one. A trace whose every
recorded value matches comes back under `allowed`. Each other trace comes back under `departed`, with
the first step where the spec reaches another state, its action, the spec's state and the
recorded one. Each recorded value must be the JSON **formal** prints:

```
$ formal check Counter.lean --trace trace.json
✓ Counter.even.always  verified by formal's own tactics
  held in every state up to depth 10 (21 states) and on 1000 random runs of 1000 actions
✓ trace 0  allowed by the spec
✗ trace 1  departs at step 1, "twice": spec {"count":4}, trace {"count":5}
1 of 1 properties hold, 1 of 2 traces allowed
```

A real log seldom records everything, so a trace may leave out what the system did not log:

- A state may leave out the fields of a structure. A field that the spec does not have is a
  departure. Lean's JSON leaves out an optional field named `leader?` when it is `none`, so
  leaving out `leader` records `none`. A structure inside a list or an option is compared whole.
- A step may leave out its `state`. **formal** still runs its action, and compares at the next
  recorded state. The wrong step can then come before the one that **formal** names.
- A field that holds a function is a list of `[argument, value]` pairs. A function of two
  arguments nests them, as in `[[1, [[2, true]]]]`. **formal** compares it at those arguments,
  and each argument must be complete.

- A step may leave out its `action` when the log does not say what happened. It stands for one
  unknown action. A log that misses two actions in a row holds two such steps, as in `[{}, {}]`.
  **formal** tries each constructor of the action type when none takes an argument, or
  `<Action>.samples`. It prints one explanation, and others can fit too. When none of these
  actions fits, the trace departs. After 100,000 steps of the spec it is not settled, and it fails.

Under a trace the spec allows, **formal** says what it did not
compare, and the HTTP answer lists it under `partial`. A trace that records no value fails,
because nothing was compared, and the HTTP answer lists it under `unrecorded`:

```
✓ trace 0  allowed by the spec
  not compared: the state of 1 of 3 steps, votedFor in 2 of 2 states, term at unrecorded arguments
```

Trace validation follows Horatiu Cirstea, Markus A. Kuppe, Benjamin Loillier and Stephan Merz,
["Validating Traces of Distributed Programs Against TLA+ Specifications"](https://arxiv.org/abs/2404.16075),
and Heidi Howard, Chris Jensen, Amaury Chamayou and Edward Ashton,
["Lean Mean Tracing Machines"](https://arxiv.org/abs/2612.24719).

**formal** also tests whether each invariant the checks did not refute is inductive, the
shape a proof by induction needs. It draws states where the invariant holds, takes every
action, and checks the next state. A state where a step breaks it comes back under
`not_inductive`, with the action and the next state, so its proof needs a stronger
invariant. When several such invariants are kept by every step together,
`inductive_together` names them, and one induction proves them all:

```json
"not_inductive": [{"id": "Cycle.count_is_not_five.always", "state": "{ count := 4 }", "action": "Cycle.Action.inc", "next": "{ count := 5 }"}],
"inductive_together": ["Cycle.count_at_most_two.always", "Cycle.count_is_not_five.always"]
```

`formal check` searches again for an invariant that it cannot prove. It first looks for a run of a
small instance that breaks the invariant, and refutes it when Lean confirms the run. Then it changes
one or two values of a state that the instance reaches, keeps the states where every invariant
holds, and prints the shortest one that a step breaks. A state gets no such search when it
holds text or a list, or when its type has several constructors that take arguments. For an
election without its helper invariants:

```
  not inductive: from { term := fun | 0 => 1 | 2 => 1 | _ => 0, role := fun | 0 => Election.Role.leader | 2 => Election.Role.candidate | _ => Election.Role.follower, votedFor := fun | 0 => some 2 | 2 => some 2 | _ => none, voted := fun | 0, 2, 1 => true | 2, 2, 1 => true | _, _, _ => false }, Election.Action.lead 2 [0, 2] leads to { role := fun | 0 => Election.Role.leader | 2 => Election.Role.leader | _ => Election.Role.follower, and the rest as before }
```

Every invariant holds in the first state, and Lean proves that the step breaks this one. **formal**
does not know whether a run reaches that state. Here none does: node 0 leads without the votes of a
majority. The missing invariant says that this never happens.

To show the step that an invariant does not survive follows Yueyang Feng, Qiyuan Zhao, Dipesh
Kafle, George Pîrlea, Vasilii Nesterov, Riyaz Ahuja, Linard Arquint and Ilya Sergey,
["Efficient Multi-modal Verification of Distributed Protocols"](https://arxiv.org/abs/2612.22330),
and Weining Cao, Guangyuan Wu, Yuan Yao, Hengfeng Wei, Taolue Chen and Xiaoxing Ma,
["Synthesizing Inductive Invariants for Distributed Protocols via IC3 and Large Language Models"](https://arxiv.org/abs/2605.24619).

`<State>.samples` steers the drawn states, as `<Type>.samples` steers the search.

A liveness property states that something good eventually happens.
`import Formal.Temporal` gives a spec **formal**'s temporal library. The library defines these
operators over a machine's `init` and `step`:

- `Temporal.always init step p`: `p` holds in every state the machine reaches.
- `Temporal.eventually init step assumed p`: every run that satisfies `assumed` reaches a
  state where `p` holds.
- `Temporal.leadsTo init step assumed p q`: in every run that satisfies `assumed`, each
  state where `p` holds is followed by a state where `q` holds, or is one.
- `Temporal.fair a`: the run takes the action `a` infinitely often, whatever the state.
- `Temporal.weak init step group`: when some action of `group` can change the state from some point
  on, the run takes such a step. `group` is a predicate on actions. This is `WF` of TLA+.
- `Temporal.strong init step group`: when some action of `group` can change the state again and
  again, the run takes such a step again and again. This is `SF` of TLA+.

Fairness holds only where a property states it:

```lean
import Formal.Temporal

def a_fair_reset_empties_the_count : Prop :=
  Temporal.leadsTo init step (Temporal.fair Action.reset) (fun s => 0 < s.count) (fun s => s.count = 0)
```

`eventually` and `leadsTo` also claim that some run satisfies `assumed`. An assumption no
run meets therefore makes the property false, not true for want of a run. For one fair
action, `⟨_, Temporal.fair_constant a⟩` gives that run. For several, `Temporal.cycle`
repeats a list of actions, and `Temporal.fair_cycle` proves each listed action fair in it:

```lean
⟨_, Temporal.fair_cycle Action.drain [Action.wait] Action.drain (by simp),
  Temporal.fair_cycle Action.drain [Action.wait] Action.wait (by simp)⟩
```

For weak and strong fairness, `Temporal.strong_possible` gives a run that is strongly fair to each group
of a list, also an infinite one. `Temporal.weak_of_strong` makes it weakly fair too.
`Temporal.served_possible` is the general rule. It also covers a mix of these with `Temporal.fair`.

The library proves its own rules:

- `Temporal.always_of_inductive` proves `always` from an inductive invariant.
- `Temporal.leadsTo_of_measure` proves `leadsTo` from a fair action and a measure. Every
  step from `p` reaches `q`, or keeps `p` and does not raise the measure. The fair action
  reaches `q`, or keeps `p` and lowers the measure. An invariant proved with `always`
  limits both to the states where it holds. `Temporal.always_true` stands in when there is
  none.
- `Temporal.leadsTo_of_fair_step` is that rule without a measure: the fair action reaches
  `q` at once.
- `Temporal.leadsTo_of_weak` and `Temporal.leadsTo_of_strong` prove `leadsTo` from groups of actions. Each
  waiting state names a group that helps, and a step of that group lowers the measure or reaches `q`.
  The measure can have any well founded order. The weak rule asks that the group can act in each
  waiting state. The strong rule asks only that this comes again.
- `Temporal.leadsTo_of_ranks` is the rule of `leadsTo_of_measure` over a table of states.
  Each entry holds a state, its rank and the entry each action leads to.
- `Temporal.leadsTo_of_everywhere` gives `leadsTo p q` from `leadsTo (fun _ => True) q`.
- `Temporal.leadsTo_trans` chains two `leadsTo`. `Temporal.leadsTo_or` joins two that
  reach the same `q`, and `Temporal.leadsTo_of_imp` gives `leadsTo p q` when `p` implies `q`.
- `Temporal.eventually_of_leadsTo` gives `eventually q` from `leadsTo p q` when `init`
  satisfies `p`.

Reachability guards against a machine that is too strict to do anything, whose invariants
then hold for nothing. `Temporal.reachable init step p` says that some run reaches a state
where `p` holds:

```lean
def some_one_holds : Prop := Temporal.reachable init step (fun s => s.holder = some 1)
```

**formal** searches for such a state on the walk it already does. When it finds one, `formal check`
shows the shortest trace and tries to prove the property from it. When the walk reached every state with
every constructor as an action, and no state satisfies `p`, **formal** refutes the property.
Otherwise it says how far it looked. It gives no answer when `p` is not decidable, or when the
state has no `DecidableEq`. Write `p` as a `fun` in parentheses: a named one becomes an
invariant.

**formal** also names each action that changes no state the walk reached, such as a guard that no
state satisfies. That line is advice, and fails nothing.

A machine refines a simpler one when each of its steps is a step of the simpler machine, or changes
nothing that the simpler machine sees. This is an invariant that names `step`. Here `view` maps a
detailed state to a simple one, and `next` relates a simple state to the one after it:

```lean
def refines (s : State) : Prop :=
  ∀ a, view (step s a) = view s ∨ next (view s) (view (step s a))
```

It holds in each state that the machine reaches, so each run of the machine is a run of the simpler
one. A second invariant, or a first part of this one, says that the machine starts where the simpler
one may start. **formal** proves such a condition from the other invariants, before and after the
step. It learns invariants for it too. When a small instance breaks a wrong one, **formal** prints the
actions that do it, and Lean proves that they do. For
two-phase commit it proves alone, for any number of nodes, that the protocol refines transaction
commit. The refinement covers what the simpler machine allows, and not what it promises to do in the
end. Refinement mappings come from this paper:

- Martín Abadi and Leslie Lamport, "The Existence of Refinement Mappings", Theoretical Computer
  Science 82(2), 1991, https://doi.org/10.1016/0304-3975(91)90224-P. We know of no arXiv version.

A stability property states that something holds for good after some point. `Temporal.stable initial step p`
says that on each run from a state where `initial` holds, `p` holds from some point on. A run
must move while some action can move it. That is `Temporal.progress`, weak fairness on the
whole step. The machine needs no `init`:

```lean
def stab : Prop := Temporal.stable (fun _ => True) step unique
```

**formal** walks the machine from each state where `initial` holds. It lists those states when the
state is `Bool`, `Fin n`, an enumeration of the spec, or a function from `Fin n` or an enumeration to
such a type. It gives no answer for another type. The walk needs
every action, so Lean proves `<Action>.samples` complete first. A state where `p` fails refutes
the property when it lies on a loop of steps that change the state, or when no step changes it.
The refutation names the start, the actions to the loop and the loop. A property that held
comes back under `bounded` only when the walk reached every state.

`Temporal.stable_of_measure` proves `stable` from an invariant that holds at each start and
after each step, a `p` that each step keeps, an action that moves each state outside `p`, and a
measure that each such move lowers. `Temporal.progress_possible` gives a run that satisfies
`progress`.

## How much the spec pins down

A spec can pass every check and still say too little. `formal check` looks for that in four
ways on a spec with a `code:` function. Each finding is a line under
its function or property, and none of them fails the check.

- **Inputs too few.** **formal** changes one operation or numeral of the function at a time:
  `%` and `/` on `Int` become their floor and truncating forms (the floor form only when the
  divisor may be negative), `<` and `≤` trade places,
  `+` and `-` trade places, and a numeral grows by 1. When the inputs give a mutant the same
  answers as the function, **formal** searches 1,000 more drawn inputs, with larger values,
  for one that tells the two apart, and adds the first it finds to the compared inputs. This
  happens when the session opens, so an HTTP session gets the same inputs. The search gets 30
  seconds. When it fails or runs out of time, **formal** compares the drawn inputs alone. When
  it finds no input, the mutant likely gives the same answers on every input the code accepts.
  `formal check` prints `inputs too few: <change> gives the same answers`.
- **Too weak.** For each mutant that the inputs do tell apart, **formal** searches each
  property again with the mutant in place of the function. When no counterexample turns
  up, the property may not pin the function down. `formal check` prints
  `too weak: no counterexample when <function> uses <change>` under the property.
- **Totalization.** Lean defines `n / 0` and `n % 0` as values, and Nat subtraction stops
  at 0. The code may raise an error or go negative instead. `formal check` prints
  `` `%` with no guard that the divisor is not 0 `` or `Nat subtraction stops at 0` under
  the function. A divisor counts as guarded when an enclosing `if` names it, or when it is
  a positive numeral, or a sum on `Nat` with one.
- **Lists of steps.** A function that takes a list of edits or actions gets few drawn lists, and a
  fault can need one order of them. `formal check` says so under the function. A state machine
  adds a run of the code for each action in each state that a shorter run reaches. When two orders
  reach the same state, they share the runs that go on from it, so keep the comparison on lists too.

The `FormalMutate` module makes the mutants, and the same Lean run makes the lints, from the
elaborated definition. The search of the mutants is a second run. Both run only when the
spec compares a function, and the cache keeps their answers.

Spec-Harness measures the same gap in JML specifications, and the audit of Ammanamanchi,
Bhat and Biderman counts division by zero and Nat subtraction as the most frequent defects
in Lean benchmarks:

- Md Rakib Hossain Misu, Cristina V. Lopes, Iris Ma, Yuangang Li, Shuvendu Lahiri.
  "Spec-Harness: Assessing and Guiding LLM-Synthesized Formal Specifications Beyond
  Verifiability." https://arxiv.org/abs/2604.00280
- Pawan Sasanka Ammanamanchi, Siddharth Bhat, Stella Biderman. "Faults in Our Formal
  Benchmarking: Dataset Defects and Evaluation Failures in Lean Theorem Proving." ICML 2026.
  https://arxiv.org/abs/2606.29493

## formal's own properties

**formal** checks itself through Lean specs, one per module of its own code.

- `spec/Pystr.lean` specifies the Python string rules the cache key depends on.
- `spec/ProofCache.lean` imports it and specifies the cache key. Two of its properties
  guard against collisions that really happened: an operator spelled as a word counts only
  at a word boundary, and no field of the key can imitate the boundary between two others.
  Its word boundary follows Unicode, as the regex in Rust does: the spec holds the regex's
  table of word characters, and the compare checks it on every code point. The kind is
  lowercased as ASCII, in the spec and in Rust.
- `spec/Hints.lean` specifies how **formal** picks the advice for a failed proof: the first
  rule that claims the error and answers wins.
- `spec/Run.lean` specifies how **formal** reads Lean's verdict: a `sorry` is a warning to
  Lean and a failure here, and the first error Lean reported stays first.
- `spec/Specs.lean` imports `spec/ProofCache.lean` and specifies how **formal** reads a spec
  file: when a property is stale, when two ids clash, and which fields are missing.
- `spec/Verifier.lean` specifies how **formal** prepares a proof: imports split from the body,
  proofs batched into one file with each error traced back to its proof, the pre-check, and
  the rewrites that try an automatic tactic.

Their proofs are in `proofs/<Namespace>/`. The test `formal-service/tests/spec_sessions/`
checks every proof of every spec, and `formal-lean/tests/spec.rs` compares the code in
Rust with each spec that names its code in a `code:` line.

## The spec file

Properties live in a JSON file that you commit next to the code. For example, this file
holds one entry:

```json
{
  "version": 1,
  "properties": [
    {
      "id": "apply_discount/bounded",
      "function": "apply_discount",
      "kind": "invariant",
      "formal": "forall price rate, 0 <= price -> 0 <= apply_discount price rate /\\ apply_discount price rate <= price",
      "description": "a discounted price is never negative and never above the original price",
      "preconditions": ["price is not negative"],
      "assumptions": ["prices and rates modelled as rationals, not floats"],
      "source_file": "pricing.py",
      "function_code": "def apply_discount(price, rate):\n    rate = max(0.0, min(rate, 1.0))\n    return price * (1 - rate)\n"
    }
  ]
}
```

`id`, `function`, `kind` and
`formal` are required. **formal** resolves `source_file` against the spec file's directory,
or against `root` when you pass one. Send `spec_file` as an absolute path: the server
resolves it, and its working directory is not yours.

**Commit the file.** The cache depends on it. Two independent runs over one small function
produced six and seven properties. They agreed on the wording of none of them, and stated
one of them in opposite directions. A cache cannot match properties that change on every
run. A committed file is the same every time, so a proof is written once and reused.

A committed file is also reviewable. It shows what was checked last week, and a diff
shows when the answer changes.

## Stale properties

A committed property can outlive its code. Each property records the function source it
was written against, in `function_code`. When that source changes, **formal** reports the
property as `stale` and does not check it:

```json
{ "work": [], "cached": [], "stale": ["apply_discount/bounded"], "complete": false }
```

A proof against code the property no longer describes yields a true theorem about
nothing, so **formal** declines to check it. Read the function again, update the property and
its `function_code`, and the session completes again.

**formal** compares normalised text, not a parse, so this works for any language. Trailing
whitespace is not a change. Indentation is: a function that moves one level deeper
becomes stale, and its `function_code` needs the new indentation. A property without a
`source_file` cannot become stale, because there is nothing to compare it with.
