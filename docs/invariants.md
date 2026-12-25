# How formal proves an invariant

`formal check` proves invariants by induction. `LeanSpec::steps` builds two theorems per
invariant, for `init` and for a step. `Checker::kept` drops the invariants whose theorems Lean
rejects until the rest hold together. `LeanSpec::inductive_proof` is one proof of all of them,
checked in one run with a `#formal_holds` for each. `formal_ground`, in
`formal-lean/lean/FormalGround.lean`, instantiates quantified hypotheses with terms that appear
in the same argument position. `formal_negate` turns a goal with `∃` into a hypothesis that
`formal_ground` instantiates with the variables in scope. The branch before the last one is for facts that an old fact
proves only through a value it says exists. `formal_guard` splits an `if` below a binder when `simp` rewrote its condition, such as `i < size` to `i < 3`. `split` fails there.
`formal_witness` names the values that the hypotheses say exist, and instantiates the goal with them. It reads the
terms inside a quantified hypothesis too. It leaves out the decision procedures of each `if` (`visit`), because these
hold a term of every sort, and would put each number in each place. For a variable below a bound it also tries 0, the first number of a
range that is not empty, but not in a hypothesis with `∃`, because each such instance multiplies the cases. It gives up past `mostCases` cases. `formal_after` is the last branch.
It takes a goal with `∃` and gives `0` and `i + 1`, for each number `i` in scope, to each hypothesis that starts with a number. No term names
the next place on a ring. `dsimp only` tidies each goal once before the chain. So the branch that unfolds
every definition fails at once when none is left. It then splits no `if` that `dsimp only` uncovered: the 31 step theorems
of a review gave the same results without that split, and a split right after `dsimp only` lost three of them. Keep
`formal_guard` out of the splits before the chain: there it makes more goals, and `CommitRefines` then takes minutes. The closing chain tries its branches
through `formal_first`, which logs a hash of each goal's target and branch count with the branch
that closed it. Like `first`, it runs each branch without error recovery. It tries the remembered
branch or the first one alone, then runs all the others at once and keeps the first that closes the
goal (`FormalGround.race`). So a branch that fails after seconds delays no other one, and the branch
it logs can differ from run to run. Do not use Lean's `TacticM.parFirst` there: it waits without
giving its thread back, so a file with many theorems stops for good.
`Session::prove` keeps those per namespace in the cache (`Checker::memory`), and the next run
fills the file's `set_option formal.memory ""` line with them (`lean_spec::remembering`), so each
goal tries its branch first. The keys digest the file with the line empty, and a stale entry costs
time, never a verdict. `Session::prove` also runs the attempts for the properties that induction leaves (`by_tactics`) on
the lanes, because they do not depend on each other. An attempt that runs out of time or dies there gets one more run alone, and
only that run goes into the cache. The walks that list states run one at a time, because each can take much memory. `FormalGround` is compiled beside `FormalAudit`, and only the proofs
that use it import it, so an edit to the tactic drops no cached proof. `FormalFinite` and `FormalLearn`,
the search and the learner, are compiled there too. `FormalLearn` imports the parts of the learner: `FormalLearnLang` (the atoms and the shapes
of a clause), `FormalLearnDraw` (the drawn states), `FormalLearnBreaking` (the step that breaks an invariant), `FormalLearnClauses`,
`FormalLearnChoose` and `FormalLearnHistory`. A generated file names `FormalLearn` alone, so a move between the parts moves no key.
A new part goes into `MODULES` and `COMPILED` in `audit.rs`, and into the axiom test in `formal-lean/tests/audit.rs`. Also compiled there is `FormalWalk`
(`formal-core/lean/FormalWalk.lean`): the walk, the random runs, the search for a loop and the
search for a state. Each file that walks a machine imports it, so a native program compiles only the
spec and its lines. A module on Lean's path never holds an axiom: the
audit trusts each imported module, so a proof could reach the axiom through it.
An invariant that reaches `step`, itself or through a definition of the spec, is a condition on the
next step (`Machine::conditions`), such as a refinement. `Session::prove` first proves the invariants
by plain induction, conditions included. When there is a condition, that proof gets 8 seconds. For the conditions that a step does not keep,
`LeanSpec::with_conditions` makes a spec where no other invariant assumes them, and
`LeanSpec::following_theorem` proves them from the others, which hold before and after the step. `formal_condition` opens its
goal, takes each action apart and says which values a function to an enumeration has.
`FormalLearn.choose` then also excludes each state where the condition fails.
For an invariant left unproved and unexplored, `LeanSpec::finite` searches a softened copy of
the spec, where a quantifier over `Nat` ranges over 2 and then 4 values. In that copy each `def` is an
`abbrev`, so that Lean can decide a guard that uses a helper predicate. The search file assumes
those instances with an axiom of its own, so the search is only a guess: `LeanSpec::refuted_by` states the
negation over the real spec, and the trace counts only when Lean proves it. The learner runs at
the same time, as if the search refutes nothing. When the search refutes an invariant, it stops
the learner at its next Lean run (`Checker::stop_learning`). `Session::settle` then drops what
the learner found and learns again without that invariant. A stopped learner caches nothing,
and a learner past its budget leaves its cache entries to `settle`, which writes those of the
result it keeps. When the search refutes none, formal keeps what the learner found.
When the learner proves every open invariant first, it stops the search, because nothing refutes a
proved invariant (`search_beside_learning`). Before the learner, `LeanSpec::history` reads `step` through
`#formal_history` in `FormalLearnHistory`. It proposes that a field holds what a step wrote only when the
step's guard held, and that a step guarded by a flag it sets writes once. A guard that finds no entry yet,
such as `∀ w, s.voted n w = false`, says the same (`emptyAt`). When such a fact needs an `∃`, the
learner also gets the parts of it that do not (`alone`). `Checker::learned` keeps
the ones Lean proves by induction together with the invariant, and stops when the invariant holds.
Otherwise the learner runs on a copy of the spec that defines the kept ones and must keep them too.
Each set of clauses it chooses is checked with them. Like the learned clauses, they go into the
proof and never into the spec.
`FormalGround.majorities_meet`
states that two majorities of the nodes below `n` meet, and `majorities_meet_in` states it for the
nodes of any list. The closing chain hands both to `grind`, but only when
`formal_majority` finds a list without duplicates in the goal or a hypothesis. Without one, the branch only repeats `grind`. `tests/fixtures/etcd_raft/` needs the
second one, and `spec_sessions/traces.rs` holds its two models to the traces of a real system.
`FormalLearnLang` infers the sorts of the positions from `step` and the
helpers it calls. A clause ranges over distinct values of a sort, or over ordered ones when the spec
compares the sort with `<`. A helper predicate without a quantifier is an atom too,
and `LeanSpec::candidates`, `surviving` and `choosing` build the three files that learn clauses,
check them on a larger instance and pick those that block bad steps. `Clauses::Existential` adds
facts such as `∃ w, s.no w = true`, `∃ w, w ≤ s.tpos ∧ s.black w = true` and `v0 < s.n`, and runs
only after the plain clauses fail for every group. `Clauses::Comparing` adds comparisons of two numbers of the state, such as
`s.m v0 = s.m v1`, and runs after them. Keep it apart, because its many atoms make `clauses` stop at shorter clauses. `Clauses::Constant` runs
after them. It adds the first 4 numerals that the spec compares or stores with a sort, such as `s.x v0 = 1`, and two unknowns in one
relation, such as `∃ w u, s.transfer_msg w v0 u = true`. It adds the two unknowns only when an invariant says `∃`, because
machines that stay open would otherwise pay a minute for them. `Clauses::Equal` runs last, in the native program alone. It adds
`s.src v0 = v1` for a sort that the spec never orders, the constants and the comparisons of two numbers. It reads the length of a list as a
number, when the spec compares it with one, and adds `∃ w, w < s.n ∧ s.f w = false`. It also takes longer runs, chooses on 4 nodes too, and
leaves out each field of the state that the choice does not need (`fewest`), because Lean runs out of time on the facts about such a field.
`fewest` tries that also when the choice from all facts does not settle in time, and starts no new attempt after 35 seconds, because the stage prints only at its end.
`choose` and `widen` drop each fact that a step breaks while all the others hold (`lost`), because no proof can keep such a
fact. When the property itself breaks like that, they return nothing at once, because Lean would
otherwise spend its time limit on facts that prove nothing. A state can hold a number outside the small instance, and there it breaks a fact
that seems to hold. So before they return nothing, they start again and look at such a state in an instance of 12 values (`outright`). The
quick look comes first, because it often chooses fewer facts. `formal_draw` lists the values of a type with several constructors too, also when
these take arguments. Without it the native program does not compile, and each stage runs out of time in the interpreter.
Every file of the learner holds a copy of the spec where each `def` is an `abbrev` (`softened`). The text of formal's own library stays as it
is there, because its proofs fail with `abbrev`, and the native program then does not compile. `Draw.keep` puts each
function of a state behind a table. Without it, a lookup runs every step that led to the state. Keep the pairs in `Draw.tables`: Lean
otherwise compiles it to a function that builds the table again at each lookup. An action can hold a function: `tables` lists the
functions of a type, at most 256 of them. `formal_listed` asks Lean whether a type holds a function,
also behind an abbreviation or a structure, and then takes a sample of its values with
`formal_some`. When nothing proves a condition within the first minute, the learner tries once more
with each condition as a plain invariant. In each stage, the learner first takes all invariants together, and then each
open one alone. The runs for one invariant go side by side on the lanes, because none of them needs another. One lane stays free for the search beside it. A run that gets no answer beside others gets one more alone, and only
that one goes into the cache. The facts of `LeanSpec::history` are tried once for all kinds (`Checker::assumed`), and twice when
Lean ran out of time on them. `Checker::learned` keeps the
ones Lean proves together with the invariant, and `LeanSpec::with_learned` puts them in the proof
and never in the spec. The learner
runs as a native program when it can: `LeanSpec::program` is compiled once with Lean's `leanc`, and
`Runner::compute` runs each stage in the sandbox. When there is no program, each stage runs in
the interpreter, as the files of `candidates`, `surviving` and `choosing`. When that fails too, `LeanSpec::layered` proves the invariant for each list
of at most 10 actions, one layer of clauses from the one before, and `LeanSpec::symbolic` unrolls
a fixed number of actions as the fallback.
`tests/fixtures/machines/results.toml` pins what `formal check` finds on each machine. A
property moves from `open` to `proved` as the tactics improve, and never the other way without
a reason.

`LeanSpec::induction` builds one file that draws states with Plausible, keeps those where
an invariant holds, and steps each one by every action. It tests each invariant the
checks did not refute, then all of them together. A broken step becomes a `not_inductive`
entry, and a conjunction that holds while one of its parts does not becomes
`inductive_together`. Each answer Lean gave is cached.

For each invariant that stays unproved, `Session::settle` asks `Checker::breaking`, beside the bound
on the number of actions. The learner's program first walks the machine for a run that breaks the
invariant. Then it changes one or two values of the states a small instance reaches
(`FormalLearn.breaking`), and prints the shortest state where every invariant holds and a step
breaks one. In that program `Nat` has 3 values, so its answer is a guess: `LeanSpec::refuted_by`
and `LeanSpec::broken_by` state it over the real spec, and formal prints it only when Lean proves it.
A function prints its value past those 3 as `_` (`Beyond`). When the program does not compile,
because an action holds a list or a state holds a function of another type than `Nat`,
`LeanSpec::wider_program` adds the instances for them (`WIDER`). It draws short lists, and
`formal_some` takes a sample of 4,000 actions of each constructor, because the product of four lists
took 20 GB. Keep those instances out of the other files: with them the learner and the
bound ran for 25 more seconds on `Election` and found nothing more. A step drawn when the session
opened goes away when Lean proves that another invariant excludes its state
(`LeanSpec::ruled_out`). `formal check` prints only the fields that the step changes (`changed` in
`check/report.rs`).

An invariant that induction and the learner leave open gets a proof from a table of states (`Session::by_states`). Keep it after the
learner: a table of 5,120 states and 27 actions takes all its 5 minutes, where the learner needs seconds. `LeanSpec::closing` lists each
reached state with the index of each successor, and prints `unranked` when the walk is not complete. It also prints a trace to each invariant
that fails in a reached state, which becomes a refutation. So the table proves only invariants that hold in it, and a false one blocks no
other. `LeanSpec::closed_proof` proves all the
open invariants in one run with `Temporal.always_of_closed` from `Closed.lean`, so Lean checks the table once. `Table.lean` holds what
`Ranked.lean` and `Closed.lean` share. The check has the time limit of a ranked proof.
