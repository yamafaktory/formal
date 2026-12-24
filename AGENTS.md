# formal

## Rust

The workspace is `rust/`, in five crates:

- `formal-code` — what formal reads from the code a spec describes, through tree-sitter: each
  function, the functions of the same file it names, its constants and a digest. One query per
  language in `formal-code/queries/`, held to the samples in `tests/fixtures/code/`.
- `formal-core` — what can be held to a fixture: the cache key, the spec file,
  the hint table, the guide. No files, no Lean, no requests.
- `formal-lean` — where Lean is, how it is confined, and how it is run.
- `formal-service` — what formal does with a proof: screen, check, remember.
- `formal-server` / `formal-cli` — the HTTP surface, and the binary named `formal`.

A large topic gets a folder with one file for each part of it, such as `formal-core/src/lean_spec/`. Its
`mod.rs` holds the main type and names what other crates use. The first line of each file says what the file
is about. The unit tests of a file sit at its end, and `testing.rs` holds what they share.

After every change, from `rust/`:

```sh
cargo fmt --all
cargo clippy --all-targets
cargo test
```

Edition 2024, `clippy::pedantic` denied, lint table in the workspace manifest.
`rustfmt.toml` uses nightly-only options, so formatting needs a nightly rustfmt.

The Lean files formal ships keep to 100 columns and end no line in a space:
the modules in `rust/formal-lean/lean/` and `rust/formal-core/lean/`, `spec/`, `proofs/`
and `lean_project/Warmup.lean`. `scripts/check-lean-format.sh` checks it in the `fmt` job.
The fixtures under `tests/` stay out, because recorded outputs pin their text. Any edit to
`FormalAudit.lean` or `FormalCheck.lean` changes the digest the cache stamps, and any edit to
`Temporal.lean` moves the keys of the specs that import it. Any edit to `FormalWalk.lean`
moves the keys of every walk. So keep their lines short when you first write them. Then no
edit for the format alone moves the cache later.

`formal-lean::env::Env` is where configuration comes from. Read it from there
rather than calling `std::env::var`: setting a variable in a live process is
unsafe in Rust 2024, and every constructor already takes a `resolve(&Env)`.

`formal_core::pystr` exists because the frozen fixtures were recorded from
Python. Its idea of whitespace and of a line boundary is the specification for
anything the cache key touches — reaching for `str::lines` or
`char::is_whitespace` instead is how the keys move. A key of a Lean spec
follows Lean's blanks instead (`lean_text::key_text`): Lean reads a tab, a form feed or a
Unicode space as text, so dropping one would keep a key that must move.

## The files that judge changes

Six things decide whether a change is allowed to land. All are data, and none of
them mention an implementation.

- `tests/conformance/golden/responses.json` — the HTTP surface. 42 steps, status
  codes everywhere including the refusals, bodies where formal writes them.
  Driven by `formal-server/tests/conformance.rs`, which can also judge an
  already-running server:

  ```sh
  FORMAL_CONFORMANCE_URL=http://127.0.0.1:1337 cargo test -p formal-server --test conformance
  ```

  Re-record only deliberately, and read the diff — a line moving in that file is
  a decision, not a detail.

- `tests/fixtures/cache_keys.toml` — the exact digests. Get these wrong and every
  cached proof is silently unreachable: the answers stay correct, they just cost
  a Lean run each, forever.

- `tests/fixtures/hint_corpus.toml` — every hint pinned to its text, and every
  rule in the table reached by a sample.

- `tests/fixtures/drawn/` — the inputs formal draws for one type of each kind. A test fails when
  formal no longer draws one of them, and a new one passes. Record them again only on purpose, and
  read which ones go:

  ```sh
  FORMAL_RECORD_DRAWN=1 cargo test -p formal-lean --test lean each_recorded_input
  ```

- `tests/fixtures/check/` — what `formal check` prints. Each case is a spec with a
  wrong proof, a wrong model, a false property or a missing proof, and its output is
  recorded from a real Lean run. `budget.toml` holds the bytes of all the outputs
  together, and the test fails unless they match. A shorter answer lowers it. Raise it
  only with a reason, because an agent pays for every byte.

- `rust/formal-core/guidance/` — the text formal serves. Its four topic bodies
  are pinned by digest inside `responses.json`, so an edit there moves a golden
  entry and has to be re-recorded on purpose.

## The agent skill

`skills/formal/SKILL.md` is the one text that teaches an agent to use formal, for any
agent that reads the Agent Skills format. `formal guide` prints it, and the binary embeds
it. `formal-cli/tests/budget.rs` holds its spec to `tests/fixtures/check/ring_omega/` and
checks its example with Lean. Keep it neutral: name no agent in it. Check it with
`gh skill publish --dry-run .`.

## Hints

The advice for a failing proof lives in `rust/formal-core/guidance/hints.toml`,
not in Rust. `hints.rs` is only the matcher. When adding a rule:

- Order is the semantics — a general rule placed above a specific one swallows it.
- Add a sample to `tests/fixtures/hint_corpus.toml` that reaches it. A rule with
  no sample fails `every_rule_answers_at_least_one_sample`, which is the only
  thing standing between the table and a rule nobody can ever trigger.
- A rule marked `spec = true` answers only a spec that Lean rejects: `rejection` adds
  its hint to the refusal, and a failed proof never gets it. Its corpus samples say
  `spec = true` too. A refusal that no such rule claims gets no hint.

Lean words a tactic failure differently from tactic to tactic and from version to
version. `[handler.tactic_failed] patterns` lists the wordings it recognises, and
the first match names the tactic. A wording missing from that list sends the
failure to the generic fallback without any test failing. When Lean rewords a
failure, add the new wording there, and record the corpus sample from a real Lean
run, never from memory.

## Specs

A Lean spec says what code must do. `spec/` holds one spec per module of formal's
code, named after it: `spec/Pystr.lean` for `formal_core::pystr`,
`spec/ProofCache.lean` for `formal_core::proof_cache`, and so on. Each
`def <name> : Prop :=` in a spec is a property, and its proof is
`proofs/<Namespace>/<name>.lean`, which declares `theorem <Namespace>.<name>.holds`.

formal checks a spec itself: `POST /session` with `{"spec": path}`.
`formal-core/src/lean_spec/` reads the spec and composes each proof after it. A
header line `import Spec.<Name>` reads `<Name>.lean` from the directory of the spec the
session opens on, for nested imports too.
`LeanSpec::source` is what Lean reads: the imported specs in dependency order, then
the spec, under one header of their real imports. Every cache key digests
`LeanSpec::key_source`: the source without its comments, its trailing spaces and its blank
lines, except inside a string (`lean_text::key_text`). A key that digests a file formal built
from the spec digests it through `key_text` too. The key of a property (`LeanSpec::key`) leaves out
each other property that nothing in the spec names. Lean says where each declaration of type `Prop`
starts and ends, under the imports of the spec and of the proof, and names none that another
constant of the file sits under or uses. `LeanSpec::ranges` builds the file that prints it, and
`Session` asks once for each set of imports and caches each answer under the whole spec. A spec
with one property has nothing to leave out, so `Session` does not ask. A
declaration is left out only when it starts with `def <name>`, holds no `by`, `do` or
`decreasing_by`, and its name appears nowhere else in the spec or in the proof. A name can reach it
only through its text, because the screen refuses a macro or an elaborator. A proof that names such
a property holds under `LeanSpec::proved_key`, which keeps it. `Session` saves a proved property
under both keys, and serves a cached proof only when the key of its own proof finds it.
The
composed file ends with `#formal_holds "<id>"`, which finds `<id>.holds` by name and
requires its type to be the property. Like `#formal_audit`, it is defined in the
`FormalAudit` module (`formal-lean/lean/FormalAudit.lean`). Every check imports it through
`FormalCheck` before the proof, so no notation or variable in the proof can change what it does.
`Checker::check_all_against` composes at the Lean boundary, so the screen, the recovery
chain and the cache all see the proof alone. Each proof text of a spec costs its own
Lean run: one file cannot hold the spec once per proof, so different proofs are never batched. Submissions
with the same text share one run (`by_proof`), which ends with a `#formal_holds` for each, and the second
Lean confirms each. An error on a line of the proof is then the error of each property. A failure of the
second check, and an error on no line of the proof that names the theorem of one property, send each
through a run of its own (`needs_each_alone`). `formal check` gives a property without a file a file in
`proofs/<Namespace>/` that declares its theorem, first the one that declares the most open theorems
(`proof_files`). It tries the next such file when that proof fails, and then its own tactics (`submit`).
`formal check --draft <file>` gives an unfinished proof file one Lean run (`formal_service::draft`) and
prints what Lean rejects in each declaration. `#formal_declared`, in
`formal-lean/lean/FormalDraft.lean`, says where each declaration starts and ends
(`Composed::declared`), so an error outside one gets no name. Lean warns about each `sorry`, so a draft
refuses to run when the file or its spec names `warn.sorry`. It runs Lean cold (`Runner::draft`),
because Lean then checks the theorems of the file in parallel, and it skips the audit and the second
check. So it never says that a property holds. A draft gets the same screen and the same blanked
comments as any proof. `formal check` takes a cached proof only when it knows the proof files of the
property (`reopen_changed`). It knows them when the proof is the text of the only file, or when
`Session::keep_files` marked the same texts together at the last proof. So one of two files that goes
away sends the property back to Lean. A property without any file keeps its cached proof, because a
proof that came through `POST /session` has no file.
`Checker::check_all_against` runs their first checks in parallel instead, on `Runner::lanes`
threads (`FORMAL_LANES`, by default half the hardware threads and at most 4). Then a proof that
failed goes through the recovery chain alone, in the order asked, so its tactics never share the
warm Lean or their time. `Runner::try_problems` replays the proofs of a batch in con-ron on the
same lanes. The lanes count for one check: two requests at once run twice as many Leans.
Once Lean gives a spec's answers, `Sessions::open_spec` runs the files that do not depend on each
other on the same lanes: the separation, the walk and the search, and the mutation when
`Sessions::open_weighed` opens the spec for `formal check`. The evaluation runs alone before them,
because it can fail, and it settles which functions draw no input at their bounds.
On a spec property the recovery chain starts with `LeanSpec::opening`, which unfolds the
property and the spec's definitions. A Mathlib tactic in a file without Mathlib fails the
whole chain, so the chain holds one only when the composed file imports Mathlib.
`formal check` runs the chain on each property that has no proof file.

`lean_text::screened` is the screen of a proof and of a spec. It refuses what `runs_code` finds and
each command of formal's own, because `#formal_maybe` drops the errors of the command after it. A
new command gets a name that starts with `#formal_`, so that the screen refuses it. `cached_proof`
screens a cached proof again, so a new rule also reaches the proofs an older formal kept.
`states_only` refuses `proof_wanted` and its kind in a proof, because Lean reports no error for
them. `warm_command` asks `runs_code` alone, because the files formal writes hold these commands.

A check can print any verdict, because the screen is a list of words. So `Checker::check_batch`
hands each pass of a proof someone sent to `Verifier::recheck`, or a whole batch to
`Verifier::recheck_batch`. `Verifier::check` ends the file with `#formal_export`, which writes the
declarations of the file through Lean's exporter, and `Verifier::verify` does not. `Runner::recheck` gives that text to a second
Lean, which reads the spec alone and runs `#formal_recheck`. Both commands are in
`formal-lean/lean/FormalCheck.lean`. The second Lean takes each name the spec defines from the spec,
replays the rest through the kernel, and requires `<id>.holds` to state the property on the
standard axioms. It never runs proof code, so its warm pool is apart from the one that checks
proofs. `formal check` starts it for the header `""` with the warm Leans of a spec in core Lean.
Without a spec it replays, reads axioms and prints each confirmed theorem's statement with the
proof's own constants it names (`uses`), which `Outcome::proved` and the `proved` field
of the check answer carry. A printed statement pins nothing when `uses` is not empty. `statement` tries
short texts first and longer ones after them, and keeps the first one that Lean reads back as the same
statement (`readsBack`). A hole in that text counts only when it is the proof of a proposition that the
text shows. Each step gets its own budget, so a text never costs the check its time. When no text
reads back, `statement` adds a marker to the longest one. Never show a text without that marker when
Lean did not read it back. `withPlainBinders` first renames each variable whose name is no plain word,
because such a name could forge a part of the statement or hold a tactic that Lean then runs. `withDeclared` adds the
declarations of a proof without compiling them, and with no instance and no notation of the proof.
Keep it so, because Lean could otherwise run a tactic of the proof while it reads the text. `check_batch` fails a
proof that declares a theorem the second Lean did not confirm. In a batch it answers once for each
`Batch<n>`, with a replay of its own. When the second Lean confirms a scope, it prints the full
export of what it confirmed, down to the prelude (`fullExport`). `Runner::independent` replays
that text in con-ron, from the `bin` of Lean's toolchain, and a proof passes only when con-ron
accepts it too. con-ron declines an operation such as `Nat.land` when the export does not hold
`Nat.pow` and `Nat.div` before it, so each export starts with these two (`certificates`).
The warm REPL keeps each export it printed, so the recheck Lean starts again
after 20 checks. A batch gets one second check timeout for each `Batch<n>`. A proof that formal writes from the spec alone holds no
code from anyone else and is not checked again. The cache keeps a verified proof under
`ProofCache::save_trusted`, stamped with the digest of `FormalCheck`, and a proof without that
stamp is checked again. `FormalCheck` declares no keyword but its two commands, because every
check imports it. Every entry is also stamped with the audit module, what `lean --version` says
and the project's `lake-manifest.json`, so an answer holds only under the Lean and the packages
that gave it. A `Runner` keeps the Lean the project pinned when it first asked. The cache asks
`Runner::lean_identity` on its first load or save, and keeps nothing until Lean gives a version.

`formal approve <spec>` writes `<Spec>.lock` next to the spec: the digest of each file in
`LeanSpec::files`, byte for byte, and of each named declaration in them (`formal_core::spec_lock`).
formal's own library and the definitions it adds to a machine stay out, so a new formal moves no
lock. When a lock exists, `formal check`
compares the spec with it before it runs Lean, and a spec that differs exits with code 3 and the
declarations that changed. `scripts/check-specs.sh` stops at any exit code from 2 up.

A spec function that names its code in a `code:` line of its doc comment is compared
with that code. `def <name>.inputs` lists the inputs, and a spec without it is refused.
`LeanSpec::evaluation` builds one file that prints the inputs and the spec's answers.
formal runs it when the session opens and caches the answers per spec text. The caller
runs its code and sends the answers to `POST /session/{id}/compare`. `formal check --run` runs a
shell command for them instead (`Runner::run_code`), in the sandbox. It refuses to run without one
unless `--run-unconfined` or `FORMAL_SANDBOX=off` says so, and it refuses a current directory that
holds one the sandbox hides, such as `/` or the home directory. On Linux, bubblewrap installs the
filter of `formal-lean/src/filter.rs` last. It answers `ENOSYS` where a library then uses another
call (`UNKNOWN`), such as libuv in Lean for `io_uring`, and `EPERM` elsewhere. A shell opens the
filter on descriptor 3 and becomes bubblewrap. So each start reads the filter at its own offset,
which an inherited descriptor would share. When formal cannot write the filter, nothing runs. `libc`
lacks some numbers on some targets, so `filter.rs` writes those itself, and the `musl` job builds
both architectures. The evaluation
prints JSON through `Lean.ToJson`, with a `List Char` as a string.

`LeanSpec::load` reads the code each `code:` line names, from the directory of the spec upward
(`Compared::read`). Its integer constants and their neighbours, and its text constants, seed the
drawn inputs (`FormalDraw.Seeds`). The integer numerals of `<name>.valid`, and of the spec's
functions it calls, seed them too: `formal_numerals%` reads them from the elaborated definition.
It evaluates each closed term of type `Nat` or `Int`, so `2 ^ 63` is a numeral. It keeps the
first 16 and logs how many it left out (`Evaluated::left_out`). It draws none
past 64 bits unless a parameter of the code names a 128 bit type, or a type its query captures as
`@wide` (`Function::wide`). A query captures the parameters of each function as `@parameters`,
because a big integer in the body says nothing about what a caller can pass. The Haskell query
captures a clause as `@body`, because a type annotation in it looks like a signature. Other code, and code
formal could not read, may not hold such an input. A spec that names `Float` gets
`FLOAT_HELPERS`, which draw floats, and the keys of other specs stay where they were. A spec that
defines a type gets `DERIVE_HELPERS`: `#formal_derive <function>` derives what the comparison needs
for each type of the spec that the function's type reaches. It puts the edges and the seeds in the
fields, and draws a recursive type to a depth of 4: `formalArbitrary` bounds the generator of the
type before a type that holds it derives its own. It draws no number past 16 there, because a power
or a list of lists multiplies the sizes. A type that recurses through a list or through a mutual
type gets edges and seeds but no drawn value, because Plausible's generator does not stop
there. A generator that the spec writes itself for a mutual type stays. `#formal_derive` refuses a
function on a type that gets no JSON, and names the type. When Lean rejects the edges or the seeds
of a type of the inputs, it names that type too (`Evaluated::unseeded`), and `formal check` prints
it. So never drop the answer of `tried` there. `tried` turns
`Elab.async` off, because Lean otherwise reports a compile error after `tried` answers.
`Seeded.alone` puts each seed in each position, and `FormalDraw.inputs` asks for it 4 to 32 times,
as many as the part of the type that needs the most (`Edges.passes`). Then it makes up to 32 later
passes (`Edges.later`, `FormalDraw.split`). They put each recursive constructor
(`Edges.recursive`) next to a constant in another type that holds the recursive one. Inside the recursive type itself
they put only the first one there, because all of them took one type of
the tests to 54,929 inputs, past its limit of 20,000. They also fill one of
two equal option or list fields and leave the other empty, in both directions. A new kind of
neighbour belongs in a later pass, because a change to the first passes loses inputs.
No new pass starts once the passes added more than 30 times `FormalDraw.most` different inputs. Each type keeps its
values in plain definitions (`formalValues0`), and its instance only names them. Lean inlines an
instance into each type that uses it, so a long chain of types otherwise reaches the recursion limit.
`FormalDraw.varied` builds one field at a time, so that the file grows with the number of fields and
not with its square. For the same reason `FormalDraw.drawnBy` derives the generator of a structure.
It draws the values that the generator of Plausible draws. `FormalDraw.nestings` counts the lists
that sit in each other. From three on, each level draws from a smaller size, because the lengths
multiply. It does not see a list behind an abbreviation, and it does not add the lists
inside a type with a parameter to those of its argument.
Each pass (`Seeds.beside`) puts the next value of `Edges.beside` in each other position, and nothing
caps those lists. So any rule on what a constant must meet belongs in `Edges.beside`:
- a scalar lists its default, a positive value and a negative one
- a pair or a structure joins the lists of its parts, and one more value has unequal parts
- an option or a list adds its empty value
- a type with several constructors takes a value of each constructor in turn, without the recursive
  ones when it has others
`Seeded.seeded` adds combinations, which `FormalDraw.spread` takes in turn from each position and
`FormalDraw.most` caps. A combination of a pair takes every seed next to one edge before it takes the
next edge.
When a type is recursive, `FormalDraw.edgeType` and `FormalDraw.seedType` run twice, so that a
constant also reaches a value inside another one. The second round keeps the list of the first and
adds to it in as many passes as the type itself needs, or in two when more passes would add more
than twice `FormalDraw.most` values. A last group of passes (`Seeds.sampled`) runs
the first group again from its third pass, when the type has later passes. It takes a sample of each
large list (`FormalDraw.sampled`).
`FormalDraw.share` splits the values of a type over the fields that hold
that type, also in a list or an option. So each value sits in one of them, and the list does not grow
with the number of fields. `serde_json` keeps every digit
of a number (`arbitrary_precision`) and compares numbers as text, so an answer from the code and a
state of a trace go through `same_json`, which compares floats by value. `ENCODING`
prints a `Float` as its bits in a marked string, and `from_lean` reads it back as a number, because
Lean prints `1e-20` as `0`. When Lean cannot evaluate a function with these
inputs, `answer` goes on with `LeanSpec::without_bounds` for that function, the cache remembers
it, for an hour when Lean ran out of time or died, and `code_advice` says so. `Session::pair` searches again without
them when the second model fails there.
Its helper (`NUMERAL_HELPERS`) goes only into the files of a spec that defines a `valid`, so the
keys of other specs stay where they were. `LeanSpec::code_advice` names each function of the same
file the code uses and no spec function compares, and each code formal could not read. A path that
starts at the root or climbs with `..` is not read. Each compare saves its last result, matched
or not, under `LeanSpec::match_key`: the answers key and the digest of the whole file, when the
file still reads the same at the compare. `Session::kept` keeps a match while the file reads
the same. A query captures `@function`
and `@name`, `@use`, `@number`, and `@string` or `@string.quoted`. Where a bare name never reaches a
method, it captures `@method` and `@member` too. It captures each fixed-width integer type as
`@int.i<bits>` or `@int.u<bits>`, and each float type as `@float.f32` or `@float.f64`. Only the
suffixes of a number are read in Rust, by language (`literal` and `is_single`). A type inside
another captured type is dropped, such as the `int` of `unsigned int`.
The evaluation draws the inputs of a function with a `<name>.valid` once. It prints how many `valid`
refuses and at most 1,000 of them, spread over the whole list (`REFUSED`), and Rust picks the
example (`telling`). So this advice costs no second draw, which could take the time that the answers
need. The example holds a constant of the code when one of those inputs does: the largest integer first, then a float, a text,
and 1 or 2 last. Among those it has the fewest zero or empty parts, because `valid` often refuses
these for a good reason. A machine's `run` gets no such count, because its inputs are traces.
`LeanSpec::code_advice` asks for `<name>.valid` when the code names one and the spec has none, and
says so when no evaluated input reaches a bound of one. A
new language needs its grammar crate, a query and a sample in
`tests/fixtures/code/expected.toml`.

`formal check --second <spec>` compares a second model. `LeanSpec::second` pairs the functions
whose `code:` lines name the same code, but a machine's `run`, and refuses a second spec in the
same namespace. It builds one spec of both, which reads each spec file once, with an `example` that
the types of each pair are equal and a property `FormalSecond.<name>` that they answer the same on
each input `<name>.valid` accepts. `formal check` proves those properties in a registry of its own,
because opening a session locks every session of its registry. `LeanSpec::apart` builds the file
that runs both functions of each unproved pair on the drawn inputs and on more, and `Session::pair`
caches its answer, an empty one too, and adds each input where they answer apart to the first
function's inputs. `LeanSpec::match_key` covers the inputs, so a match is kept only for the inputs
it was compared on.

`formal check` opens its session with `Sessions::open_weighed`, which weighs it, and an HTTP
session is not weighed. `LeanSpec::mutation` builds
one more file, which imports `FormalMutate` (`formal-core/lean/FormalMutate.lean`) and runs
`#formal_mutate` on each compared function but a machine's `run`. The command changes one operation or numeral of the elaborated definition at
a time, defines each change as `<f>.formal_mutant_<k>`, and prints whether it gives the function's
answers on the drawn inputs, up to the first input that differs. It
also prints the lints: `/` or `%` on `Nat` or `Int` with an unguarded divisor, and Nat
subtraction. A divisor known to be positive gets no floor mutant, because floor and Euclidean
division agree on it. After the evaluation, `LeanSpec::separation` builds one more file, which
defines the same mutants through `#formal_separate`. For each mutant with the function's answers
on the drawn inputs, it adds the first input of a larger pool that tells the two apart, and names
the mutants no input tells apart (`FormalDraw.separated`). `Session` runs it with 30 seconds, adds
those inputs to the compared ones, and keeps the indices in `Evaluated::same`, which are
`inputs too few`. When the file fails or runs out of time, the session compares the drawn inputs
alone, and caches that answer too, for an hour when Lean ran out of time, so that `--inputs` and
`--answers` see the same inputs within that hour. After it the inputs can change, and a caller who
holds old answers must ask for the inputs again. `Session::pair` keeps its search the same way. The
answers key digests `FormalMutate`, so an edit to it moves the answers. `LeanSpec::weak_search`
searches each property that is not an invariant again with a mutant the inputs tell apart, through
`#formal_weak`, and a property that passes is `too weak`. A search line where Lean reports an
error counts as no search. All three are advice in `Session` and fail nothing. The kernel rejects
most mutants of a recursive function, and those print nothing.

A spec with `def init : <State>`, `def step`, and at least one invariant, liveness or
reachability property in its namespace describes a state machine. When the machine has an invariant,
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
compared function: its inputs are one trace per reached state, from the same walk, and
the evaluation derives `Lean.ToJson` for the spec's types.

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

`LeanSpec::exploration_program` is the same walk as a program. `Runner::compute` compiles and
runs it, and the session runs the interpreter file only when there is no program or the program
fails. Each walk caches its answers under a key of its own.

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

`import Formal.Temporal` resolves to `rust/formal-core/lean/Temporal.lean`, which formal
puts before the spec as it does a spec import. It is part of formal's trusted base: core
Lean, with its rules proved in the file, and every proof that uses it is checked against it.
A `Formal.` import formal does not ship is refused.

A type whose constructors take no argument is an enumeration. When the spec takes a function of one,
quantifies over one or states a stable property (`Machine::listed`), each file that walks the machine starts with
`LISTED_HELPERS` and the list of its values, which Lean proves complete. From that list Lean
compares, hashes, prints and decides functions on the type. A function of `Bool` gets the same. An
enumeration of an imported spec does not. Other specs get no such text, so their
keys stay.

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

An invariant that induction and the learner leave open gets a proof from a table of states (`Session::by_states`). Keep it after the
learner: a table of 5,120 states and 27 actions takes all its 5 minutes, where the learner needs seconds. `LeanSpec::closing` lists each
reached state with the index of each successor, and prints `unranked` when the walk is not complete. It also prints a trace to each invariant
that fails in a reached state, which becomes a refutation. So the table proves only invariants that hold in it, and a false one blocks no
other. `LeanSpec::closed_proof` proves all the
open invariants in one run with `Temporal.always_of_closed` from `Closed.lean`, so Lean checks the table once. `Table.lean` holds what
`Ranked.lean` and `Closed.lean` share. The check has the time limit of a ranked proof.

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

`formal check` proves invariants by induction. `LeanSpec::steps` builds two theorems per
invariant, for `init` and for a step. `Checker::kept` drops the invariants whose theorems Lean
rejects until the rest hold together. `LeanSpec::inductive_proof` is one proof of all of them,
checked in one run with a `#formal_holds` for each. `formal_ground`, in
`formal-lean/lean/FormalGround.lean`, instantiates quantified hypotheses with terms that appear
in the same argument position. `formal_negate` turns a goal with `∃` into a hypothesis that
`formal_ground` instantiates with the variables in scope. The last branch of the chain is for facts that an old fact
proves only through a value it says exists. `formal_guard` splits an `if` below a binder when `simp` rewrote its condition, such as `i < size` to `i < 3`. `split` fails there.
`formal_witness` names the values that the hypotheses say exist, and instantiates the goal with them. It reads the
terms inside a quantified hypothesis too. It leaves out the decision procedures of each `if` (`visit`), because these
hold a term of every sort, and would put each number in each place. For a variable below a bound it also tries 0, the first number of a
range that is not empty, but not in a hypothesis with `∃`, because each such instance multiplies the cases. It gives up past `mostCases` cases. `dsimp only` tidies each goal once before the chain. So the branch that unfolds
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
the search and the learner, are compiled there too. So is `FormalWalk`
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
`#formal_history` in `FormalLearn`. It proposes that a field holds what a step wrote only when the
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
`FormalLearn` infers the sorts of the positions from `step` and the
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

`LeanSpec::search` builds one file that searches each property for a counterexample
with Plausible, one property per line, and reads Lean's answer on that line. The file
defines a `Testable` instance for `∀ x ∈ l`, and draws half of the values of each type
the spec lists `<Type>.samples` for from that list. formal runs it when the session
opens and caches each answer Lean gave. A refuted property stays work. `#formal_searchable`, in
`formal-core/lean/FormalSearch.lean`, gives the search what lets Lean test a property. It runs in
each search file, whose two imports a warm Lean holds.
- It makes a generator for each type the specs define, and keeps a generator the spec writes. For a
  type with parameters, `binders` takes the class of each parameter that is a type, so one
  definition draws `Tree Nat` and `Tree Bool`. `grow` bounds the depth of a type that recurses, also through a list, an
  option, a mutual type or a function. It allows fewer levels when a function multiplies the values.
  A type with three or more lists inside each other draws from a smaller size, because the lengths
  multiply.
- `FormalRefute.Keys` lists the arguments at which a drawn function differs: 0 to 3 and the first 8
  larger numerals of the spec. Each other argument gets one shared answer, so the search misses a
  property that fails only between two of those. A printed function shows its value at those
  arguments and ends in `…`, because a generator of the spec may draw another kind of function.
- It decides each condition the specs define by its body, and keeps an instance the spec writes. A
  condition may take a predicate, when Lean can decide that one (`withHeld`), and may compare values
  of a type parameter (`withEach`). `decideByCalls`
  decides a condition that calls itself: `<name>.formal_calls` unfolds one call at a
  time, so it ends where the definition ends. It is `unsafe`, because Lean does not see that it ends.
  It serves the search alone, where nothing it says becomes a proof.
  `counted` stops a search after 2,000,000 calls or at a depth of 2,000. The calls add up over all
  the decisions of one search, because a condition can loop over another one. Then `#formal_counted`, on the
  line above each search, drops what that search printed and says why.
- An instance that the spec writes wins, also when it needs a class that formal does not assume
  (`lacks`).
- `nesting` counts the lists that sit in each other, also behind the parameters of a type
  (`Lists.above`). A recursive type draws a field from a smaller size only when a generator formal
  made hides a list there (`hidesList`), because the numbers in that field shrink with it.
- `decideMatch` decides a `match` that a property or a condition holds. `compare` gives `DecidableEq`
  to a type that holds a list of itself, which Lean does not derive.
- `tests/fixtures/search/` holds a false property, named `_wrong`, and a true one for each kind.

It declares `<Type>.samples` as a generator right after the type's own, so that a type that holds
the sampled one draws them too. All searches share one Lean run, and Lean prints nothing when it
dies or when its time ends. So `searched` then runs each search in a file of its own on the lanes.
Those runs share the time of one check: each gets its part of what is left, and at least a sixth of
the limit. More than six slow properties for each lane still cost the later ones their answer. A
property alone in its file gets no such run. Beside them, on one more lane, `searched` runs the
whole file on `LeanSpec::bare`, without this command, because the command itself can take the time.
Each property keeps the reason of its own run. `#formal_direct` skips the weak search of a property
that also reaches the function through another definition, because the mutant replaces it only in
the property itself. `SEARCH_HELPERS` decides `∃ z, s = a ++ z ∧ …`, `∃ x z, s = x ++ a ++ z ∧ …`
and `∀ t, b ≠ a :: t`, with proofs. `formal-core/lean/Bounds.lean` decides a quantifier over a range of
`Int` or `Nat`, such as `∃ i, low ≤ i ∧ i ≤ high ∧ …` and `∀ i, low ≤ i → i < high → …`, also inside
another one. The bounds can stand anywhere in the conjunction or among the conditions, and nothing caps
the numbers between them. A walk gets the same file when a property holds a quantifier and a
comparison (`Machine::ranged`). It walks those properties last, because a wide range can take all the
time, and the others then keep their answers. `formal-lean/tests/spec.rs`
requires a search of each property in `spec/`. `read_search` counts only Plausible's own wording as "nothing found". Any other text on
the line is `Answer::Untested`. That, a run at its time limit and a Lean that died reach
`Session::unsearched` with a `NoAnswer`. Such a run is not tried again for an hour under the same
`LEAN_TIMEOUT`. That holds for the goals a failed proof leaves too, but nothing says that their
search was lost.

`formal check` also searches the goals a failed proof leaves. Lean's text of a goal drops the types
of its coercions and numerals, so `LeanSpec::typed_goals` runs the proof again with both printed.
`formal_core::goals` reads the goals from that `unsolved goals` error and binds each hypothesis in
front of the goal. `LeanSpec::goal_search` searches them all in one file, with `autoImplicit` off,
so a name the proof defines makes the line fail rather than become a variable. A goal that Plausible refutes becomes a
`DeadEnd` on `Session::dead_ends`, and `formal check` prints it in place of the hint. A goal whose
text the screen flags is not searched.

`formal-service/tests/spec_sessions/` checks every proof of every spec in `spec/`
through a session, and holds the check to proofs that try to cheat.
`tests/fixtures/cheats/` holds ten cheats from papers, each a false proof that plain Lean accepts.
`formal-lean/tests/spec.rs` runs that evaluation on each spec and compares the Rust with
each answer. A new `code:` line needs a row in the `answer` table of
`formal-lean/tests/support/answer.rs`. The specs use core Lean only.

## Lean

The tests that need Lean do nothing when there is none, so `cargo test` is safe
without it and much slower with it. `formal setup --mathlib` installs what they need:
plain `formal setup` installs Lean and Plausible only, and the tests that import Mathlib
then fail. These tests are the only thing that says formal still checks proofs:

```sh
cargo test -p formal-lean --test lean          # a true theorem, a false one, a hole, a batch
cargo test -p formal-lean --test audit         # the false theorems Lean accepts and formal must not
cargo test -p formal-lean --test warm          # a warm Lean gives the verdict a cold one gives
cargo test -p formal-lean --test confinement   # the sandbox confines what it claims to
cargo test -p formal-lean --test guide_lemmas  # every lemma the guide names still exists
cargo test -p formal-lean --test spec          # the Rust answers what the spec answers
cargo test -p formal-service --test spec_sessions  # every proof of the spec holds, and no cheat does
cargo test -p formal-cli --test budget             # formal check prints what was recorded
cargo test -p formal-cli --test run_code           # formal runs the command that answers for the code
```

CI runs all nine sandboxed, in the five parallel jobs of `lean-suite`: the six `formal-lean`
suites, `spec_sessions`, `budget` with `run_code`, the guards, and the GitHub Action. Each job fails before its tests if Lean
or the REPL is missing, so none of them can pass by skipping. The `lean` job, which the ruleset
requires, passes only when all five passed.

`tests/guards.toml` lists each check that can refuse a proof: the screen, the audit, the second Lean, con-ron
and the cache. Each entry holds an edit that turns one check off, and a test that must fail then.
`scripts/check-guards.py` copies the tree, and each test must pass there first. Then it makes one edit at a time
and runs the test. It fails when the test still passes, and when the text of the edit no longer occurs once in the file.
One edit does not let a bad proof through: a declaration that the kernel refuses also has no export for con-ron.
Its test then fails on the message. A new check that can
refuse a proof needs an entry there. The idea comes from the guard mutation checks of
[Anneal](https://github.com/google/anneal/blob/main/docs/how-anneal-earns-trust.md).

```sh
python3 scripts/check-guards.py                  # all of them
python3 scripts/check-guards.py --only con-ron   # those whose name holds this text
```

A pull request that changes only `site/`, `CHANGELOG.md` and the version line skips the `lean-suite`, `lean`,
`setup` and `action` jobs, and the `test-macos` and `setup-macos` jobs of `macos.yml`.
`scripts/touches-core.sh` decides, and `scripts/touches-core.test.sh` tests it in the
`installer` job. A push to `main`, a release and a failed script run every job.

macOS runs in workflows of its own, so a macOS runner that never comes blocks nothing.
`macos.yml` holds `test-macos` and `setup-macos`. `release.yml` publishes the Linux binaries
and `install.sh`. When it succeeds, `macos-release.yml` builds both macOS binaries from the
tag and attaches them to the same release. When it fails, run it again by hand with the tag.
Until it succeeds, `install.sh` on a Mac fails its download and says that the macOS binary
comes after the Linux ones. `scripts/install.test.sh` tests that message in the `installer` job.

The `lean (action)` job runs the GitHub Action in `action.yml` on `spec/`, with a formal
built from the checkout. The `action` job runs it the way another repository would: it
installs the latest release, sets up Lean through the action's cache, and checks
`tests/fixtures/lean_spec/Demo.lean`, whose properties formal proves on its own. The
`setup` job runs the `formal setup` of the checkout on a fresh machine, then checks
`Demo.lean` and a refuted spec without Mathlib. The action calls
`scripts/check-specs.sh`, which `scripts/check-specs.test.sh` tests with a stub
formal in the `installer` job. Its `answers` command is
`rust/formal-lean/examples/answers.rs`, which shares the answer table with
`formal-lean/tests/spec.rs`.

## Benchmark

`bench/` measures whether formal reduces wrong "verified" claims (#24). It is outside
CI and outside the Rust workspace. `bench/README.md` says how to run it.

- `bench/tasks.toml` lists the tasks, and `bench/vendor/` holds their upstream code.
  Copy a new function from its project at a pinned commit, never write one.
- `bench/hidden/` is what the agent never sees: the seeds and the property tests.
  `uv run bench/bench.py check` must pass after any change there.
- `bench/models/` holds Lean models of vendored functions and the translation bugs
  `bench/translate.py` plants in them. `uv run bench/translate.py check` must pass after any
  change there.
- `bench/protocols/` holds the Lean models of ten specifications of TLAPS-Bench, and the proofs that
  agents wrote for them. `EtcdRaftFull.lean`, `HashicorpRaft.lean`, `IvyTlb.lean` and `OpenAddressing.lean` there are larger,
  and only `kept` includes them without `--only`. Seven more small ones, in `ALONE` of `bench/protocols.py`, run only
  with `--only`. An agent wrote the proofs of the safety of `AtomicBakery` and `AlternatingBit` there, and `spec_sessions` checks them. `bench/protocols_raft_tlc.py` and `bench/protocols_hashicorp_tlc.py` compare the two
  Raft models with TLC. `bench/protocols_tlc.py` compares the others, through a `<Name>Small.lean` when there is one.
  `uv run bench/protocols.py kept` must prove all 45 properties after any change there.
- `bench/ic3syn/` holds the models of the 29 protocols of IC3Syn that the tests do not check. Its README says which
  ones **formal** proves alone. An agent wrote the two proofs in its `proofs/`, and `spec_sessions` checks them. Run each one again with
  `formal check` before you change that table.
- `bench/held_out/` holds three models that were chosen before any run, to see what a change to the learner does elsewhere. Run each one
  again with `formal check` before you change its table. For a new test on unknown models, choose new ones.
- `bench/claims.toml` holds specs that state a requirement and specs that miss part of it.
  `uv run bench/claims.py check` must pass after any change there.
- `uv run --with pytest pytest bench/test_bench.py bench/test_protocols.py bench/test_translate.py` tests the scripts.

## Releases

Every pull request is a release. It bumps `version` in `rust/Cargo.toml` (and
so `Cargo.lock`) as one of its own commits, following semver:

- major — something that worked stops working: a route, a body field or a
  status code in `responses.json`, a CLI command or flag, or a configuration
  variable is removed or changes meaning.
- minor — something new: a route, a command, a flag, a variable, a hint rule.
- patch — everything else: fixes, docs, CI, refactors.

Each release has a section `## <version>` in `CHANGELOG.md`. It says in plain words what changes for a user,
under Added, Changed, Fixed or Removed. Name each removal and what to use instead. Keep each entry on one
line, because the release page shows each line break. A change that a
user cannot notice gets one line. `scripts/changelog.sh <version>` prints the section. The `installer` job runs it
for the version in `rust/Cargo.toml`, so a pull request without a section fails. The release page shows the
same text above the list of pull requests.

Two pull requests open at once both bump from the same base; whichever merges
second rebases and bumps again. Once a pull request merges, run
`scripts/release.sh <version>` on `main` to tag it.

The script runs from a clean `main` that matches `origin/main`, refuses a
version `rust/Cargo.toml` does not already carry, then tags `v<version>` and
pushes the tag. It asks before pushing; `--yes` does not, which a shell with no
input needs. The tag runs `release.yml`, which builds the Linux binaries `install.sh`
downloads and refuses a tag that does not match `rust/Cargo.toml`. `macos-release.yml`
then attaches the macOS binaries.

## Sources

Cite every paper that a change draws on, with its arXiv link. Give the authors, the title, the
venue when there is one, and the link. Write the citation where the work lands: the README of the
fixtures it shapes, the pull request description, and the page of the site that shows it. A paper
with no arXiv version gets its DOI or its venue page, and the citation says that no arXiv version
exists. `tests/fixtures/machines/README.md` lists the papers behind the machines and the learner.

## Commits and pull requests

No `Co-Authored-By` trailer on commits, and no "Generated with Claude Code" line
in pull request descriptions.

Work starts from a GitHub issue. A pull request names the issue it closes with
`Closes #<n>` in its description. Each issue belongs to a milestone, and a milestone
groups the issues of one theme, such as spec handling or the sandbox. A pull request
is still its own release, as the section on releases says.
