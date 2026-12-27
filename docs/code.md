# How formal compares a spec with its code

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
`formal-lean/tests/spec.rs` runs that evaluation on each spec and compares the Rust with
each answer. A new `code:` line needs a row in the `answer` table of
`formal-lean/tests/support/answer.rs`.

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
subtraction. One more lint names a type of the spec with several constructors
that the inputs hold in a list (`STEPS_HELPER`), because a fault that needs one order of steps escapes
the drawn lists. It looks into the structures of the spec too. A divisor known to be positive gets no floor mutant, because floor and Euclidean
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
