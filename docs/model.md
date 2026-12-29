# How formal writes a model from source code

`formal model <file> <function>` prints a Lean spec that models one function. An agent then adds the properties, and `formal check`
does the rest. The engine is in `rust/formal-code/src/model/`. It reads Go, Python and Rust.

## The rule

A model says what the code does, or **formal** says that it does not know. Three answers follow from this rule:

| Answer | What the spec holds | What it means |
|---|---|---|
| exact | a `code:` line, and no `opaque` | **formal** translated the whole function |
| open | `opaque` functions, and "It calls or holds what formal knows nothing about" | a property of the model holds whatever the unknown parts answer |
| refused | nothing | the command prints the line and the reason |

A wrong model is a defect. A refusal is a gap. When you are not sure what a form means, refuse it.

`formal check` compares an exact model with the real code on many inputs, through its `code:` line. An open model has no such line,
because Lean cannot run an unknown part.

## The files of a language

`languages/<language>/` holds two tables:

- `syntax.scm` maps the forms of the grammar to the forms of the engine. The first pattern that matches wins. Each named child of a
  form needs a capture. A child without one makes the form unknown.
- `language.toml` holds the calls of the library, the types, the operators and the words. It also sorts the constructs that the engine
  does not read yet. A test fails when a construct has no place.

`languages/helpers.lean` holds the Lean helpers. A model contains only those that it uses. `languages/monotone.lean` holds the lemmas
that let Lean follow a function that calls itself through a helper.

Two modules on Lean's path help the models. `Formal.Unicode` holds the tables of letters, recorded from Rust. `Formal.Recursion` holds
the tactic for a function that calls itself.

## What an open model assumes

An unknown part becomes an `opaque` function in Lean. Lean knows its type and nothing else. Each call gets a number
that stands for all the calls before it and for what they got. So two calls of the same function can give two answers, and the answer of
`other::get()` can depend on what `other::set(n)` got. These assumptions are not checked:

- A call of outside code returns or panics. It does not run forever.
- Outside code changes only what it can reach through a `&mut`. A type with `Cell`, `RefCell` or a lock can change behind a `&`. The
  model does not follow such a change inside an outside value.
- A value of an outside type is only an identity. Two equal ones can hold different things at different times.
- Code in `unsafe` keeps the rules of Rust. The model reads `get_unchecked` as an index with a check, so it stops where the index is out of
  range.
- A clone of an outside value equals that value.
- An attribute macro in the table of `language.toml` leaves the function as written.
- The build is the default one of Cargo, on Linux x86-64. When the default features leave the function out, **formal** reads the crate
  with all its features. When those leave it out too, **formal** reads the crate with only the features that a condition asks for. The
  model says which build it describes.
- A value goes away without an effect, except when its type has a `drop` of its own in this code. Then the model runs a step before each
  `return`. The step stands for unknown code that can stop. It runs at the end, also when the value goes away earlier. The value can
  reach another one when its type holds a lifetime, a type parameter, a shared value or a cell. Then each variable that the function
  lends gets an unknown value again before each later use. **formal** refuses the function when the type holds a pointer, or when a lent
  value has no name. A gap that can make such a value also gets the step.
- A lent iterator is the list of what is left of it. **formal** refuses a call that uses it up, except a loop and the calls that take the
  next items.
- An `async` function runs to its end where the code awaits it. A cancelled future has no model.

## References

Rust lets one name at a time change a value, so a model needs no memory:

- A function that takes `&mut T` gives the changed value back beside its answer.
- An answer of type `&mut T` is the value that it refers to, at the time when the function returns. The model says so.
- A field of type `&mut T` holds the value itself. **formal** refuses each use that could lose a change.

## What unknown code can change

- A call of unknown code that receives `&mut v` answers its own answer and the new value of `v`.
- Its answer can also keep a reference to `v`. When the code uses `v` again, Rust itself proves that nothing holds the reference any
  more. When the answer is used in between, that use can change `v` first. Then `v` is loose (`loose.rs`): it gets an unknown value again
  before each later statement that reads it, before the condition of a loop, and before each `return`.
- A use that hides in the same statement as the call has no place for the new value. The whole statement becomes the gap.
- A function with `unsafe` code or a raw pointer gets no loose variables. **formal** refuses it.
- An answer of unknown code can be a `&mut` itself. **formal** follows a write through it (`hidden.rs`) only when every value of that
  variable comes from unknown code. When it can also be a second name for a variable of the function, the use is a gap that changes both.
- An unknown macro can hold a `break`, a `continue` or a `return` for the code around it. Its answer says which one ran.
- A value that the function only compares with whole numbers holds no reference.
- A write into an outside value, such as `o.n = n`, gives the model no new value of `o`. The counter of the calls takes the written value
  instead (`tells` in `asked.rs`). Without this, Lean could prove that `o.sum()` never depends on `n`.

## What can go wrong

These faults gave a wrong model while we wrote the engine. Look for them in each change:

- The code gives an operation a meaning of its own. A type can write its own `Clone`, `PartialEq`, `Ord`, `Deref` or `Default`. Then a
  call of the library runs that code, also inside `contains`, `dedup` or `to_vec`.
- A name means something else here. A module, a macro or an import can hide a name of the library.
- A trait with a bound that **formal** does not know can have a method with the name of a library one.
- A write happens where the engine does not look. Closures, macros, holders of a reference and patterns all write. So does a second name
  for the same place, such as `w` after `let w = q`.
- An operation can panic. Arithmetic on an unknown number is one example.

## The tests

- `formal-code/tests/model.rs` holds one test for each rule. Each refusal has a sample there.
- `tests/fixtures/model/<topic>/` holds code and the exact models of its functions. `formal-cli/tests/model.rs` runs that code and Lean on
  the same inputs, and the answers must match. Add a sample there for each new thing that an exact model can hold.
- `formal-code/examples/model.rs` prints the model of one function. Use it to try a change.

`FORMAL_RECORD_MODELS=1 cargo test -p formal-code --test model each_recorded` writes the recorded models again. Read what moves.

`scripts/library-names.py` makes `library_names` from the sources of the Rust library. Run it again for each new version of Rust.

## Gaps

Each part that **formal** knows nothing about is an `opaque`. Its comment says `gap:` and then shows the code. A model with a gap has no
`code:` line, because Lean gives an `opaque` a default value when it runs, and a comparison would read that value. It has a `filled code:`
line on `<name>.whole` instead, the function without the count of the calls. `formal check` reads that line as a `code:` line when no
`opaque` with a `gap:` is left. Until then it names the gaps. A counterexample that the search finds there rests on one guess at the
gaps. It shows that no proof exists, and it does not show a bug in the code. A function that takes or gives a value of an unknown type
gets no such line.

When **formal** refuses a function, `formal model` writes a spec that holds the whole function as one gap (`gap_in`). It needs the types of
the function. It writes nothing when the answer can refer to a value that the function changes. Never count such a spec as a model
when you measure the coverage: `model_in` still refuses the function.

An unpaired definition fails without a sign, so each one that is left out needs a reason. That comes from *Diffo: Differential Auditing
of Formalizations of Code*, [arXiv 2612.15219](https://arxiv.org/abs/2612.15219).

## What formal does not translate in Rust

**formal** refuses the function, or holds the part as unknown:

- Inline assembly, procedural macros, and a macro that the files at hand do not define. Such a macro is a gap that can return from the
  function, end the loop around it, and change each name it receives. The model assumes that it changes no name that it does not receive, and
  that a name it declares again keeps its type.
- Threads, `spawn`, `select!`, and a future that nothing awaits. Write a state machine for these: `docs/machines.md`.
- The content of a `Cell`, a `RefCell` or a lock.
- A function where a value with a `drop` of its own goes away, when its type holds a pointer or the function has `unsafe` code.
- An iterator that an unknown call moves.
- A trait of the code on a type of the library, when the library has a method of the same name.
- A type that the text alone does not settle.

## Coverage

Count a function only when Lean accepts its model. Give three numbers together: the exact models, the open ones, and those that know
nothing about the whole body. Measure on crates that nobody looked at before.

## Sources

The engine draws on these papers:

- Son Ho, Cédric Fournet, Jonathan Protzenko, Michael Naehrig, Joshua Clune, Patrick Longa, Guillaume Boisseau, Fernando Leal Sánchez,
  Aymeric Fromherz, Antoine Delignat-Lavaud, "Scaling Verification of Cryptographic Software with Aeneas, Rust, and Lean", 2026,
  https://arxiv.org/abs/2609.15648. A model without a memory, and unknown functions beside the known ones. Their unknown functions rest on
  axioms that people review. **formal** allows no axiom, so an unknown answer is an `opaque` function here.
- Daniel Drodt, "A Complete, Formal Semantics for Rust Source Code", 2026, https://arxiv.org/abs/2610.06003. An awaited future runs like a
  call.
- Stephen Ellis, Shuofei Zhu, Nobuko Yoshida, Linhai Song, "Generic Go to Go: Dictionary-Passing, Monomorphisation, and Hybrid", OOPSLA
  2022, https://arxiv.org/abs/2208.06810. One copy of a generic function for each list of types.

These papers describe other ways from Rust to a proof. The engine takes nothing from them:

- František Farka, Carmine Abate, Sven Linker, Sebastian Ertel, "Corten - Foundational Verification of Rust Programs", 2026,
  https://arxiv.org/abs/2609.04372.
- Natalia Klaus, Juan Conejero, Palina Tolmach, "A Rust-to-Lean Verification Pipeline with AI Provers: An Experience Report", 2026,
  https://arxiv.org/abs/2605.30106.
- Matthew Britton, Sasha Pak, Alex Potanin, "Refactoring and Equivalence in Rust: Expanding the REM Toolchain with a Novel Approach to
  Automated Equivalence Proofs", 2026, https://arxiv.org/abs/2601.19207.

Aeneas reads what the Rust compiler produces, so it knows each type and each trait. It needs a crate that compiles, and its own
toolchain. **formal** reads the text of the file. It needs no toolchain, and the same engine serves other languages. In exchange, it has
to refuse what the text alone does not settle.
