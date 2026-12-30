# How formal writes a model from source code

`formal model <file> <function>` prints a Lean spec that models one function. An agent then adds the properties, and `formal check`
does the rest. The engine is in `rust/formal-code/src/model/`. It reads Go, Python and Rust.
Rust is the furthest. On 600 functions drawn from each standard library, it translates 32 of Go's and 1 of Python's.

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

## A large project

`needed.rs` makes a large Rust project small before the engine reads it. It follows the names from the function. An item that no name
reaches goes away. The body of a function more than six calls away becomes a call of `formal_left_out!`, a macro that does not exist.
When the translation reaches one, the answer holds that name, and **formal** starts again with sixteen calls, then with the whole project.
Two rules keep a model right:

- An item never goes away when code can mean it without a word for it. An `impl` of a library type and an `impl` for each type `T` are
  examples. So is a `drop`.
- An `impl` can stand in a macro call, in a `const _` or in the body of a function. `needed.rs` keeps that item as soon as it keeps the type.
- A macro of the project can write an `impl` too. Its call then counts with each type in the call and in the text of that macro.
- A name that `needed.rs` cannot follow keeps the signature of each item of that name. Then the missing body shows in the answer.

`shares.rs` gives each thread some of the items of the text. `Prepared::opened` remembers the last project, because a function that
**formal** refuses comes again for its gap. `Together` holds the state of the translator, so that a copy of it costs nothing until it
changes.

An `impl` can name its type through an alias. `aliased.rs` writes the type itself in its place. When it cannot, the methods of that
type become unknown.

## What an open model assumes

An unknown part becomes an `opaque` function in Lean. Lean knows its type and nothing else. Each call gets a number
that stands for all the calls before it and for what they got. So two calls of the same function can give two answers, and the answer of
`other::get()` can depend on what `other::set(n)` got. These assumptions are not checked:

- A call of outside code returns or panics. It does not run forever.
- Outside code changes only what it can reach through a `&mut`. A type with `Cell` can change behind a `&`. The model does not follow
  such a change inside an outside value.
- The value behind a lock or a `RefCell` can change while the lock is free. So each time the code takes the lock, it gets an unknown value
  of the type that the lock declares (`locks.rs`). While the code holds the guard, the model follows each change of that value. A lock
  that the code takes for one statement, as `m.lock().unwrap().push(1)` does, gets a guard with a name (`temporary.rs`). The model does not
  say that a thread can wait for a lock forever.
- When the code takes a lock to write, `outside'` is a structure, and `outside'.left` has one entry for each time. The entry names the
  lock and gives the value `before` and the value `after`. So a property can say what the function leaves in a lock. `after` is `none` when
  the code moves the guard, when another guard can replace it, when no name holds it, or when unknown code can keep a reference to what it
  holds. The entry `unknown` stands for code here that may take a lock and that the model does not follow: a part of the code that is a gap,
  a poisoned lock, or a call such as `RefCell::replace`. Two locks with one identity are one lock. `formal-cli/tests/locks.rs` compares
  `left` with what the code leaves in real locks.
- `drop(x)` does nothing to a guard, nor to a value that no code of its own ends.
- `BTreeMap::range` stops when the range ends before it starts, as its documentation says. Rust does not stop on a map that never held an
  entry, and the model does.
- In a model with many types, a type whose content nothing reads holds only an `id` (`unread.rs`). Two values with one `id` are the same. A type with few values,
  such as an enum without data, keeps its cases, and a model without gaps keeps every type.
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
- An error value of unknown code holds no way to change a local variable, when a closure of `map_err` only reads that value.

## Threads and async tasks

A Rust function that starts threads or tasks becomes a state machine (`tasks.rs` and `tasks/`). **formal** writes the function again as one
Rust function, `turn`, that runs one task up to its next lock, channel, atomic or join. The same engine translates `turn`, in exact mode only.
The spec then holds one action for each task, so `formal check` tries every order.

The spec comes with two properties. `no_task_panics` says that no task panics. `no_deadlock` says that the function ends or some task can
go on. Add a property of `answer`, the value that the function returns.

| Read | Refused |
|---|---|
| `thread::spawn`, `thread::scope`, `tokio::spawn`, with the code of the task in the call | a task that the code starts by name, or that only one branch starts |
| `Mutex` of `std` and of Tokio, atomics, `mpsc` channels, `join`, `.await` on a task | `RwLock`, `Condvar`, `Barrier`, `try_lock`, `select!`, `join!`, `abort` |
| up to 8 tasks, and a loop with a fixed count that starts them | a count that only a run tells, and `#[cfg]` in the function |
| shared values in local variables | a lock in a field, or a shared value that a call receives |
| a function in a file or in a `mod` | a function in an `impl` or in another function |
| `thread::scope(\|s\| ..)` | `thread::scope(move \|s\| ..)`, and a wait of `std` in an async task |

When a function does not fit, **formal** writes the open model that it wrote before, and the comment of the model says why.

These rules keep the machine right:

- A name such as `Mutex` counts as the one of the library only when the file imports it from there (`paths.rs`).
- Read each operation from the syntax tree, never from its text. A lock call on three lines is the same call.
- What the code computes before a wait can stop the program before that wait, so the step computes it first.
- A step does at most one operation on a shared value, at its start. The end of a lock and the start of a task stay in the step before,
  because they can only help other tasks. That is the reduction of Lipton.
- A statement with two operations is refused, because another task can run between them.
- An ordering other than `SeqCst` is refused, except when the tasks share one atomic and nothing else.
- After a panic no task goes on. Real threads can go on, so a property says nothing about what they do then.
- No task has to run at some time. So the machine proves no promise that something happens in the end.
- A cancelled task has no model. The machine starts from sample inputs, which stand as a `def` in the spec.

`tests/fixtures/tasks/cases.toml` lists every way that each sample can end. `formal-cli/tests/tasks.rs` checks each set with
`formal check`, and it checks that real runs stay inside it. Add a case there for each new operation.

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
- A value that the function only compares with whole numbers holds no reference. The same goes for an answer that ends as a count.
- A change through a local variable reaches every value that can stand behind it (`shared.rs`).
- An index of unknown type on a list, and an operator, a call or a pattern of unknown meaning, is a question to unknown code.
- When a statement has a part that **formal** does not know, only that part becomes the gap where possible. For an `if`, a `match` or a
  loop, that is the head first (`blanks.rs`).
- Unknown code that runs a closure of the function makes no further call after that closure stopped the program (`callbacks.rs`).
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

An unpaired definition fails without a sign, so each one that is left out needs a reason. That comes from Yifeng He, Yinzhe Zhao,
Hao Chen, "Diffo: Differential Auditing of Formalizations of Code", [arXiv 2612.15219](https://arxiv.org/abs/2612.15219).

## What formal does not translate in Rust

**formal** refuses the function, or holds the part as unknown:

- Inline assembly, procedural macros, and a macro that the files at hand do not define. Such a macro is a gap that can return from the
  function, end the loop around it, and change each name it receives. The model assumes that it changes no name that it does not receive, and
  that a name it declares again keeps its type.
- Threads and tasks outside the forms above, `select!`, and a future that nothing awaits. Write a state machine for these:
  `docs/machines.md`.
- The content of a `Cell`, and what a lock or a `RefCell` keeps from one use to the next.
- A function where a value with a `drop` of its own goes away, when its type holds a pointer or the function has `unsafe` code.
- An iterator that an unknown call moves.
- A trait of the code on a type of the library, when the library has a method of the same name.
- A type that the text alone does not settle.

## Coverage

Count a function only when Lean accepts its model. Give three numbers together: the exact models, the open ones, and those that know
nothing about the whole body. Measure on crates that nobody looked at before.

Also count the share of the tokens that the models translate, over all functions with a body. A refused function counts as nothing. On
crates that nobody looked at, that share was 75.0% on 2026-12-30.

## Sources

The engine draws on these papers:

- Federico Poli, Xavier Denis, Peter Müller, Alexander J. Summers, "Reasoning about Interior Mutability in Rust using Library-Defined
  Capabilities", PACMPL (OOPSLA) 2024, https://arxiv.org/abs/2405.08372. What stands behind a shared reference can change at each call that
  is not pure. So **formal** knows nothing of the content when the code takes a lock.
- Son Ho, Cédric Fournet, Jonathan Protzenko, Michael Naehrig, Joshua Clune, Patrick Longa, Guillaume Boisseau, Fernando Leal Sánchez,
  Aymeric Fromherz, Antoine Delignat-Lavaud, "Scaling Verification of Cryptographic Software with Aeneas, Rust, and Lean", 2026,
  https://arxiv.org/abs/2609.15648. A model without a memory, and unknown functions beside the known ones. Their unknown functions rest on
  axioms that people review. **formal** allows no axiom, so an unknown answer is an `opaque` function here.
- Daniel Drodt, "A Complete, Formal Semantics for Rust Source Code", 2026, https://arxiv.org/abs/2610.06003. An awaited future runs like a
  call, and any task can run next. Its fairness of the Tokio scheduler is no part of the machine.
- Kaiwen Zhang, Guanjun Liu, "Petri Nets-based Methods on Automatically Detecting for Concurrency Bugs in Rust Programs", 2025,
  https://arxiv.org/abs/2212.02754. A lock is free or held, a drop frees it, and a join waits for the end of a task.
- Richard Lipton, "Reduction: A Method of Proving Properties of Parallel Programs", CACM 1975, https://doi.org/10.1145/361227.361234. No
  arXiv version exists.
- Son Ho, Jonathan Protzenko, "Aeneas: Rust Verification by Functional Translation", ICFP 2022, https://arxiv.org/abs/2206.07185. A
  function that gives back a `&mut` gets a second function that puts the changed value back.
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
