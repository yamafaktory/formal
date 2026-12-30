# Changelog

What each version of **formal** changes for the people who use it. Versions before 3.18.0 are on the [release page](https://github.com/yamafaktory/formal/releases).

## 3.37.1

### Fixed

- The macOS binaries of a release no longer stay away when GitHub has no free Mac. A job tries again each hour until both are there.

## 3.37.0

### Added

- `formal model` follows the value behind a `Mutex`, a `RwLock` or a `RefCell` while Rust code holds it. Before, each use of that value was unknown. The locks of `std`, `parking_lot` and Tokio count, and a lock inside a `LazyLock`.
- A model says what the code leaves in each lock that it takes to write: `outside'.left` holds the value before and after. So a spec can state a rule about shared data, such as "the command removes the entry from the index too". An entry `unknown` stands for code that may take a lock and that the model does not follow.
- `formal model` reads a lock that the code takes for one statement, as `m.lock().unwrap().push(1)` or `*m.lock().unwrap() += 1`.
- `formal model` knows `str::from_utf8`, `String::from_utf8`, `drop`, and `range` of a `BTreeMap` or a `BTreeSet`.
- `formal model` follows a loop over `.map(f)` when `f` can stop the program.

### Changed

- In a model with 40 types or more, a type whose content nothing reads holds only an `id`. A model of a large project gets much shorter. For one function it goes from 4541 to 1173 lines.

### Fixed

- `formal model` expands a macro that several files define in the same way.
- `formal model` wrote a spec that Lean refuses when the value of a constant changes a variable inside its block, or when two blocks in a row declare a `mut` variable of one name.
- `formal model` reads a type of the project named `ParseIntError` as that type, and not as the one of the library.

## 3.36.1

### Fixed

- `formal model` gave a wrong model when Rust code writes an `impl` for another name of a type. In `type Q = P; impl T for Q`, it did not see that the methods belong to `P`. Write such a model again.
- `formal model` also overlooked a `drop` when its `impl` names the type through `use K as Q`, or through an alias with two type parameters.
- `formal model` finds a function that needs a feature when nothing else stands in its file.
- `formal model` answers in seconds for a function of a large Rust project. In a project with 13 MB of code, one function took 499 seconds and takes 13 seconds now. **formal** reads only the code that the function can reach, and it uses several cores.
- In a Rust project above 200 KB, a type gets a number in the model when another module has a type of the same name. `Padding` can become `Padding_2`.

## 3.36.0

### Added

- `formal model <file> <function>` writes a Lean spec that models a function of Rust code. Go and Python are at an early stage, and most of their functions do not translate yet. The spec carries the `code:` line, the inputs and their bounds, so `formal check` compares the model with the real code at once. You add the properties.
- When **formal** cannot translate a part of the code, the model holds that part as unknown and the command names it on standard error. A property of such a model holds whatever the unknown part answers. Each unknown part is an `opaque` with a `gap:` in its comment, which shows the code it stands for. Replace each one by a `def`, and `formal check --run` compares the whole function with the code. Until then, `formal check` says that the model is incomplete and names the gaps.
- When no faithful model exists, the spec holds the whole function as one gap, with its types, its inputs and its code. When **formal** cannot read the types either, the command prints the line and the reason, and says how to go on by hand. Rust support is not complete: `docs/model.md` lists what **formal** does not translate.
- `formal model` writes a state machine for a Rust function that starts threads or Tokio tasks, when they share locks, channels or atomics in local variables. `formal check` then tries every order of the tasks and finds lost updates, deadlocks and panics. A function that does not fit gets the usual model, and its comment says why. Most tasks in real crates do not fit yet: `docs/model.md` lists the forms.
- A spec can import `Formal.Unicode`, the letter tables of Rust, and `Formal.Recursion`, which helps Lean accept a function that calls itself. The models that `formal model` writes use both.

### Changed

- `formal check` proves a machine with few states from the table of its states before it starts the learner. A machine that keeps many fields and changes them step by step no longer waits minutes for the learner to start.
- The README is short now. The reference text moved to `docs/guide/`, with one page for each topic, and the website is shorter too.

## 3.35.4

Nothing changes for a user. `bench/hunt.py` runs an agent on two tasks from KiviDB, with and without **formal**. Both were right 6 times out of 6, and **formal** cost 1.7 times as much. `bench/hunts/README.md` has the results.

## 3.35.3

Nothing changes for a user. `bench/hunts/` describes eight benchmark tasks from four real projects, half of them with a real bug. No agent ran on them yet.

## 3.35.2

### Fixed

- The comparison of a state machine with its code no longer skips an action that leads to a known state. **formal** replayed one run for each state, so a wrong `reset` or restart could still give `✓ … matches`. Each listed action now gets a run in each state that the walk reaches before its last depth, up to 100,000 runs, the shortest first. The first check after the update walks each machine again.
- The code of a machine gets more runs: up to 5.5 times as many on seven specs. When `--run` stops at its time limit, lower the `depth` of the spec, list fewer samples or raise `LEAN_TIMEOUT`.
- `formal check` says `<n> runs of at most <k> actions` under a compared machine, and what those runs cover. It said `one run for each of <n> states`.

### Added

- `formal guide machines` asks for a `restart` action when the code keeps data.

### Changed

- The README and the website say that KiviDB fixed the bug that an agent found with **formal**.

## 3.35.1

Nothing changes for a user. `bench/slean.md` compares **formal** on Lean with **formal** on slean, a Lean toolchain written in Rust. slean 1.25.0 is clearly faster in five of nine cases and needs several times the memory. **formal** does not use it.

## 3.35.0

### Added

- `formal setup --doppio` installs [Doppio](https://github.com/leanprover/doppio), a kernel whose own machine code comes with a Lean proof. **formal** then replays in it each proof that con-ron accepts, on Linux on x86-64. A refusal fails the proof. When Doppio gives no verdict, the proof stays verified and `formal check` prints the reason. `FORMAL_DOPPIO=off` turns it off, and `FORMAL_DOPPIO` can name another place for the file.
- `formal status` says whether Doppio is on.

## 3.34.1

### Added

- The README and the website name the first bug that an agent found with **formal** in another project: [kividb#1249](https://github.com/kividbio/kividb/issues/1249). A KiviDB developer confirmed it.

## 3.34.0

### Added

- `formal check` warns about a compared function whose inputs hold a list of steps, such as edits: drawn lists can miss a fault that needs one order.
- `formal check` says on how many states of a machine it compared the code, how long the longest run was, and whether it stopped at its limit of states.

### Fixed

- A compared function named `run` in a spec without a machine got no search for more inputs, no `inputs too few` and no lints. **formal** checks it as any other function now, so a hidden fault can show.

## 3.33.0

### Added

- [`docs/proofs.md`](docs/proofs.md) lists the published models whose properties are proved: each property, who wrote its proof, and how long the check takes. The website shows a short version.
- `bench/held_out` holds hand proofs that each waiting thread of seven more locks enters, for any number of threads: Lamport's bakery, his lock with three bits, his lock with one bit made fair, Knuth's lock, the CLH lock and two locks of Aravind. **formal** checks them, and finds none of them alone.

### Fixed

- `formal check` refused a true proof with `the kernel refuses it: … has already been declared` when the spec and the proof both split on the same `match`. It accepts such a proof now. The first check after this update proves each cached property again.
- The hint for a name that is declared twice blamed Mathlib in each case. It now also says what to do when the spec or the proof itself declares the name.

## 3.32.0

### Added

- A spec can state the measure of a property that says that each thread is served, as `<property>.measure`, and the thread that lowers it as `<property>.helper`. **formal** then writes the proof for any number of threads, and Lean checks it. The README shows an example. With such a measure and ten invariants, **formal** proves that Szymanski's lock serves each waiting thread. With a measure alone, it proves that each transaction of the TLA+ example `Snapshot` ends.
- `formal check` prints `stated measure:` when a stated measure proves nothing. It names the step that breaks the measure on 3 threads, or says why no proof came out.

### Fixed

- The website said that a second kernel replays each passing proof. It replays the proofs that your agent sends, not the ones that **formal** writes.

## 3.31.1

### Added

- `bench/held_out` holds a hand proof that each waiting thread of Szymanski's flag lock enters, for any number of threads. **formal** checks it, and does not find it alone. Nothing changes in the program.

## 3.31.0

### Added

- `formal check` can prove that each waiting thread gets its turn when the thread passes through several phases before that. It reads the phases from the states of a small instance. The spec needs no invariant for this search. So it proves alone that the memory of the TLA+ examples answers each request. The locks in `bench/held_out` that stay open need more than this.

## 3.30.3

### Fixed

- `formal check` now also refutes that each waiting thread gets its turn when the run that shows it is long. Before, it found that run, but its proof failed in Lean, and the property stayed open. With this it refutes the property for the locks of Dijkstra, of Burns and Lynch, and for Lamport's lock with one bit.

## 3.30.2

### Added

- `bench/held_out` holds twelve published models that test how far the search for a measure reaches. **formal** 3.30.0 proves for none of the 8 true ones that each thread is served, and refutes 1 of the 4 false ones. The README there says why. Nothing changes in the program.

## 3.30.1

### Added

- `bench/held_out` holds a hand proof that each waiting thread of Anderson's array lock enters, for any number of threads. **formal** checks it, and does not find it alone. Nothing changes in the program.

## 3.30.0

### Added

- `formal check` finds more facts on its own for the proof that each waiting thread gets its turn. When a definition of the spec names the thread that helps, it proposes that some thread always satisfies it, and that the places before or after that thread hold equal values. Lean keeps those that hold by induction. So Dijkstra's ring needs no stated fact any more.

### Fixed

- With an invariant that you prove by hand and facts that **formal** learns, the proof that each waiting thread gets its turn lost all invariants. It now keeps those that hold by induction.

## 3.29.0

### Added

- `formal check` can prove that each waiting thread gets its turn when a definition `State → Nat → Prop` of the spec names the thread that helps, such as `privileged s u`. It proves this for Dijkstra's ring when the spec states two facts as invariants: where the values change, and that some node holds the privilege. Without these two invariants the property stays open.
- The tactics now try node `0` and the node after each known one, when an invariant says that some node exists. So they prove such an invariant on a ring.

## 3.28.0

### Added

- `formal check` can now refute that each waiting thread gets its turn. It prints a run on which the other threads go on and one thread waits forever. Lean proves that this run refutes the property.

## 3.27.0

### Added

- The search for a measure also counts the phase of the thread that helps. So `formal check` can prove that a turn reaches each waiting thread when idle threads pass it on. The model `Arbiter` in `bench/held_out` shows it.

## 3.26.0

### Added

- `formal check` can now prove that each waiting thread gets its turn, for any number of threads. It guesses a measure and the thread that lowers it on a small instance, and Lean proves the property from them. The README says how to write such a property. **formal** proves it alone for a ticket lock, for the same lock with work inside the critical section, and for a token on a ring. It proves none of the five models in `bench/held_out` that were chosen before any run, so expect many properties of this form to stay open.

## 3.25.13

### Changed

- Nothing changes when you use **formal**, and your cached proofs stay. The learner moved from one Lean file of 1,352 lines into 7 files, one for each topic. **formal** compiles its own Lean modules once more after the update.

## 3.25.12

### Changed

- Nothing changes when you use **formal**. `AGENTS.md`, the guide for people and agents who change the code, is now 17 KB instead of 69 KB. The long explanations moved into `docs/`, one document for each topic.

## 3.25.11

### Changed

- Nothing changes when you use **formal**. The tests that check whole specs with Lean moved from one file of 2,098 lines into one file for each topic.

## 3.25.10

### Changed

- Nothing changes when you use **formal**. The tests that run Lean moved from one file of 3,533 lines into one file for each topic.

## 3.25.9

### Changed

- Nothing changes when you use **formal**. The tests of the sessions and of the checker moved from two files into one file for each topic.

## 3.25.8

### Changed

- Nothing changes when you use **formal**. The code that reads what Lean says moved from one file of 1,309 lines into 6 files, one for each topic.

## 3.25.7

### Changed

- Nothing changes when you use **formal**. The code that checks proofs moved from one file of 1,645 lines into 8 files, one for each topic.

## 3.25.6

### Changed

- Nothing changes when you use **formal**. The code of `formal check` moved from one file of 2,085 lines into 8 files, one for each topic.

## 3.25.5

### Changed

- Nothing changes when you use **formal**. The code that runs Lean moved from one file of 2,300 lines into 9 files, one for each topic.

## 3.25.4

### Changed

- Nothing changes when you use **formal**. The code of a session moved from one file of 3,949 lines into 16 files, one for each topic.

## 3.25.3

### Changed

- Nothing changes when you use **formal**. The code that reads a spec moved from one file of 10,211 lines into 19 files, one for each topic.

## 3.25.2

### Changed

- Nothing changes when you use **formal**. Each check that can refuse a proof now has a test that fails without that check, and CI turns off each one to prove it.

## 3.25.1

### Changed

- **formal** gives up earlier on a machine that it cannot prove. It drops each learned fact that no proof can keep, and does not send it to Lean. `LamportMutex` of TLAPS-Bench stays open and takes 413 s instead of 725 s.
- To build **formal** from source, you now need Rust 1.101. The released programs work as before.
- The released programs hold almost no paths of the machine that built them.

### Fixed

- The learner of **formal** also works fast on a machine that stores messages of several kinds with arguments. Before, it ran out of time on each step.
- **formal** proves both properties of the `SingleLaneBridge` example of TLA+ alone. Before, it chose facts that no proof can keep.

## 3.25.0

### Added

- **formal** learns facts about the length of a list, such as "the buffer never holds more than its capacity". It also learns facts such as "some thread below the count does not wait". With them it proves alone that `BlockingQueue` of TLAPS-Bench never deadlocks.
- The benchmark holds proofs for the safety of `AtomicBakery` and `AlternatingBit` of TLAPS-Bench. An agent wrote them.

### Changed

- A machine that stays open can take longer, because **formal** tries the new facts before it gives up.

### Fixed

- The fast version of the learner now works for a spec that imports `Formal.Temporal`. Before, **formal** used the slow one and did not say so. The safety of `TicketNested` is now proved alone.

## 3.24.0

### Added

- **formal** learns facts that say which node a number of the state names, such as "the source of packet p is node v". With them it proves `LearningSwitchFlood` alone, in 201 s. In the model of that protocol, each node now links to any one node. Before, the links were fixed.
- The benchmark holds a proof for each of the 29 protocols of IC3Syn. **formal** proves 27 alone, and an agent wrote the proofs of `PaxosEpr` and `MongoLoglessDynamicRaft`.

### Changed

- The learner reads the states of long runs faster. **formal** now proves `LearningSwitch` alone, in 62 s.
- An invariant that the earlier kinds of facts do not prove takes longer, because **formal** then tries these new facts too.

## 3.23.3

### Changed

- **formal** learns facts for several open invariants side by side. One machine of the tests with two such invariants takes 34 s instead of 41 s, on a computer with 20 threads. With 4 threads the time stays the same.
- The README names the result on the 29 protocols of IC3Syn, and two times in its text now match the table beside them.

## 3.23.2

Nothing changes in **formal** itself. The website shows the results in a section of their own, has a menu on phones and fits small screens. It also names a new result: **formal** proves 25 of the 29 protocols of IC3Syn alone.

## 3.23.1

### Changed

- **formal** proves properties that do not depend on each other side by side, such as two liveness properties. One machine of the tests takes 26 s instead of 38 s, and its memory peaks at 4.4 GB instead of 3.2 GB.
- **formal** makes fewer attempts that cannot succeed. On a computer with 4 cores, two slow machines of the tests take about 10% less time.

## 3.23.0

### Added

- **formal** learns facts that name a constant of the spec, such as `s.x v0 = 1`. It also learns facts with two unknowns, such as "some node sent this key with some value".
- **formal** proves a step that keeps a fact of the form "there is", when the old fact only says that some value exists.

### Changed

- A kind of learned fact that has nothing to try for a spec now costs no walk of the machine.
- A machine that stays open can take longer, because **formal** tries the new facts before it gives up. `MongoLoglessDynamicRaft` takes 50 s instead of 29 s.

## 3.22.2

Nothing changes for a user. The tests hold **formal** to one more exploit of the Lean kernel, and con-ron refuses it on its own too.

## 3.22.1

Nothing changes for a user. `bench/protocols/` holds seven more small specifications of TLAPS-Bench, with what **formal** proves about each one alone.

## 3.22.0

### Added

- The sandbox on Linux refuses the system calls that Lean does not need, such as `io_uring`, `bpf`, mounts and new namespaces. Code that gets past Lean then reaches less of the kernel. Each start of Lean takes about 1.5 ms longer.
- When root runs **formal**, Lean and `--run` get none of the powers of root.

### Changed

- The command of `formal check --run` runs under the same filter. A command that starts a container, its own namespace or a 32 bit program fails there. `--run-unconfined` still runs it outside the sandbox.

## 3.21.0

### Added

- **formal** learns invariants that compare two numbers of the state, such as `s.m t < s.nextTicket`. It proves the mutual exclusion of a ticket lock this way, without help and for any number of threads.

## 3.20.0

### Added

- **formal** proves an invariant of a small machine from the list of all its states. It tries this last, when the machine has at most 10,000 states and Lean can prove its list of actions complete. Lean then checks each state and each step. Peterson's algorithm needs this for mutual exclusion.
- **formal** refutes an invariant that fails only deep in a small machine, and prints the actions that lead there. The same list of states shows it.

### Changed

- **formal** proves a liveness property of a small machine even when the machine goes deeper than the spec's `depth`. Before, it printed `not settled` and stopped there. On a machine with no end, this second walk adds up to 10 seconds for each such property, and up to 10 seconds more for all the open invariants together.

## 3.19.7

Nothing changes for a user. A README of the tests now records that con-ron refuses three known exploits of the Lean kernel on its own.

## 3.19.6

### Changed

- **formal** proves more protocols alone, mostly elections and votes. It now learns from a guard such as "this node voted for nobody yet" that a node votes once.

## 3.19.5

### Fixed

- **formal** searches more properties over a range of numbers for a counterexample. The range can now be one of `Nat`, as in `∃ l, k ≤ l ∧ l ≤ n ∧ …`. A `∀` over a range can stand inside the property. Before, **formal** said that such a property was not searched.
- **formal** walks a machine whose invariant holds such a range, and gives the shortest run that breaks it. Before, it said that the machine was not walked. A range of billions of numbers can use up the time of the walk, which then takes up to four minutes.

## 3.19.4

### Fixed

- A proof without a spec could hide what it proves. A theorem could give `∣` or `+` a meaning of its own inside the statement, and **formal** printed it as `2025 ∣ n` with an empty `uses`. Lean now reads each printed statement back, and **formal** shows a short text only when it means the same. Otherwise the text shows the hidden types and arguments. When Lean reads no text back, the text says so. A proof of a spec was never affected.

### Changed

- **formal** checks each cached proof again once, because the check behind the cache changed.

### Added

- The tests hold **formal** to ten known ways to cheat in Lean, and to two more exploits of the Lean kernel.

## 3.19.3

### Fixed

- **formal** searches a property for a counterexample when it asks for an integer between two bounds, as in `∃ i : Int, 0 ≤ i ∧ i ≤ n ∧ …`. Before, it said that the property was not searched. A range of billions of integers can use up the time of the search.

### Changed

- `formal check` takes less time on a machine with several unproved invariants, when it may run three Leans or more at once. It then counts the actions that several invariants survive at the same time.

## 3.19.2

### Added

- The benchmark holds the model and the proofs of the hash table of TLC, a specification of TLAPS-Bench. **formal** itself does not change.

## 3.19.1

### Added

- The benchmark holds the model and the proofs of Ivy's TLB shootdown, a protocol of TLAPS-Bench. **formal** itself does not change.

## 3.19.0

### Added

- `formal check` proves liveness under `Temporal.weak` and `Temporal.strong` without an agent, on a machine with at most 10,000 states. A property can mix them with `Temporal.fair`. Lean gets at most 5 minutes to check such a proof, so a machine with many states and many actions can stay open.
- Each release has a section in this file, and its release page shows the same text.

### Changed

- A liveness proof on a large machine can take longer. A grid of 9,800 states takes about 80 s, and took 61 s.

### Fixed

- `formal check` proves `Temporal.eventually` when a run only passes through the goal and leaves it again. Before, it said that the property held on each state and left the proof open.
- A spec can import both `Mathlib` and `Formal.Temporal`. Before, **formal** rejected it with `No goals to be solved`.

### Removed

- `Formal.Temporal` no longer holds `leadsTo_of_checked`, `checked`, `Table` and `row`. **formal** wrote them into its own proofs. If a proof of yours uses them, delete the proof first, because `formal check` may now prove the property alone. Otherwise use `leadsTo_of_ranks`, `leadsTo_of_weak` or `leadsTo_of_strong`.

## 3.18.1

### Fixed

- **formal** no longer rejects a correct proof that reaches `Nat.land`, `Nat.lor`, `Nat.xor` or `Nat.shiftLeft`. The message was `unsupported Nat.div/mod environment`. A proof can reach these without naming them, for example when a step tests `n ∈ list`.

## 3.18.0

### Added

- `Temporal.weak` and `Temporal.strong` state the weak and strong fairness of TLA+, for a group of actions.
- `formal check` searches for a loop that breaks a liveness property under these conditions.
- `Temporal.leadsTo_of_weak` and `Temporal.leadsTo_of_strong` prove `leadsTo` from them.
