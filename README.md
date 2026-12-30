# formal

[![Checks](https://github.com/yamafaktory/formal/actions/workflows/checks.yml/badge.svg)](https://github.com/yamafaktory/formal/actions/workflows/checks.yml)
[![macOS](https://github.com/yamafaktory/formal/actions/workflows/macos.yml/badge.svg)](https://github.com/yamafaktory/formal/actions/workflows/macos.yml)
[![macOS binaries](https://github.com/yamafaktory/formal/actions/workflows/macos-release.yml/badge.svg)](https://github.com/yamafaktory/formal/actions/workflows/macos-release.yml)

*Our goal: to be the default way for coding agents to prove their code correct.*

**Lean 4 specs for any code, written by your coding agent. **formal** finds counterexamples,
walks state machines, and checks and writes proofs. No model, no API key.**

Your agent states in Lean what the code must do. **formal** compares that model with the real code, searches
for counterexamples, and proves what it can. The agent proves the rest. **formal** trusts no solver: Lean's
kernel checks every proof, and a second kernel replays the ones your agent writes.

With **formal**, an agent found [a bug in KiviDB](#a-bug-found-in-kividb), a database compatible with Redis. A KiviDB
developer confirmed the bug and fixed it.

| Guide | Content |
|---|---|
| [Checking a spec](docs/guide/check.md) | `formal check`, the HTTP loop, approvals, the GitHub Action |
| [Writing a spec](docs/guide/specs.md) | the parts of a spec, the comparison with the code, and how much a spec pins down |
| [Models from code](docs/model.md) | what `formal model` translates, and what a model assumes |
| [State machines](docs/guide/machines.md) | invariants, liveness, and traces of a real system |
| [What a result means](docs/guide/trust.md) | what a verdict covers, what **formal** refuses, and the kernels |
| [Results](docs/guide/results.md) | published protocols, and a comparison with Veil and Quint |
| [Running formal](docs/guide/running.md) | the HTTP interface, the configuration, the cache and the sandbox |

## How it works

1. **The agent chooses.** It picks the pure functions of the code, those without side effects, and states what they must satisfy.
2. **The agent writes a spec.** A Lean file holds a model of each function and its properties. `formal model` can write the model.
3. **formal compares.** It runs the code and the model on the same inputs, and names the first input where they differ.
4. **formal checks.** It searches for counterexamples, tries its own tactics, and checks each proof that the agent sends.

Lean checks only the theorem it receives. When a model misreads the code, Lean proves a true theorem about a
different function. Read [What a result means](docs/guide/trust.md) before you rely on a result.

## Quick start

The prebuilt binary runs on Linux and macOS, on x86_64 and arm64:

```sh
curl -fsSL https://github.com/yamafaktory/formal/releases/latest/download/install.sh | sh
formal setup
formal status
```

The script checks the SHA-256 of the download and puts `formal` in `~/.local/bin`. `FORMAL_INSTALL_DIR` sets another
directory, and `FORMAL_VERSION=v1.0.0` pins a release. The Linux binary is static. To build from source, you need a Rust toolchain:

```sh
cargo install --git https://github.com/yamafaktory/formal formal-cli
```

`formal setup` needs `git`. It installs [elan](https://github.com/leanprover/elan), the Lean version manager, then the pinned Lean and
[Plausible](https://github.com/leanprover-community/plausible), a counterexample search for Lean. A spec or a proof
that imports Mathlib needs `formal setup --mathlib`, which downloads several GB.
[Running formal](docs/guide/running.md#installation) gives the details.

## A worked example

The code is `ring.py`:

```python
def wrap(index, size):
    return index % size
```

The agent writes `Ring.lean`. The `code:` line names the code that the model describes, and `wrap.valid` keeps the inputs that
the code accepts:

```lean
namespace Ring

/-- code: ring.py wrap -/
def wrap (input : Int × Int) : Int := input.1 % input.2

def wrap.inputs : List (Int × Int) := [(7, 3), (-7, 3), (7, -3)]

def wrap.valid (input : Int × Int) : Bool := input.2 != 0

def in_range : Prop :=
  ∀ index size : Int, 0 < size → 0 ≤ wrap (index, size) ∧ wrap (index, size) < size

end Ring
```

`answers.py` runs `wrap` on the inputs that **formal** sends. The model is wrong, and **formal** says where:

```
$ formal check Ring.lean --run "python3 answers.py"
· Ring.in_range  no proof: write proofs/Ring/in_range.lean declaring `theorem Ring.in_range.holds : Ring.in_range`
  too weak: no counterexample when Ring.wrap uses `Int.fmod` for `%`
✗ Ring.wrap  differs from ring.py wrap at [7,-3]: spec 1, code -2
  Ring.wrap.valid leaves out 7 of 108 inputs, such as [1,0]: does the code refuse them?
  `%` with no guard that the divisor is not 0
0 of 1 properties hold, 0 of 1 functions match the code
```

Python's `%` takes the sign of the divisor, and Lean's `%` on `Int` does not. A proof about this model would say
nothing about `ring.py`. The agent changes the model to `Int.fmod input.1 input.2` and writes `proofs/Ring/in_range.lean`:

```lean
theorem Ring.in_range.holds : Ring.in_range := by
  intro index size h
  exact ⟨Int.fmod_nonneg_of_pos index h, Int.fmod_lt_of_pos index h⟩
```

```
$ formal check Ring.lean --run "python3 answers.py"
✓ Ring.in_range  verified
✓ Ring.wrap  matches ring.py wrap
  Ring.wrap.valid leaves out 7 of 108 inputs, such as [1,0]: does the code refuse them?
1 of 1 properties hold, 1 of 1 functions match the code
```

The comparison holds the model to the code, on the inputs **formal** compared. The proof holds the property to the
model, for every input.

## Using formal from an agent

**formal** ships an [agent skill](https://agentskills.io), `skills/formal/SKILL.md`, in the
open format that many agents read. The GitHub CLI installs it in your project:

```sh
gh skill install yamafaktory/formal formal --agent <agent>
```

The command needs a recent GitHub CLI. Version 2.106 works. GitHub marks `gh skill` as a preview: the
command may change without notice. `gh skill install --help` lists the
agents. Codex, Cursor, Gemini CLI and others share
`.agents/skills/`.

For an agent that does not read skills, add the following to its instructions file,
such as `AGENTS.md`. `formal guide` prints the same skill:

```markdown
## Formal verification

After you write or change non-trivial pure logic, run `formal guide` and follow it.
Skip it for I/O, wiring, configuration and tests.
```

`formal guide machines` explains how to specify a state machine.

## Features

### Models from code

`formal model <file> <function>` writes the model from Rust code. Go and Python are at an early stage: **formal** translates
about 5% of the functions of Go's standard library, and almost none of Python's. When it cannot translate a part, the model
holds that part as unknown and shows its code after `gap:`. **formal** refuses a function that it cannot model faithfully.

A Rust function that starts threads or Tokio tasks becomes a state machine, when its locks, channels and atomics are local
variables. `formal check` then tries every order of its tasks. Here two threads read a counter and write it back:

```rust
pub fn count() -> u32 {
    let total = Arc::new(Mutex::new(0));
    let other = total.clone();
    let task = thread::spawn(move || {
        let seen = *other.lock().unwrap();
        *other.lock().unwrap() = seen + 1;
    });
    let seen = *total.lock().unwrap();
    *total.lock().unwrap() = seen + 1;
    task.join().unwrap();
    let end: u32 = *total.lock().unwrap();
    end
}
```

The agent adds `counts_both`, which says that the answer is 2. **formal** prints the order that loses an update:

```
✗ Count.counts_both.always  refuted: actions := [Count.Action.main,
 Count.Action.main,
 Count.Action.task_1,
 Count.Action.main,
 Count.Action.task_1,
 Count.Action.main,
 Count.Action.main]
  the invariant does not hold after these actions
```

With `+= 1` under one lock, **formal** proves the property. In most real projects the tasks share a struct instead, and
**formal** still writes the older model with unknown parts. [Models from code](docs/model.md) lists what it reads.

### State machines

A spec can hold a machine: an initial state, actions and a step. **formal** visits each state it can reach and prints the
shortest trace that breaks an invariant. Then it proves the invariants for any number of nodes. When an invariant needs
supporting invariants, **formal** learns them, and Lean proves them together. `Formal.Temporal` states liveness, that something
good eventually happens. [State machines](docs/guide/machines.md) explains each step.

**formal** also holds a machine to a real system. It replays recorded traces, as it does for the Raft library of etcd, or
it runs one sequence of commands for each state, as it did for KiviDB.

### How much a spec says

A spec can pass every check and still say too little. **formal** changes the model one operation at a time and searches for a
property that notices. A line `too weak` names a change that none notices. `formal approve` records the spec that a person read, and a
later change of the spec fails the check until someone approves it. [Writing a spec](docs/guide/specs.md) and
[Checking a spec](docs/guide/check.md) say more.

### In CI

The repository is a GitHub Action that runs `formal check` on each change:

```yaml
- uses: yamafaktory/formal@<tag>
  with:
    specs: spec/*.lean
```

[Checking a spec](docs/guide/check.md#in-ci-the-github-action) lists its inputs.

## Results

- **29 of 29** protocols of [IC3Syn](https://arxiv.org/abs/2605.24619) are proved. **formal** proves 27 of them alone, and an agent proved two.
- **24 of 24** properties of ten smaller specifications of [TLAPS-Bench](https://arxiv.org/abs/2611.02849) are proved, 11 of them by **formal** alone.
- **Four larger specifications** are proved by an agent with **formal**. They are the full Raft of etcd, the Raft of HashiCorp, the TLB shootdown
  of Ivy and the hash table of TLC. The runs took 22 to 41 minutes, at $4.81 to $7.43 each.
- **9 published locks** serve each waiting thread, for any number of threads. An agent wrote these proofs.

[Results](docs/guide/results.md) gives each number with its limits, and [the list of proofs](docs/proofs.md) says who wrote each one.

## A bug found in KiviDB

[KiviDB](https://github.com/kividbio/kividb) is a database compatible with Redis, written in Rust. An agent
wrote a Lean model of its time series commands, with the rules of the Redis documentation. **formal**
walked the model for up to 3 commands, chosen from 18 samples, and reached 2,638 states. It ran one
sequence of commands for each state on KiviDB 1.3.0, built from source at commit `2abf750`.

**formal** printed a sequence where the two differ. `TS.DEL` removes samples from a series. KiviDB still
counted them in the values that a compaction rule computes from that series, such as a sum or a maximum.
The same model matched Redis 8.12.2 on all 2,638 sequences.

The agent reported the bug as [kividb#1249](https://github.com/kividbio/kividb/issues/1249).
A KiviDB developer confirmed it against the code, and merged the fix on 2026-12-27, in
[kividb#1252](https://github.com/kividbio/kividb/pull/1252). It ships with the release after 1.3.1.

This comparison is a test, not a proof: it covers only the sequences that **formal** ran.

## Limitations

- **The agent decides what is checked.** It can misread code, miss properties, or write
  theorems that are true but beside the point. A second model (`--second`) catches some of
  those misreadings, but not one that both models share.
- **Preconditions and assumptions can be wrong.** A proof that rests on a wrong
  assumption is not evidence about your code.
- **Only pure logic.** **formal** excludes side effects by design.
- **Modelling limits.** Floats are modelled as rationals, and strings with structural
  equality. IEEE 754 rounding and reference semantics fall outside the model.
- **It does not replace tests.** **formal** establishes a property for all inputs that
  satisfy the stated assumptions. It does not replace integration or end-to-end tests.
- **The refused words are a list.** Lean and Mathlib can be extended in many ways, and the
  list cannot name every one. Code that gets past the list runs in the first Lean, inside the
  sandbox. The second check stops it from passing a false proof of a spec property. For a
  proof without a spec, such code can change what a theorem states through a definition of its
  own, so read `proved` in the check answer and the definitions each statement `uses`. An
  `example` declares no name, so nothing reports it.
- **Complex proofs can time out.** Raise `LEAN_TIMEOUT` if they do.
- **Mathlib is large.** Its prebuilt oleans take several GB and a few minutes, once,
  during `formal setup --mathlib`.

## Trust

- **Verified** means that Lean's kernel accepted a proof of the stated theorem, from the axioms `propext`, `Classical.choice` and
  `Quot.sound` alone.
- **A match** says that the model and the code agree on the compared inputs. It proves nothing about any other input.
- **formal refuses** a proof that can run code, declares an axiom or uses `sorry` or `native_decide`.
- **A second Lean** and [con-ron](docs/guide/trust.md#an-independent-kernel), a kernel written apart from Lean's, check each proof that your agent sends.
- **A sandbox** confines Lean, through `bubblewrap` on Linux when it is installed, and through `sandbox-exec` on macOS.

[What a result means](docs/guide/trust.md) explains each point.

## Development

From `rust/`:

```sh
cargo +nightly fmt --all       # format: rustfmt.toml uses options only nightly has
cargo clippy --all-targets     # lint: clippy::pedantic is denied
cargo test                     # test
```

The code uses Rust edition 2024. The tests that need Lean skip themselves when there is
none, so `cargo test` is quick without Lean and thorough with it. They need Mathlib too, which
`formal setup --mathlib` installs. Five suites need Lean:

```sh
cargo test -p formal-lean --test lean          # a true theorem, a false one, a hole, a batch
cargo test -p formal-lean --test audit         # the false theorems Lean accepts and formal must not
cargo test -p formal-lean --test warm          # a warm Lean gives the verdict a cold one gives
cargo test -p formal-lean --test confinement   # the sandbox confines what it claims to
cargo test -p formal-lean --test guide_lemmas  # every lemma the guide names still exists
```

CI runs all five inside the sandbox, in one of its parallel Lean jobs, on every push to
`main` and on every pull request that changes more than `site/` and the version. Each job
fails before its tests if Lean or the REPL is missing, so no suite can pass by skipping itself.

Three data files decide whether a change may land:

- `tests/conformance/golden/responses.json` pins the HTTP surface.
- `tests/fixtures/cache_keys.toml` pins the digest that files each cached proof.
- `tests/fixtures/hint_corpus.toml` pins every hint.

See `AGENTS.md` for how to change them.
