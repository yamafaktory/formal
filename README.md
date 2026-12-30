# formal

[![Checks](https://github.com/yamafaktory/formal/actions/workflows/checks.yml/badge.svg)](https://github.com/yamafaktory/formal/actions/workflows/checks.yml)
[![macOS](https://github.com/yamafaktory/formal/actions/workflows/macos.yml/badge.svg)](https://github.com/yamafaktory/formal/actions/workflows/macos.yml)
[![macOS binaries](https://github.com/yamafaktory/formal/actions/workflows/macos-release.yml/badge.svg)](https://github.com/yamafaktory/formal/actions/workflows/macos-release.yml)

*Our goal: to be the default way for coding agents to prove their code correct.*

**Lean 4 specs for any code, written by your coding agent. **formal** finds counterexamples,
walks state machines, and checks and writes proofs. No model, no API key.**

**formal** trusts no solver: Lean's kernel checks every proof, and a second kernel replays the ones your
agent writes.

With **formal**, an agent found [a bug in KiviDB](https://github.com/kividbio/kividb/issues/1249), a database compatible with
Redis. A KiviDB developer confirmed the bug and fixed it. [The section below](#a-bug-found-in-kividb)
tells how.

Consider a function that applies a discount. One property states that, for every
non-negative price and every rate, the result lies between 0 and the price. Your agent
states this property as a Lean theorem and writes a proof. **formal** has Lean check the proof and
returns the verdict: verified, or rejected with Lean's first error and a hint.

Your agent writes the specification and its proofs in Lean. **formal** does the rest,
with no model and no API key:

- it checks proofs, in Lean processes that keep Mathlib loaded between checks,
- it retries a rejected proof with an automatic tactic chain, then a Mathlib premise
  search (`exact?`),
- it audits the axioms every accepted proof depends on,
- it caches every proof that passes, and
- it detects when the code changes under a property.

## How it works

Your agent makes three judgements before any Lean run:

1. **Decomposition.** Which parts of the code are pure functions, that is, functions
   without side effects. **formal** does not cover code with side effects, such as database
   calls, HTTP or file access.
2. **Property extraction.** What those functions must satisfy, with explicit
   preconditions and modelling assumptions.
3. **Formalization.** The Lean 4 theorem that states the property.

Then Lean checks the proof. Lean's kernel, the small program at its core, accepts a proof
only as a valid derivation of the stated theorem. Lean checks only the theorem it receives,
however. When the formalization misreads the function, Lean proves a true theorem about a
different function. Read
[What a result means](#what-a-result-means) before you rely on a result.

## Quick start

The prebuilt binary runs on Linux and macOS, on x86_64 and arm64. To install it:

```sh
curl -fsSL https://github.com/yamafaktory/formal/releases/latest/download/install.sh | sh
formal setup
formal status
```

The script checks the SHA-256 of the download and puts `formal` in `~/.local/bin`. It
warns when that directory is not on your `PATH`. `FORMAL_INSTALL_DIR` sets another install directory, and `FORMAL_VERSION=v1.0.0` pins a
release. The Linux binary is static and runs on any distribution.

A release publishes the Linux binaries first. The macOS binaries follow when the
"macOS binaries" workflow succeeds, and the badge above shows its status. Until then, the
script stops on a Mac and says that the macOS binary comes after the Linux ones.

On another platform, or to build from source, you need a Rust toolchain:

```sh
cargo install --git https://github.com/yamafaktory/formal formal-cli
```

`formal setup` installs [elan](https://github.com/leanprover/elan), the Lean version
manager, then the pinned Lean version and
[Plausible](https://github.com/leanprover-community/plausible), a counterexample search
for Lean. It needs `git`. This setup is enough for a spec and its proofs in core Lean, as
in the [worked example](#a-worked-example).

A spec or a proof that imports Mathlib needs one more step:

```sh
formal setup --mathlib
```

This step downloads Mathlib's prebuilt oleans, the compiled Lean modules (several GB).
It also builds the [Lean REPL](https://github.com/leanprover-community/repl), which keeps
Mathlib loaded. Restart a running server afterwards so that it uses the REPL. Both
commands are safe to run again: they skip the steps already done.

The binary carries its own Lean project and creates it under `~/.local/share/formal`. You
do not need to clone this repository. A binary built from a clone keeps its Lean project
and results inside the clone instead.

`formal setup` keeps the Lean that an existing project pins. When that Lean is not the one
the binary ships, `formal setup` and `formal status` name both versions. To move the
project, move it away and run `formal setup` again, then restart a running server. A
server keeps the Lean it started with. The proof cache keeps an answer only for the Lean
and the packages that it was checked under.

**formal** uses an elan already on the system and leaves the shell configuration unchanged.

Start the server:

```sh
formal serve --background   # returns once the server answers, or at once if it already runs
formal status               # … server  http://127.0.0.1:1337 (running)
formal stop
```

## A worked example

This is a real session. Every response below comes from **formal** itself.

**The function.** `ring.py`:

```python
def wrap(index, size):
    return index % size
```

**The spec.** The agent models the function in Lean and states the property. The
`code:` line names the code that the model describes. `wrap.inputs` lists the inputs on
which **formal** compares the two. **formal** adds edge values and inputs that Plausible draws.
Python's `%` raises on a size of 0, so `wrap.valid` keeps the inputs that the code accepts.
Lean's `%` on `Int` looks like the obvious model:

```lean
namespace Ring

/-- code: ring.py wrap -/
def wrap (input : Int × Int) : Int := input.1 % input.2

def wrap.inputs : List (Int × Int) :=
  [(7, 3), (-7, 3), (0, 3), (7, -3), (-7, -3)]

def wrap.valid (input : Int × Int) : Bool := input.2 != 0

def in_range : Prop :=
  ∀ index size : Int, 0 < size → 0 ≤ wrap (index, size) ∧ wrap (index, size) < size

end Ring
```

**The session.** The agent opens a session on the spec:

```sh
curl -s -X POST localhost:1337/session -H 'content-type: application/json' \
  -d '{"spec": "/abs/path/to/Ring.lean"}'
```

```json
{
  "session_id": "ee32e1a0…", "cached": [], "work": ["Ring.in_range"], "complete": false, "stale": [],
  "compare": [{
    "function": "Ring.wrap", "code": "ring.py wrap",
    "inputs": [[7, 3], [-7, 3], [0, 3], [7, -3], [-7, -3], [0, 1], [0, -1], [0, 2], …]
  }],
  "refuted": [], "bounded": [], "not_inductive": [], "inductive_together": []
}
```

The session lists 103 inputs, cut short here. The listed ones come first.

**The comparison.** The agent runs `wrap` from `ring.py` on each input with a short script,
and sends the answers:

```sh
curl -s -X POST localhost:1337/session/$SID/compare -H 'content-type: application/json' \
  -d @answers.json
```

```json
{ "matched": [], "differed": [{ "function": "Ring.wrap", "input": [7, -3], "spec": 1, "code": -2 }] }
```

The answers differ, and **formal** names the first input where they do, so the model is wrong. Python's `%` takes the sign of the divisor.
Lean's `%` on `Int` is non-negative whenever the divisor is not zero. A proof about this
model would hold and say nothing about `ring.py`. The agent changes the model to
`Int.fmod`, Lean's floor modulo, which matches Python:

```lean
def wrap (input : Int × Int) : Int := Int.fmod input.1 input.2
```

In a new session on the corrected spec, the same answers match:

```json
{ "matched": ["Ring.wrap"], "differed": [] }
```

**A first proof.** The proof file leaves the spec out, and **formal** puts the spec before it:

```lean
theorem Ring.in_range.holds : Ring.in_range := by
  intro index size h
  unfold Ring.wrap
  omega
```

```sh
curl -s -X POST localhost:1337/session/$SID/check -H 'content-type: application/json' \
  -d '{"proof_files": {"Ring.in_range": "/abs/path/to/proofs/in_range.lean"}}'
```

```json
{
  "verified": [],
  "recovered": [],
  "failed": [{
    "id": "Ring.in_range",
    "error": "omega could not prove the goal:\na possible counterexample may satisfy the constraints\n  b ≤ -1\n  a ≥ 1\nwhere\n a := size\n b := (index, size).fst.fmod (index, size).snd",
    "line": 4, "col": 2,
    "hint": "`omega` reasons about linear integer arithmetic only — every other subterm is an opaque variable to it, which is why the counterexample it prints mentions terms you expected to have been reduced away.\nLook at the `where` block in the error: if the same value appears under two different names (typically an unreduced projection such as `(a, b).2` alongside the `b` it should have become), omega cannot know they are equal. Reduce it before calling omega — `simp` the projection away, rewrite with the lemma that states the equality, or prove the arithmetic fact as a standalone `have` over the already-reduced form and close the goal with `simpa using` it.\nAdding more hypotheses to omega will not help while the terms remain opaque."
  }],
  "proved": [],
  "remaining": ["Ring.in_range"],
  "complete": false
}
```

**formal** first tried to recover the failed proof on its own, and failed. The error shows
why: `omega` treats `fmod` as an unknown value `b`, so it cannot rule out `b ≤ -1`. The
hint explains this and names three ways out.

**The fix.** The fix takes the last way out. The agent proves each bound as a `have`, with
the lemmas core Lean has for `Int.fmod`, and the two bounds close the goal:

```lean
theorem Ring.in_range.holds : Ring.in_range := by
  intro index size h
  have lo := Int.fmod_nonneg_of_pos index h
  have hi := Int.fmod_lt_of_pos index h
  exact ⟨lo, hi⟩
```

```json
{ "verified": ["Ring.in_range"], "recovered": [], "failed": [], "proved": [], "remaining": [], "complete": true }
```

This check took 0.67 s. The spec and the proof use core Lean only, so Lean loaded no Mathlib.

**Next time.** **formal** stores the accepted proof. A later session on the same spec finds
it in the cache:

```json
{
  "session_id": "1c47f91a…",
  "cached": [{ "id": "Ring.in_range", "description": "", "kind": "spec", "assumptions": [] }],
  "work": [], "complete": true, "stale": [],
  "compare": [{
    "function": "Ring.wrap", "code": "ring.py wrap",
    "inputs": [[7, 3], [-7, 3], [0, 3], [7, -3], [-7, -3], [0, 1], [0, -1], [0, 2], …]
  }],
  "refuted": [], "bounded": [], "not_inductive": [], "inductive_together": []
}
```

The comparison and the proof check different things. The comparison holds the model to
the code, on the inputs **formal** compared. The proof holds the property to the model, for every
input.

## Using formal from an agent

### Tell your agent about it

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

### The loop

`formal serve` offers the checks over HTTP for a long session. It also reads the JSON
[spec file](#the-spec-file) and reports a `stale` id when a function changes.
`formal serve --background` starts it. The server gives its instructions in stages, so an
agent reads the Lean conventions only when it starts to write Lean.

```
GET  /guide                      the workflow and the spec file schema
GET  /guide/extract              how to find pure functions and their properties
     → write formal.properties.json, commit it
POST /session {"spec_file": …}   → {cached, work, stale}
GET  /guide/formalize            how to state a property in Lean, and how to check the statement
GET  /guide/tactics              the proof failures that come up most, and how to avoid them
GET  /guide/machines             how to specify a state machine, its invariants and its liveness
POST /session/{id}/check         {"proofs": {"<id>": "<lean>"}} or {"proof_files": {"<id>": "<path>"}}
     → {verified, recovered, failed, proved, remaining, complete}
     fix the failures, send only those ids again, repeat
POST /session/{id}/compare       {"answers": {"<function>": [...]}}
     → {matched, differed}
POST /session/{id}/trace         {"traces": [[{"action": ..., "state": ...}]]}
     → {allowed, departed}
```

Three things keep the loop cheap:

- **Properties are registered once.** A retry sends only the corrected proof.
- **A failure comes back short.** **formal** returns the first error and a hint, never Lean's
  full output, which for a Mathlib failure runs to thousands of tokens.
- **formal recovers what it can.** Before it reports a failure, it replaces the proof
  with an automatic tactic chain, then with a premise search (`exact?`). On a spec
  property, the chain first unfolds the property and the spec's definitions, and
  introduces the variables. It tries `rfl`, `omega`, `decide`, `simp`, `simp_all` and
  `grind`. When the file imports Mathlib, it also tries `norm_num`, `linarith`, `ring`,
  `positivity` and `nlinarith`. A proof recovered this way appears under `recovered`
  and never goes back to the agent.

### Start from the code: `formal model`

`formal model <file> <function>` writes the model for you, from Go, Python or Rust code:

```console
formal model ring.py wrap > Ring.lean
```

The spec holds the function, its inputs and a `code:` line. Add the properties, then run `formal check` with `--run` to compare the
model with the code. When **formal** cannot translate a part, the model holds it as unknown and the command says which part.
Each such part shows its code after `gap:`. Fill it in with a `def`, and `formal check` compares the whole function with the code.
A Rust function that starts threads or Tokio tasks becomes a state machine when it has one of the known forms. `formal check` then tries every order.
**formal** refuses a function that it cannot model faithfully. [docs/model.md](docs/model.md) says what a model assumes.

### One command: `formal check`

`formal check <spec>` runs the whole loop on a Lean spec in one process, with no server.
It runs the counterexample search and checks each proof it finds at
`proofs/<Namespace>/<name>.lean`. One file in `proofs/<Namespace>/` can also prove several
properties, and Lean then checks it once. When you pass the code's answers, it compares them.
Then it exits. For a property with no proof file, it tries the tactic chain first. A property
the chain proves prints `verified by formal's own tactics`, and the agent writes no proof
for it. It prints one line per property and per compared function, and no log lines. The
exit code is:

- 0 when everything holds.
- 1 when something does not.
- 2 when **formal** cannot run the check: it cannot read the spec, the answers, the traces or
  the spec's lock, Lean rejects the spec or cannot read the actions of a trace, the answers
  name a function the spec does not compare or have the wrong count, or **formal** cannot run
  Lean.
- 3 when the spec differs from the one its lock records. See
  [Approving a spec](#approving-a-spec).

A long proof is easier to write in parts. State its lemmas with `sorry` first, then ask for a draft:

```sh
formal check Ring.lean --draft proofs/Ring/in_range.lean
```

A draft takes one Lean run. It names each declaration that Lean rejects, and each one that still
uses `sorry`. A declaration whose statement Lean rejects shows only its line. When the theorems of a
`mutual` block call each other, Lean reports a `sorry` at the first one, and only when the block has
no error. A draft verifies nothing: only `formal check` without `--draft` does. After an
edit to a proof file, `formal check` checks the file again, even when the cache keeps an older proof
of the property.

On the spec of the [worked example](#a-worked-example), before any proof or answer:

```
$ formal check Ring.lean
· Ring.in_range  no proof: write proofs/Ring/in_range.lean declaring `theorem Ring.in_range.holds : Ring.in_range`
· Ring.wrap  compare: run ring.py wrap on [[7,3],[-7,3],[0,3],[7,-3],[-7,-3]], then pass --answers <file> holding {"Ring.wrap": [answers]}
0 of 1 properties hold, 0 of 1 functions match the code
```

Once the proof and the answers are in place:

```
$ formal check Ring.lean --answers answers.json
✓ Ring.in_range  verified
✓ Ring.wrap  matches ring.py wrap
  Ring.wrap.valid leaves out 7 of 110 inputs, such as [1,0]: does the code refuse them?
1 of 1 properties hold, 1 of 1 functions match the code
```

- `--run <command>` lets **formal** run the code itself. The command reads what `--inputs` writes
  from its standard input, and prints what `--answers` reads. So a match rests on a run that
  **formal** started, and not on a file from an earlier one:

  ```
  $ formal check Ring.lean --run "python answers.py"
  ```

  The command runs in the sandbox. It sees the current directory and the system, and nothing else of
  your home directory. It has no network, and on Linux it writes to a `/tmp` of its own only. When
  the code needs more, such as a database, add `--run-unconfined`. **formal** refuses the command
  when no sandbox can run, and in a directory that holds one the sandbox hides, such as `/` or your
  home directory. The command gets your environment variables. Outside the sandbox, it can go on
  after you stop **formal**. A command can still print answers that the code never gave, so read
  it.
- `--proofs <dir>` reads the proofs from another directory. The default, `proofs`, is
  relative to the current directory, not to the spec.
- `--inputs <file>` writes the inputs of each compared function to that file, as
  `{"<function>": [inputs]}`. A function with many inputs prints only their count.
- A hint that already appeared in the run appears again as `hint: as above`.

A run does more than check proofs, in this order:

1. Each function with a `code:` line gives the spec's answers on its inputs. **formal** compares
   them with the answers you pass with `--answers`.
2. **formal** walks the machine and visits each reachable state once. The walk starts from
   `init`, or from each state where `initial` holds for a stable property. It runs as a
   native program when the spec compiles. A broken invariant comes back with a trace, the
   shortest one when the walk finds it.
3. Plausible searches each property for a counterexample.
4. **formal** tests each invariant that the walk held and nothing refuted for induction. It
   draws states where the invariant holds and takes every action from them.
5. With `--trace`, **formal** runs `step` along each recorded trace and compares the states.
6. Lean checks each proof file. A proof that fails goes through **formal**'s tactics. A second
   Lean, which runs none of the proof's code, checks each passing proof again.
7. For each property without a proof file, **formal** proves the invariants by induction,
   together. It drops each invariant Lean rejects until the rest hold. It tries its tactics
   on each other property, and on a reachability property it tries the walk's trace first.
8. For an invariant still open, **formal** searches for a trace that Lean proves breaks it, when
   the walk did not bound the invariant. At the same time, it learns invariants that Lean
   proves together with it. When the search breaks an invariant, **formal** stops that
   learning, throws it away and learns again without the broken invariant. When no learned invariant suffices, it proves
   that the invariant holds for a number of actions.

A spec that Lean rejects ends the run with exit code 2. Most steps run Lean, and the last
two run it many times, so a spec takes seconds. The cache keeps each answer Lean gave, so a
second run is faster. Its key leaves out comments, blank lines and spaces at the end of a line,
so an edit Lean cannot see costs no Lean run. The cache also keeps which tactic closed each goal
of an invariant's proof, and the next run tries that tactic first, even after an edit. On
`tests/fixtures/machines/Ring.lean`, on an Intel i9-13900H laptop:

| Run | Time |
|---|---|
| Empty cache | 13.2 s |
| Again, nothing changed | 113 ms |
| After a new comment line | 90 ms |
| After an edit to an invariant | 11.5 s |

The key of a property also leaves out the other properties it does not name. Lean says where
each declaration ends, so formal never guesses it from the text. A cached proof that names one
of them holds only while that property stays the same. On `spec/Verifier.lean`, with its 16
proofs in `proofs/`, a run with an empty cache takes 41 s. After an edit to one property,
the 15 other proofs come from the cache and the run takes 25 s. **formal** checks the proofs of
one check in parallel, on half the hardware threads and at most 4 (`FORMAL_LANES`). Checked one
after the other, the 16 proofs take 72 s. Ten lanes take 36 s. A proof that fails goes through the recovery chain after the others, alone, so its tactics
get the warm Lean and the whole machine. The proofs that **formal** writes itself also run in parallel. One that runs out of time there
gets a second run alone.

### Approving a spec

The agent writes the spec, and the agent proves it. An agent that cannot prove a property
can weaken it instead, and the check then passes. A proof says nothing about whether the
spec states what you meant, so a person has to read the spec. `formal approve` records
what that person read:

```sh
formal approve spec/Ring.lean
```

The command writes `spec/Ring.lock` next to the spec. The lock holds the SHA-256 of the
spec file and of each spec file it imports, byte for byte, and one digest per named
declaration. `Formal.Temporal` is not part of it, because the **formal** binary pins that
library. When a lock exists, `formal check` compares the spec with it before it runs Lean.
A spec that differs is not checked, and the run exits with code 3:

```
✗ spec/Ring.lean differs from the spec approved in spec/Ring.lock
  changed: Ring.in_range
  added: Ring.extra
Show the change to whoever approves the spec. Once they approve it, `formal approve spec/Ring.lean` records it.
```

The lock covers helper definitions too, since a changed helper can weaken a property that
uses it. It covers comments as well: the `code:` line of a doc comment chooses the code a
function is compared with. A change outside every named declaration, such as an import, a
`notation` or an `instance` without a name, also fails the check, and the report then says
`changed: text outside the named declarations`. A spec without a lock is checked as before.

The lock cannot stop an agent that runs `formal approve` itself, or that deletes the lock.
It makes either visible: the lock file changes in the diff. CI fails on any locked spec
that changed without a new approval. The idea comes from Anneal, which pins its specifications the same way
([threat model](https://github.com/google/anneal/blob/main/THREAT_MODEL.md)).

### In CI: the GitHub Action

The repository is also a GitHub Action that runs `formal check` on each change. The job
fails when a property is refuted, when a proof no longer holds, when the code no longer
matches its spec or when a spec differs from its lock. Each spec's output goes to the job summary. **formal**'s own CI
runs it on `spec/` like this:

```yaml
- uses: ./
  with:
    formal: rust/target/debug/formal
    specs: spec/*.lean
    answers: rust/target/debug/examples/answers "$FORMAL_SPEC" "$FORMAL_INPUTS" "$FORMAL_ANSWERS"
```

Another repository uses `yamafaktory/formal@<tag>` in place of `./`, and leaves
out `formal` so that the action installs a release.

The action installs **formal** and Lean, then checks each spec. When your specs or proofs
import Mathlib, set `mathlib: true` so that the action installs it too. The action caches
what it installs between runs, keyed on the **formal** version, so only the first run of a
version downloads it. **formal** never runs your
code. For a spec that compares functions with the code, the action runs the
`answers` command you give. That command reads the inputs **formal** writes to
`$FORMAL_INPUTS`, runs your code on them, and writes the answers to
`$FORMAL_ANSWERS` as `{"<function>": [answers]}`. The action skips the command for a
spec that compares no function.

`formal` takes a binary to use instead of a release. `version` picks the release to
install, and defaults to the release of the action's own tag. `proofs` defaults to `proofs`. **formal**'s own `answers` command
is `rust/formal-lean/examples/answers.rs`.

### The spec file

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

### A Lean spec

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

### Invariants without a proof

`formal check` proves the invariants of a machine on its own. It inducts on the list of
actions, with all invariants together, by case on the action. When Lean rejects the initial state
or a step of one, **formal** drops it and tries the rest, until they hold together. A tactic in core
Lean, `formal_ground`, instantiates the hypotheses that quantify, and then `grind` closes the
case. It needs no external solver, and Lean's kernel checks each proof.

An invariant that is not inductive needs supporting invariants. **formal** learns them: it reads from
`step` which positions hold the same kind of value, finds the clauses that are true in each
state a small instance reaches, and picks those that block the bad steps. When those do not
suffice, it also learns clauses that say that some value satisfies a relation. That value can lie at
or below a field. For termination detection on a ring, **formal** learns the invariant of Dijkstra,
Feijen and van Gasteren this way: each node above the token is passive, or some node at or below it
is black, or the token itself is black. When that does not suffice either, it learns clauses that compare two
numbers of the state. For a ticket lock, it learns that two waiting threads never hold the same ticket. After that, it learns clauses that name a constant of the spec,
and, when an invariant says "there is", clauses with two unknowns. Last, it learns clauses that say which
node a number of the state names, such as "the source of packet p is node v". Lean then proves the
clauses together with the invariant. A wrong guess therefore costs time, never a wrong `✓`. The
learned invariants are part of the proof, and **formal** prints them on the run that learns them.
For each kind of clause, a check starts no new learning after one minute. An unsettled search is tried again after an
hour.

The learner runs as a native program. **formal** compiles the spec and the learner with the C
compiler that Lean ships, so the learner needs no extra install. The program runs where Lean runs:
in the sandbox, or outside it on a Linux machine without bubblewrap. When a spec
does not compile, **formal** runs the learner in Lean's interpreter, which is slower and leaves out the last kind of clause. The program
only guesses clauses. Lean still proves each clause that **formal** uses.

The papers behind these clauses:

- Edsger W. Dijkstra, W. H. J. Feijen and A. J. M. van Gasteren, "Derivation of a termination
  detection algorithm for distributed computations", Information Processing Letters 16(5), 1983,
  https://doi.org/10.1016/0020-0190(83)90092-3. We know of no arXiv version.
- Aman Goel and Karem A. Sakallah, "Towards an Automatic Proof of Lamport's Paxos",
  https://arxiv.org/abs/2108.08796. It learns invariants over ordered values.

A relation over any number of nodes is a function such as `Nat → Bool`. For an invariant
that **formal** neither proves nor explores, it searches a small instance of the machine, where
`Nat` stands for a few values. It covers actions over `Nat`, `Int`, `Bool`, `Fin`, options,
pairs and the types the spec defines. A type that a guard compares needs
`deriving DecidableEq`. The search may be wrong about the real machine, so **formal**
reports a trace only when Lean proves that the invariant breaks on it. When it finds none, it
shows up to how many actions, at most 10, it could
prove the invariant, whatever their arguments. The invariant may hold for longer.
[Protocols from other tools](#protocols-from-other-tools) compares **formal** with other tools.

The library is core Lean, in `rust/formal-core/lean/Temporal.lean`. To compile a spec
without **formal**, paste the file in place of the import. **formal** refuses any other `Formal.`
import, and leaves out a `Formal.` or `Spec.` import that a proof repeats.

When the session opens, **formal** also searches for a run that breaks each liveness property. It
checks a property written as `Temporal.leadsTo init step A p q` or
`Temporal.eventually init step A q`, where `A` is `Temporal.fair a`, `Temporal.weak init step group` or
`Temporal.strong init step group`, several of them joined with `∧`, or `fun _ => True`. On the states
the bounded walk reaches, a violation is a loop that meets these conditions and never reaches `q`. With
weak or strong fairness, the property gets no answer unless Lean proves that the list of actions is
complete. It comes back under `refuted`:

```json
{"id": "Live.a_reset_empties_the_count_without_fairness", "counterexample": ["actions := [Live.Action.inc, Live.Action.inc]", "then forever := [Live.Action.inc]"], "issue": "on this fair run, what the property promises never comes"}
```

A property that held comes back under `bounded` only when the walk reached every state its
actions lead to, and `formal check` prints `held in all <n> states the machine reaches`. A
walk cut at its depth gives no answer, since the loop may lie past it. `formal check` then still tries the
proof below, whose own walk goes past that depth. A fair action that
`<Action>.samples` leaves out also gives no answer, since the walk never takes it. In both
cases `formal check` prints `not settled` under the property, unless it proves the property. Any other shape is left to its
proof.

`formal check` then tries to prove a property that held, when the machine has at most
10,000 states. It gives a rank to each state that still waits for `q`, and names one fairness
condition that helps there. No action raises the rank before `q` holds. An action that keeps the rank
keeps the condition too.

- **`Temporal.fair a`** helps when `a` lowers the rank or reaches `q`.
- **`Temporal.weak`** helps when its group can act in each state of the rank. A step of the group lowers
  the rank or reaches `q`.
- **`Temporal.strong`** helps in the same way, but its group may be unable to act in some of the states. These
  states get a second rank and a second condition, which lead to a state where the group can act. A second
  strong condition can need a third rank, and so on.

The ranks come from the graph of the walk. States that reach each other without `q` share a rank. Some
condition fails on each loop among them, since otherwise a fair run could avoid `q` for good. So such ranks
exist for each property that held, with any number of conditions. A state gets no
such proof yet when it holds a subtype, a function on a type other than
`Fin n`, `Bool` or an enumeration of the spec, or an inductive
type with a function in one of its constructors.

**formal** writes the table of states and ranks into the proof, with `Temporal.leadsTo_of_checked`. That rule proves
`Temporal.checked` correct, and Lean's kernel runs this function over the table by `decide +kernel`.
Both are in `rust/formal-core/lean/Ranked.lean`. Only these proofs contain that file, so it slows down no other check.
On a grid of 9,800 states, a run with an empty cache takes about 80 s on an Intel i9-13900H laptop.
Lean gets at most 5 minutes to check the table, so a machine with many states and many actions can stay open.
Before 3.19.0, `Formal.Temporal` held `leadsTo_of_checked`, `checked`, `Table` and `row`. The
[changelog](CHANGELOG.md) says what to use instead.

**formal** also proves some properties of each thread, for any number of threads. A ticket lock that serves each waiting thread is one
example. Write such a property in this form:

```lean
def non_starvation : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .waiting) (fun s => s.pc t = .critical)
```

Here `begun n` is the start with `n` threads, and `moves u` holds the actions of thread `u`. The spec also needs an action that takes the machine from `init` to
`begun n`. `start n` is one. **formal** looks for a
number that says how far the waiting thread is from its goal, and for the thread that brings it closer. It guesses both on an instance with
3 threads. Lean then proves that they work for each number of threads, or the property stays open. The search knows few kinds of
numbers, so many properties of this form stay open.

You can state that number yourself, as `<property>.measure`. This spec gives each phase the number of steps that are left, and adds them up
over all threads:

```lean
def left : Phase → Nat
  | .ready => 2
  | .working => 1
  | .done => 0

def finishes.measure (_ : Thread) (s : State) : Nat :=
  Temporal.total (fun u => left (s.pc u)) s.n
```

A measure takes the waiting thread and the state. It is a `Nat` or a tuple of them, and in a tuple the first number counts most. Each step
that changes the state must lower it while the thread waits. When some steps leave it equal, also state the thread that lowers it, as
`<property>.helper (t : Thread) (s : State) (u : Thread) : Prop`. Facts that the proof needs are normal invariants of the spec.
Without a helper, a field of the state must give each thread a phase from an enumeration.

**formal** first tries the measure on the instance with 3 threads. When a step breaks it, `formal check` prints that step, with the
state and the numbers before and after. Otherwise it writes the proof for any number of threads, and Lean checks it. When Lean
accepts no proof, the property stays open and `formal check` says so. The measure itself proves nothing and needs no trust.
From such a measure and ten invariants, **formal** proves that
[Szymanski's lock](bench/held_out/stated/SzymanskiFlag.lean) serves each waiting thread, in about two minutes. For the
[transactions of a TLA+ example](bench/held_out/stated/Snapshot.lean) it needs the measure only.

The same instance can also refute such a property. **formal** looks for a run on which each thread acts when it can, but one thread waits
forever. It prints the run only when Lean proves that the run refutes the property.

An invariant can get a proof from a table of states too. **formal** tries it last, on an invariant that neither induction nor the
learned invariants prove. The machine needs at most 10,000 states and a list of actions that Lean proves complete. **formal** writes each
state that the machine reaches into the proof. Lean's kernel then checks that the invariant holds in each of them, and that no action
leaves the table (`rust/formal-core/lean/Closed.lean`). It gets at most 5 minutes for that. When an invariant fails in one of the states, **formal**
refutes it with the actions that lead there. Peterson's algorithm has 58 states, and
**formal** proves its mutual exclusion this way.

The ranks follow these papers:

- Pascal Berrang, Mirco Giacobbe, Jacob Swales and Xiao Yang, "Zero-Knowledge Model
  Checking", https://arxiv.org/abs/2605.00487. A ranking function there is the certificate
  that a liveness property holds.
- Jianan Yao, Runzhou Tao, Ronghui Gu and Jason Nieh, "Mostly Automated Verification of
  Liveness Properties for Distributed Protocols with Ranking Functions", POPL 2024,
  https://par.nsf.gov/biblio/10477169. It has no arXiv version.
- Raz Lotan, Neta Elad, Oded Padon and Sharon Shoham, "Verifying First-Order Temporal
  Properties of Infinite-State Systems via Timers and Rankings",
  https://arxiv.org/abs/2601.13325.
- Jingyu Ke, Boxuan Liang, Jingyang Li and Guoqiang Li, "Vigil: Scalable Deductive Liveness Verification for RTL",
  https://arxiv.org/abs/2612.16181. A model writes the ranking there, and the checker returns the step that breaks it.
- Lara Bargmann and Heike Wehrheim, "Towards Proving Liveness on Weak Memory", https://arxiv.org/abs/2602.19609. Its
  rule for any number of threads also takes a ranking that a person states.
- E. Allen Emerson and Chin-Laung Lei, "Modalities for Model Checking: Branching Time Logic
  Strikes Back", Science of Computer Programming 8(3), 1987,
  https://doi.org/10.1016/0167-6423(87)90036-0. We know of no arXiv version. The inner ranks
  follow its search, which removes the states where a strong condition can act.
- A. Baanen, A. Bentkamp, J. Blanchette, X. Généreux, J. Hölzl and J. Limperg, "The
  Hitchhiker's Guide to Logical Verification", 2025 Desktop Edition, §10.8,
  https://lean-forward.github.io/hitchhikers-guide/2025. It has no arXiv version.

When the session opens, **formal** also searches each property for a counterexample with
Plausible. A false property comes back under `refuted`, with the value of each variable
and the statement that fails. For this false property in a spec with the namespace `Demo`:

```lean
def double (n : Nat) : Nat := n + n

def double_odd : Prop := ∀ n, double n % 2 = 1
```

the session answers:

```json
"refuted": [{"id": "Demo.double_odd", "counterexample": ["n := 0"], "issue": "0 = 1 does not hold"}]
```

The property stays under `work`. Fix the spec, and open the session again. A property the
search cannot test refutes nothing, and its proof decides it. Random values rarely hit a
rare input, so a spec can list values for a type, as `def <Type>.samples : List <Type>`.
The search then draws half of the values of that type from that list. `spec/Pystr.lean`
lists its `alphabet` as `Char.samples`.

A hypothesis of a property can also fail on each input the search draws. The session then
names the property under `vacuous`, and `formal check` prints `maybe vacuous` under it.
Hypotheses that contradict each other prove anything, so a part of a property behind them
proves nothing. A rare input gives the same answer, and so does a case split joined with
`∧`. So the line is advice and fails nothing.

The search can also give no answer: Lean runs out of time, dies, or cannot test the property. The
session names the property under `unsearched`, with the reason. `formal check` prints
`not searched for a counterexample` under a property whose search ran out of time. For another
reason, it prints that line only when no proof and no walk looked at the property. formal tries a
search that ran out of time again after an hour, or at once when you change `LEAN_TIMEOUT`.

### How much the spec pins down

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

### A model held to a real system

[etcd-io/raft](https://github.com/etcd-io/raft) is a Raft library in Go. `tests/fixtures/etcd_raft/`
holds a model of its leader election and 17 traces recorded from the scenarios that the library
tests itself with. **formal** proves that the model never has two leaders in one term, for a cluster
of any size, and the model allows each trace:

```
$ formal check EtcdElection.lean --trace traces.json
✓ EtcdElection.one_leader.always  verified by formal's own tactics
  maybe vacuous: on each input the search drew, a hypothesis failed
…
4 of 4 properties hold, 17 of 17 traces allowed
```

The property is not vacuous: the random search drew no state with a leader, but each trace reaches
one. The proof covers the model, and the traces cover those 17 runs. Neither proves the Go code.
The model leaves out log replication and the pre vote, and the 11 scenarios that change the cluster
are not checked.

A second model, `EtcdRaft.lean`, adds log replication. Its proof states that no two leaders share a
term at once, and that no two nodes disagree on an entry both committed, for a cluster of any size.
An agent wrote the proof, 1,786 lines. **formal** alone proves the property only for runs of one action.
It checks the proof and 15 recorded traces in about 30 seconds on an Intel Core i9-13900H:

```
$ formal check EtcdRaft.lean --trace log_traces.json
✓ EtcdRaft.safe.always  verified
  maybe vacuous: on each input the search drew, a hypothesis failed
…
1 of 1 properties hold, 15 of 15 traces allowed
```

One of those traces first departed. It showed that the model was too strict about what a follower may
commit after a change of leader, so the model and its proof changed.

In this model an entry is only the term of its leader, so a wrong command in an entry passes. The
model has no messages, no restart and no disk. `tests/fixtures/etcd_raft/README.md` lists each limit.

To do the same for your own system:

1. Record each event of the system with the state after it. One added test file does it for etcd.
2. Turn each event into an action of the model, as `convert.py` does in Python.
3. Run `formal check <spec> --trace <file>`. For a trace that departs, **formal**
   names the first step where the states differ.
4. Plant a mistake in a trace and check that **formal** rejects it. Six such traces are in
   `wrong.json`.

[The README of the example](tests/fixtures/etcd_raft/README.md) gives the commands and the papers.

### A bug found in KiviDB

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

### Other tools: Veil and Quint

[Veil](https://github.com/verse-lab/veil) verifies protocols inside Lean, and
[Quint](https://github.com/quint-co/quint) is a specification language with several checkers. This
table says what their documentation and papers said on 22 December 2026, for Veil 4.36.0 and Quint
0.35.0. We ran neither tool for it. A model check covers one size of the system, in all three tools.

| | **formal** | Veil | Quint |
|---|---|---|---|
| A safety property for any number of nodes | proved by its own tactics, or by a proof your agent writes | proved through an SMT solver, or by a Lean proof | proved through Veil, or by a Lean proof |
| Supporting invariants | found by its own learner, or written by you | found by `#updr`, or written by you | found by Veil with `--synthesize-invariant`, or written by you |
| Liveness | checked on every reachable state. Small machines are proved without help. For any number of threads, a proof comes from a measure that **formal** guesses or you state, or from your agent | model checked, or proved in Lean. The checker, Lasso, is itself proved correct in Lean | model checked, or proved in Lean through Veil |
| What a proof trusts | Lean's kernel. A second kernel also replays each proof that your agent sends | the solver for its automatic checks, by default. An option replays them in Lean. A Lean proof needs the kernel alone | the solver for an inductive invariant. A proof file may rest on Lean's standard axioms alone, unless `--trust-smt` allows the solver. Quint's parser and its translation are trusted too |
| Published results | the machines below, the safety of two full Raft specifications, etcd's and HashiCorp's, the TLB shootdown of Ivy with its liveness, the hash table of TLC, and ten smaller specifications of TLAPS-Bench, for any number of nodes. An agent wrote the proofs of both Rafts, of the shootdown and of the hash table | InVeil, an agent on top of Veil, proves all 92 tasks of TLAPS-Bench that hold and finds three violations. The safety of both Raft specifications is among them | two-phase commit for any number of participants, and four large models that Veil checks in 29 to 81 s once compiled |
| Real code against the model | a trace from any language, or the answers of a function | not in the tool. The paper names verified implementations as the next step | Quint Connect runs Rust code along traces of the model, and other projects read those traces from Go, C++ and Java. The documentation plans a page on recorded traces |

InVeil covers far more specifications: all 92 tasks, where **formal** has shown fourteen specifications.
**formal** trusts no solver, and it holds a model to traces that a real system records.

- Yueyang Feng, Qiyuan Zhao, Dipesh Kafle, George Pîrlea, Vasilii Nesterov, Riyaz Ahuja, Linard
  Arquint and Ilya Sergey, "Efficient Multi-modal Verification of Distributed Protocols",
  https://arxiv.org/abs/2612.22330.
- Arbenit Kamberi, Qiyuan Zhao and Ilya Sergey, "Lasso: Fast Verified LTL Model Checking with
  Fairness Assumptions in Lean", draft, https://verse-lab.org/papers/lasso.pdf. No arXiv version is
  known.
- Gabriela Moreira, "Specify with Quint, prove with Lean", https://quint.sh/posts/quint-and-lean.
- Quint, "Model-based testing", https://quint.sh/docs/model-based-testing.

### Specifications of TLAPS-Bench

[TLAPS-Bench](https://github.com/specular-org/TLAPS-Bench) collects TLA+ specifications with the
theorems they must satisfy. We chose ten of the smaller ones before any run, and wrote Lean models of
them. Each model reaches as many states as TLC finds at each depth of the same small instance.

- **formal** alone proves 11 of the 24 properties. One of them says that two-phase commit refines
  transaction commit. Another is termination detection on a ring, for which **formal** finds
  Dijkstra's invariant.
- An agent that uses **formal** proved the other 13, in one run for each model. The five runs took 158
  to 442 s each, and $2.41 together.
- We changed the learner after we saw what it missed on these models.
- The ten include Lamport's distributed lock, a cache coherence protocol and two Byzantine consensus
  protocols. The proofs hold for any number of nodes.

These ten do not compare **formal** with InVeil, which reports results on the whole benchmark.

Four larger specifications can be set side by side: the full Raft of etcd, with eight safety properties,
that of HashiCorp, with six, the TLB shootdown of Ivy, with one safety and one liveness property, and the
hash table of TLC, with five safety properties. Alone, **formal** proves none of them. An agent with **formal** proved
all of them. The InVeil rows come from [its paper](https://arxiv.org/abs/2612.22330).

| | Agent time | Cost | Main model |
|---|---|---|---|
| etcd's Raft, **formal**, two runs | 41 min and 27 min | $7.43 and $5.44 | Claude Opus 5.6 |
| etcd's Raft, InVeil | 2 h 10 min | $21.48 | Claude Opus 5.5 |
| HashiCorp's Raft, **formal**, one run | 27 min | $6.03 | Claude Opus 5.6 |
| HashiCorp's Raft, InVeil | 2 h 32 min | $42.38 | Claude Opus 5.5 |
| Ivy's TLB shootdown, **formal**, one run | 26 min | $5.60 | Claude Opus 5.6 |
| Ivy's TLB shootdown, InVeil | 1 h 10 min | $19.52 | Claude Opus 5.5 |
| TLC's hash table, **formal**, one run | 22 min | $4.81 | Claude Opus 5.6 |
| TLC's hash table, InVeil | 1 h 21 min | $17.38 | Claude Opus 5.5 |

The language models and the machines differ, and InVeil's agent had helper agents. So these numbers do
not say how much of the gap comes from the tools.
[The report](bench/protocols/README.md) gives each result, what the results do not say, and the
commands.

- Qian Cheng et al., "TLAPS-Bench: Formally Proving Correctness of Real-World System Specifications
  with TLA+ Proof System", https://arxiv.org/abs/2611.02849.

### The 29 protocols of IC3Syn

[IC3Syn](https://arxiv.org/abs/2605.24619) finds the inductive invariants of a protocol with a language
model. Table 1 of its paper covers 29 distributed protocols. We wrote Lean models of them, and **all 29 are proved**.
**formal** proves **27 of the 29** alone, without an agent. An agent wrote the proofs of `PaxosEpr` and
`MongoLoglessDynamicRaft`, and **formal** checks them. [The table](bench/ic3syn/README.md) gives the time for each protocol.

- Weining Cao, Guangyuan Wu, Yuan Yao, Hengfeng Wei, Taolue Chen and Xiaoxing Ma, "Synthesizing Inductive
  Invariants for Distributed Protocols via IC3 and Large Language Models", https://arxiv.org/abs/2605.24619.

### Locks that serve each waiting thread

A lock can keep its threads apart and still let one of them wait forever. For nine published locks, the models in
[`bench/held_out`](bench/held_out/README.md) state that each waiting thread enters, for any number of threads: Lamport's bakery, his lock with
three bits, his lock with one bit made fair, Knuth's, Szymanski's, Anderson's, the CLH lock and two of Aravind. An agent wrote these
nine proofs, and **formal** checks them. It finds none of them alone. For Szymanski's lock it writes the proof itself when the spec states a measure.

[The proofs that formal checks](docs/proofs.md) lists each proof of these models, of TLAPS-Bench and of IC3Syn. It says who wrote it and how long the check takes.

### Protocols from other tools

`tests/fixtures/machines/` holds eleven protocols that other tools also check. Six come
from Veil, four from the Endive collection, and TokenRing from Veil's liveness examples.
**formal** proves every property of each one with its own tactics, except TokenRing. An agent
wrote the TokenRing proof, and **formal** checks it. One property of BuggyCircularBuffer is false and comes back refuted. Each time is the median of three
runs of `formal check` with an empty cache, on **formal** 3.24.0 and Lean 4.37.0, on an Intel i9-13900H laptop with 14 cores,
20 threads and 64 GB of memory.

| Protocol | Source | **formal** | Time | Other tools, as published |
|---|---|---|---|---|
| RicartAgrawala | Veil, ivybench | 3 of 3 proved | 3 s | Veil 0.41 s, Ivy 0.18 s |
| DecentralizedLock | Veil, ivybench | 4 of 4 proved | 7 s | Veil 0.80 s, Ivy 1.28 s |
| TwoPhaseCommit | Veil, ivybench | 11 of 11 proved | 5 s | Veil 2.55 s, Ivy 0.21 s |
| Ring | Veil, as a ring that nodes join | 9 of 9 proved | 13 s | Veil 0.67 s, Ivy 1.29 s |
| DieHard | Veil, tlaplus | 2 of 2 proved | 9 s | none |
| BuggyCircularBuffer | Veil, Konnov | 1 proved, 1 refuted | 3 s | none |
| Lockserv | Endive `pyv-lockserv` | 1 of 1 proved | 7 s | Endive 14 s, IC3PO 2 s, SWISS timeout, DistAI 1 s, IC3Syn 90 s |
| QuorumLeaderElection | Endive `ex-quorum-leader-election` | 1 of 1 proved, 3 nodes | 3 s | Endive 6 s, IC3PO 1 s, SWISS 32 s, DistAI 1 s, IC3Syn 41 s |
| ShardedKv | Endive `pyv-sharded-kv` | 1 of 1 proved | 13 s | Endive 132 s, IC3PO 1 s, SWISS timeout, DistAI 1 s, IC3Syn 117 s |
| ConsensusEpr | Endive `pyv-consensus-epr` | 1 of 1 proved, 3 nodes | 4 s | Endive 207 s, IC3PO 68 s, SWISS 26 s, DistAI error, IC3Syn 122 s |
| TokenRing | Veil, tlaplus | 1 of 1 proved, any ring, the agent's proof | 9 s | none |

The last column compares unlike measurements:

- The other times come from other machines. The Veil paper ran on an Apple M4, and the
  IC3Syn paper on an Apple M4 Pro.
- The Veil and Ivy times are from Fig. 5 of the Veil paper of 2025, and Veil changed since. Veil
  and Ivy check the invariants that a person added to each file. **formal** proves the same
  properties, and those invariants are among them. **formal**'s Ring starts empty and adds five
  properties of its own.
- The Endive, IC3PO, SWISS, DistAI and IC3Syn times are from Table 1 of the IC3Syn paper.
  Each of those tools infers an inductive invariant on a small instance, and the paper
  then proves it for any number of nodes. **formal** fixes 3 nodes in QuorumLeaderElection and
  ConsensusEpr, and proves Lockserv and ShardedKv for any number.
- No paper reports a time for DieHard, BuggyCircularBuffer or TokenRing.
- An agent wrote the TokenRing proof, in `TokenRingAny`, for any ring of N ≥ 2 nodes and
  M ≥ N values. `formal check` verifies it. Without that proof, **formal** leaves the property
  open. Its walk also visits all 46,656 states of the ring
  of 6 nodes in 5 s, and all 823,543 states of the ring of 7 in 12 s. That walk runs as a
  native program.

The times measure different work, so a longer time does not mean a slower check of the
same thing:

- **Lean's kernel checks every proof.** Veil sends each verification condition to an SMT
  solver, cvc5 or Z3, and accepts the goal when the solver succeeds. Its proof
  reconstruction is off by default (footnote 1 of the Veil paper), so the solver's answer is
  trusted. Ivy also trusts Z3. **formal** trusts no solver: a bug in a solver cannot give a
  wrong `✓`.
- **One run does more than prove.** Each **formal** time covers the whole run of
  `formal check` with an empty cache: Lean reads the spec, the walk explores the reachable
  states, compiled first when the spec allows it, Plausible searches for counterexamples, and the induction
  tests run before any proof. A second run reuses each cached answer.
- **Ring is a larger model.** In **formal**'s Ring, nodes join a ring that starts empty, and
  the spec adds five properties of its own. The 13 s and the 0.67 s therefore measure
  different models.
- **Where every tool infers invariants, the results are mixed.** Endive, IC3PO, SWISS,
  DistAI and IC3Syn infer an invariant, as **formal** does. On ConsensusEpr, **formal** takes
  4 s, and the others take 26 to 207 s or fail. On Lockserv, ShardedKv and QuorumLeaderElection,
  it is faster than Endive and IC3Syn. IC3PO and DistAI are faster on Lockserv, ShardedKv and
  QuorumLeaderElection. It calls no language model, and IC3Syn does. **formal** fixes 3 nodes
  in ConsensusEpr and QuorumLeaderElection.

We have not measured how a **formal** run splits its time across these steps.

`tests/fixtures/machines/README.md` says how each model differs from its source.

Papers:

- George Pîrlea, Vladimir Gladshtein, Elad Kinsbruner, Qiyuan Zhao and Ilya Sergey, "Veil: A
  Framework for Automated and Interactive Verification of Transition Systems", CAV 2025,
  https://doi.org/10.1007/978-3-031-98682-6_2. It has no arXiv version.
- Weining Cao, Guangyuan Wu, Yuan Yao, Hengfeng Wei, Taolue Chen and Xiaoxing Ma,
  "Synthesizing Inductive Invariants for Distributed Protocols via IC3 and Large Language
  Models", https://arxiv.org/abs/2605.24619.
- William Schultz, Ian Dardik and Stavros Tripakis, "Plain and Simple Inductive Invariant
  Inference for Distributed Protocols in TLA+", FMCAD 2022, https://arxiv.org/abs/2205.06360.
- Aman Goel and Karem A. Sakallah, "On Symmetry and Quantification: A New Approach to Verify
  Distributed Protocols", NFM 2021, https://arxiv.org/abs/2103.14831.
- Travis Hance, Marijn Heule, Ruben Martins and Bryan Parno, "Finding Invariants of
  Distributed Systems: It's a Small (Enough) World After All", NSDI 2021,
  https://www.usenix.org/conference/nsdi21/presentation/hance. It has no arXiv version.
- Jianan Yao, Runzhou Tao, Ronghui Gu, Jason Nieh, Suman Jana and Gabriel Ryan, "DistAI:
  Data-Driven Automated Invariant Learning for Distributed Protocols", OSDI 2021,
  https://www.usenix.org/conference/osdi21/presentation/yao. It has no arXiv version.
- Oded Padon, Kenneth L. McMillan, Aurojit Panda, Mooly Sagiv and Sharon Shoham, "Ivy:
  Safety Verification by Interactive Generalization", PLDI 2016,
  https://doi.org/10.1145/2908080.2908118. It has no arXiv version.

### Stale properties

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

### formal's own properties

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

## What a result means

### What "verified" means

Lean's kernel accepted a proof of a theorem derived from your code, relative to Mathlib
and the axioms `propext`, `Classical.choice` and `Quot.sound`. This is strong evidence
against logical errors, which models make and Lean catches. It does not prove your source
code correct. The theorem concerns a Lean model of the code, and nothing certifies that
the model is faithful.

**formal** helps with:

- catching logical errors in generated code that tests might miss,
- stating the assumptions about your code explicitly,
- confidence in pure logic: calculations, transformations, validations, and
- a machine-checked record of what holds, and under which assumptions.

**formal** does not give you:

- a guarantee that your source code is correct, only that a Lean model of it satisfies
  the stated properties,
- complete coverage, because whoever writes the properties chooses them and can miss
  important ones, or
- formal verification in the traditional sense, which requires a certified translation
  from source code to Lean. **formal** has none.

Properties that depend on reference equality, reflection or runtime behaviour lie outside
what a Lean model can express. They are classified `unverifiable`: a limit of the
modelling, not a failed proof.

### What a match with the code means

A match says that the model and the code give the same answers on the inputs **formal**
compared. Those inputs come from six places:

- the spec's own `<name>.inputs`,
- the edges of each type and 100 drawn values,
- the numerals of `<name>.valid` and their neighbours,
- the code's constants and their neighbours,
- the inputs that tell a mutant apart, and
- the inputs where a second model answers apart.

A match proves nothing about any other input. Lean proves each property of the model, so a
property reaches the code only through the compared inputs. A match leaves out three things:

- **Inputs outside the drawn range.** The drawn values stay small. A model that ignores the wrap
  of a 64 bit integer matches code that wraps at 2^63, unless its `valid` states that bound.
- **What the model cannot say.** An error the code raises, a side effect or a float rounding has
  no Lean answer to compare. The lints flag division by zero and Nat subtraction.
- **Code in other files.** The digest covers the file the `code:` line names. A change to a file
  it imports keeps the match.

When Lean proves that a second model gives the same answers as the first, the proof covers every
input. It still concerns two models: both can misread the code in the same way.

`bench/translate.py` plants 21 translation bugs in models of 12 functions, in Go, Python, Rust and
TypeScript, and runs the real code. The compared inputs catch all 21 without the spec's own
examples. The edges and draws catch 7 first, the numerals of `valid` 7, the code's constants 6,
and a second model 1. The two overflows show only through the numerals of `valid`: a model of Rust's `gcd` that
ignores the wrap at 2^63, and a model of Go's `bits.Add64` that ignores the wrap at 2^64.
[bench/README.md](bench/README.md#translation-bugs) gives each bug.

### What formal refuses

A file that Lean accepts does not always establish its theorems. Lean accepts a theorem
derived from an axiom the file itself declares, and `axiom cheat : False` derives
anything. `#exit` ends elaboration without an error, so no declaration after it is
checked. **formal** closes both gaps:

- **It refuses proofs that can run code.** Code that runs during a check could print a
  fake verdict. **formal** refuses `#eval`, `#exit`, `#guard_msgs`, `run_cmd` and the other
  `run_` commands, `elab`, `macro`, `syntax`, `initialize`, `unsafe`, `implemented_by`,
  `extern`, `simproc`, `println!`, `timeit`, the `IO`, `Lean` and `Meta` namespaces, and the
  attributes that register code, such as `@[init]`. It blanks the comments first, and Lean
  reads the same blanked text. From the first text that can be read two ways, **formal** keeps the
  comments and reads them as code. An interpolated string, a raw string, an `«escaped name»`
  and a `--` without a space before it are such texts.
- **It refuses a spec that ends inside a comment or a string.** What **formal** adds after the
  spec would not be read.
- **It refuses a spec that Lean rejects.** `POST /session` answers 400 with Lean's first error
  and its line, as `formal check` does. A spec may use what its proofs import, so **formal**
  refuses it only when Lean also rejects it after `import Mathlib`.
- **It audits the axioms behind every declaration.** The audit is a Lean
  module, `FormalAudit`, that **formal** compiles on first use. Each check imports it, so
  Lean elaborates the audit before it reads the proof, and nothing the proof declares,
  a notation included, can change what the audit does. The audit lists every
  declaration that depends, directly or through other declarations in the file, on an
  axiom other than `propext`, `Classical.choice` and `Quot.sound`. That includes an
  `example`, which Lean checks and then discards. A declared axiom, a
  `sorry` (`sorryAx`) or `native_decide` fails the check at the line of that
  declaration. This also catches a `sorry` whose warning `#guard_msgs` suppresses.
- **The kernel checks every declaration again.** The audit adds a copy of each
  declaration in the file under a new name, and the kernel checks the copy. An option
  such as `debug.skipKernelTC` lets a declaration skip the kernel, but its copy cannot,
  so the check fails however the option is spelled.
- **It requires the audit to report.** The report carries a random nonce that the proof
  cannot know. If no report comes back, the check fails. This happens when elaboration
  stops before the end of the file, for example at an unclosed comment. A file that ends
  in `... in` fails before Lean runs, because the `in` would apply to the audit.
- **A second Lean checks every passing proof again and runs none of its code.** The check
  ends with `#formal_export`, which writes the declarations of the file as text. A second
  Lean reads the spec alone, then that text, with `#formal_recheck` from the module
  `FormalCheck`:
  - A name that the spec defines means what the spec says, whatever the check reported.
  - The kernel checks every other declaration against the spec.
  - `<id>.holds` must state the property, and rest only on the three axioms above.

  Code that runs in the first Lean can print any verdict, but it cannot make the second
  Lean accept a false proof. A proof without a spec gives the second Lean no statement to
  compare, and reading the statements from the proof's own text would run its code there.
  So for such a proof the second Lean replays the declarations that the first check reports,
  reads their axioms, and returns each theorem it confirmed with its statement as the kernel
  holds it. The check answer lists them under `proved`. Each theorem that the submitted text
  declares must be among them, or the check fails.

  The short text of a statement can hide its meaning: `2 + 2` prints the same whether `+` is Lean's
  or one that the proof makes up. So the second Lean reads each text back before it shows it.
  It keeps a short text only when Lean understands the same statement from it. Otherwise it adds
  types, as in `(1 : Fin (1 : Nat)) = (2 : Fin (1 : Nat))`, and in the end every hidden argument.
  When Lean reads no text back, the text ends in
  `[Lean did not read this text back as the same statement]`. A variable whose name is no plain word
  prints as `x`, because a name could otherwise pretend to be a part of the statement.

  A statement can also name what the proof defines. So each entry lists those constants of the
  proof under `uses`. An empty `uses` means that the statement rests on Lean and the imported
  libraries alone. Otherwise read those definitions too, because a statement means what they say.

  A warm Lean, apart from the one that checks proofs, does the second check of a Mathlib proof
  in about 0.15 s. Cold, it takes about as long as the first check.
- **A kernel written apart from Lean's checks every passing proof once more.** See
  [An independent kernel](#an-independent-kernel).

The audit takes imported Mathlib declarations as built, the same trust Lean extends to
them. **formal** compiles the audit once for each version of **formal** and of Lean, which takes about
a second.

### An independent kernel

Lean's kernel checks each proof your agent sends twice: once in the Lean that runs the check,
and once in a second Lean that runs none of the proof's code. Both use the same kernel, so a
bug in it would pass both. **formal** therefore replays each of those proofs that passes in
con-ron, a kernel that the Lean FRO wrote apart from Lean's, in Rust. A proof that **formal**
writes from the spec alone holds no code from anyone else, and Lean checks it once.

```mermaid
flowchart LR
  P[proof] --> A["Lean<br/>runs the check"]
  A -->|declarations| B["second Lean<br/>reads the spec alone"]
  B -->|full export| C["con-ron<br/>a kernel apart from Lean's"]
  C --> V[verified]
```

- **The second Lean writes the full export.** The export holds the proof and each declaration
  it rests on, down to Lean's prelude, in Lean's export format. It holds the spec's own
  statement, because the second Lean read the spec alone. Code in the first Lean cannot change
  it.
- **con-ron checks each declaration of the export again.** It ships with the Lean toolchain
  that `formal setup` installs, so **formal** installs nothing more.
- **A proof is verified only when con-ron accepts it too.** When con-ron refuses it, the check
  fails with con-ron's reason.

`tests/fixtures/replay/` holds the export of `theorem Small.two : 2 + 2 = 4 := rfl`, and a copy
whose statement was changed by hand to `2 + 2 = 5`. con-ron refuses the copy:

```text
con-ron: rejected: type mismatch in theorem [at theorem Small.two, fold position 31] (--verified) t=0.041s
```

#### Doppio, on request

[Doppio](https://github.com/leanprover/doppio) is one more kernel. It is a program for Linux on x86-64, and a Lean
proof covers the bytes of its file: when it accepts an export, the verified checker con-leche accepts it too. One
command installs it:

```sh
formal setup --doppio
```

From then on, **formal** replays a proof in Doppio after con-ron accepts it. Restart a running server first. `formal status` says whether Doppio is
on. `FORMAL_DOPPIO=off` turns it off, and `FORMAL_DOPPIO` can also name the file somewhere else.

- **Only one file runs.** The Lean proof is about one file, so **formal** compares its SHA-256 first.
- **A refusal fails the proof.** Doppio gives no reason for it.
- **No verdict fails nothing.** Doppio can decline an export or run out of time or memory. The proof then stays
  verified, because con-ron accepted it. `formal check` prints the reason after `!`, the server logs it, and the
  cache does not keep the proof.
- **The first check with Doppio starts again.** An answer that the cache got without Doppio does not count when
  Doppio is on, and the other way round.

Doppio is an experimental research preview. It shares the rules of con-leche with con-ron, so the two are not fully
independent opinions.

#### What the replay costs

The replay costs little next to a check. These times come from four proofs that Lean
accepts, with Lean 4.35.0:

| Proof | Declarations | Full export | con-ron |
|---|---|---|---|
| `Sum.total_append`, in core Lean | 1273 | 1.0 s | 0.2 s |
| `Pystr.strip_ends_are_not_space` | 931 | 0.6 s | 0.2 s |
| `ProofCache.normalise_code_length_non_increasing` | 2490 | 2.0 s | 0.3 s |
| `ProofCache.framed_shifting_a_boundary_changes_the_payload` | 3527 | 4.8 s | 0.5 s |

The cache keeps each proof that passed, so a proof pays this once.

### Check the statement yourself

Lean guarantees that the stated theorem follows from its axioms. It cannot tell you
whether that theorem is the property you meant. If the formalization misread your code,
Lean proves the wrong statement and reports success. This failure is indistinguishable
from a pass, which makes it the one **formal** is least able to detect.

`GET /guide/formalize` includes questions for the agent to put to its own theorem before
it submits:

- Is every hypothesis necessary, or does it narrow the claim only so that the proof goes
  through?
- Are the hypotheses jointly satisfiable, or is the theorem vacuous?
- Is it trivially true, a restatement of the definition that `rfl` closes?
- Are the quantifiers, and the direction of every implication and equivalence, those of
  the property?
- Does it still match the `formal` and `description` fields of the spec file?

This check is not blinded. The agent read both the property and its theorem, and cannot
unread either. **formal** once ran a blinded check: it translated each theorem back into
English without the original description, so it compared two independent readings. That
check left with the model pipeline, and the self check is a weaker replacement.

So read the result the way a reviewer would. On a cache hit, **formal** reports the
description and assumptions recorded with the proof. If that model is not yours, the hit
is not the property you meant.

### Limitations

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

## API reference

`formal serve` listens on `127.0.0.1:1337` (`FORMAL_HOST`, `FORMAL_PORT`).
`GET /openapi.json` gives the full schema of every request and response.

| Endpoint | Purpose |
|---|---|
| `GET /health` | Answers when the server is up |
| `GET /openapi.json` | The full schema |
| `GET /guide` | The workflow, the spec file schema and the topic list |
| `GET /guide/{extract\|formalize\|tactics\|machines}` | The instructions for one phase |
| `POST /session` | `{"spec_file": path, "root"?: path}`, `{"spec": path}`, or `{"properties": [...]}` |
| `GET /session/{id}` | The current state of a session |
| `POST /session/{id}/check` | `{"proofs": {id: lean}}`, or `{"proof_files": {id: path}}` |
| `GET /session/{id}/proof/{property_id}` | The proof Lean accepted for one property |
| `DELETE /session/{id}` | Close a session early |

A session expires after `SESSION_TTL_MINUTES` of inactivity (default 60). Inline
`properties` suit a one off check, but nothing carries over to a later run. Paths in
`proof_files` must be absolute, like `spec_file` and `spec`.

## Running formal

### Configuration

**formal** reads an optional `.env` file in `FORMAL_HOME`. Environment variables override
it. `formal status` prints the values in use and names any key in `.env` that nothing
reads.

| Variable | Meaning |
|---|---|
| `FORMAL_HOST` | Address the server listens on (default `127.0.0.1`) |
| `FORMAL_PORT` | Port the server listens on (default `1337`) |
| `SESSION_TTL_MINUTES` | How long an idle session lives (default `60`) |
| `LEAN_TIMEOUT` | Seconds before a Lean check times out (default `120`) |
| `FORMAL_SANDBOX` | `auto` (default), `bwrap` or `sandbox-exec` to require the sandbox, or `off` |
| `FORMAL_WARM` | How many warm Lean processes keep each header loaded: `on` or unset for one, a number for more, `off` for none |
| `FORMAL_LANES` | How many proofs of one check are checked at once, how many of the runs that open a spec go side by side, how many properties **formal** proves or learns facts for at once, and how many replays of one batch run at once, in con-ron and then in Doppio (default: half the hardware threads, at most 4) |
| `FORMAL_DOPPIO` | `off`, or the file of [Doppio](#doppio-on-request), one more kernel for each proof that con-ron accepts (default: the file that `formal setup --doppio` installed, if any) |
| `ELAN_HOME` | Where the Lean toolchain lives (default `~/.elan`) |
| `FORMAL_HOME` | The root for everything below (default: the clone, or `~/.local/share/formal`) |
| `LEAN_PROJECT_DIR` | The Lean project that holds the toolchain pin and Mathlib |
| `FORMAL_RESULTS_DIR` | Where results are saved |
| `PROOF_CACHE_DIR` | Where accepted proofs are cached (default `$FORMAL_RESULTS_DIR/cache`) |
| `PROOF_CACHE_TTL_DAYS` | Age after which the next save deletes an entry (default `7`). `0` keeps nothing: each save deletes every entry |
| `XDG_DATA_HOME` | Used to find the default `FORMAL_HOME` outside a clone |
| `NO_COLOR` | Turns off colour in progress output |

An `.env` from before **formal** dropped its model pipeline lists keys that **formal** no longer
reads. `formal status` names them so you can delete them.

### Warm Lean

Most of a cold Lean check goes to loading Mathlib, not to checking the proof. So the
server keeps Lean processes with Mathlib already loaded, and sends them every proof they
can take. It starts them when the server starts, inside the same sandbox as any other Lean
run.

Measured on one machine (Mathlib v4.29.0, 20 cores):

| | Cold: a new Lean per check | Warm |
|---|---|---|
| Two simple proofs | 2.65 s | 20 to 25 ms |
| `exact?` premise search | 7.0 s every time | 5 s once, then about 25 ms |
| One `POST /check`: three proofs, one recovered | 13.9 to 16.7 s | 1.2 s (5.9 s on the first request) |

A warm process reads one header, and takes a proof only when the proof has that header.
There are five headers: `import Mathlib`, no import, and one import of a module that
**formal** imports in the files it writes: `FormalGround`, `FormalLearn` or `Plausible`.
Any other header runs cold, and so does any file that runs code. Warm checks share a
process, so code run by one proof could write a false answer for the next. That is one more
reason **formal** refuses proofs that can run code. Every warm check starts from the same
environment, so declarations do not carry over from one check to the next.

The server starts the processes for `import Mathlib` at once, and those for any other header
on first use. `formal check` on a spec without imports starts the processes for its own files
in the background at its first Lean run. A check that needs a process before it is ready
starts it itself. A cached run starts none. A warm process elaborates the theorems of a file
in parallel, as a cold Lean does.

Measured on the machines of `tests/fixtures/machines/`, without the cache, Lean 4.35.0 on
20 cores:

| Spec | Every file cold | Warm |
|---|---|---|
| Lockserv | 17.0 s | 13.4 s |
| ShardedKv | 34.0 s | 28.7 s |
| TwoPhaseCommit | 6.9 s | 6.7 s |
| RicartAgrawala | 4.9 s | 2.7 s |

A warm process runs one check at a time. `FORMAL_WARM=3` keeps three for each header, and
each check takes a free one. When all of them are busy, the check runs cold instead of waiting. In a
test with three requests at the same moment, one process sent one request cold (2.9 s).
Three processes kept all three warm (0.12 s or less).

- **Timeouts.** A check that runs past `LEAN_TIMEOUT` stops its process. A later check
  starts a new one.
- **Memory.** A warm process shows about 6.3 GB resident, but most of that is Mathlib's
  files, which all processes share. The first process takes about 600 MB of available
  memory, and each further process about 650 MB.
- **Replacement.** A process keeps about 300 KB for every check it runs, so **formal**
  replaces it after 1,000 checks.

`formal status` shows whether warm checking is on. Without the REPL, **formal** says so once
for each header and checks everything cold. `formal setup` builds the REPL, with or without
`--mathlib`. Without Mathlib, it clones the REPL at the tag the manifest pins and builds it
there, as it does Plausible. For a Lean project that an older **formal** created,
`formal setup --mathlib` first adds the REPL to `lakefile.toml`, at the tag that matches the
project's `lean-toolchain`. It changes nothing else and downloads nothing from Mathlib.

### Proof cache

**formal** writes every proof that Lean accepted and the audit passed to disk, and reuses it.

**The key is what is being proved:** the function source, the property kind, and the
`formal` statement. **formal** normalises operator spelling and spacing, so
`∀ x, p x → q x` and `forall x, p x -> q x` count as one statement.

**The key leaves the prose out on purpose.** Descriptions, preconditions and
assumptions are English, and English varies between writers and between runs. With prose
in the key, every rephrasing meant a new key and a new proof of something already proved.
Across the 148 properties of a real run, the function, the kind and the statement
distinguished all of them. That is an observation about that corpus, not a theorem: the
distinctness of keys rests on SHA-256.

That choice has a cost: two callers can agree on a statement but model it differently.
So a cache hit reports the description and assumptions recorded with the proof. Read them. If that model is not yours, change the
`formal` statement so that it says what you mean.

**formal** caches only proofs that Lean accepted and the audit passed. A proof that someone sent
must also pass the second check. It never caches a failure, a proof that contains `sorry`, or a
proof it refused.
Cache entries from before the axiom audit or the second check are not trusted: **formal** checks
each one again on first use.

The cache holds one JSON file per entry under `PROOF_CACHE_DIR`. The next save deletes
entries older than `PROOF_CACHE_TTL_DAYS`. The cache only saves time: when a write fails,
**formal** logs it and the result stays the same.

### Sandbox

**formal** refuses proofs that can run code, but Lean itself remains a program that runs
input written by a model. So **formal** also runs Lean inside
[bubblewrap](https://github.com/containers/bubblewrap) on Linux:

- **No network,** so a proof cannot send out anything it reads.
- **No home directory.** A temporary file system hides it, so `~/.claude`, `~/.ssh` and
  `~/.aws` stay invisible.
- **No sockets of the machine.** A temporary file system hides `/run` too.
- **A read only root,** with the Lean toolchain mounted read only.
- **No writable directory.** The project and the modules that Lean trusts stay read only.
  While **formal** compiles a native program, the build writes only in a fresh folder.
- **Fewer system calls.** The kernel refuses `io_uring`, `bpf`, `userfaultfd`, kernel modules, the
  key store, mounts and new namespaces. A program can open Unix, IP and netlink sockets only, and
  a 32 bit program cannot run. When root runs **formal**, Lean gets none of the powers of root.
  The command of `--run` gets the same limits, so a container or a browser with its own sandbox
  cannot start there. The filter works on x86-64 and on ARM64.

Install bubblewrap (`pacman -S bubblewrap`, `apt install bubblewrap`) to turn it on.
Without it, Lean runs outside a sandbox and **formal** warns once per run.
`FORMAL_SANDBOX=bwrap` makes a missing bubblewrap an error, and `off` turns the sandbox
off. `formal status` shows which one applies. A `formal check` that launched Lean outside
the sandbox ends its answer with a line that says so and why, after a refusal too:

```
! Lean ran outside the sandbox, because no sandbox can run here. FORMAL_SANDBOX=bwrap, or sandbox-exec on macOS, refuses such a run.
```

A run that takes every answer from the cache launches no Lean and prints no such line. The
line does not change the exit code. Set `FORMAL_SANDBOX=bwrap` in CI to make an
unconfined run fail instead. The idea comes from Anneal, which marks a result as tainted
when it ran without its sandbox
([threat model](https://github.com/google/anneal/blob/main/THREAT_MODEL.md)).

On macOS, **formal** runs Lean inside `sandbox-exec`, which macOS ships. Its profile keeps the
same rules:

- **No network,** and no socket of the machine.
- **No system services** reachable through Mach lookups.
- **No home directory,** and no temporary folder of the machine.
- **No other process,** to signal or to read, and no shared memory.
- **No writable directory,** except the fresh folder of a native build.

Apple marks `sandbox-exec` as deprecated, but macOS still ships it.
`FORMAL_SANDBOX=bwrap` and `FORMAL_SANDBOX=sandbox-exec` both require the sandbox.

The sandbox costs nothing measurable: 3.19 s with it and 3.31 s without, for a cold proof
that imports Mathlib.

The server listens on localhost, and `POST /session/{id}/check` runs Lean that the caller
sent. Do not expose it beyond the loopback interface.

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

### Updating Lean dependencies

`lean_project/lake-manifest.json` pins the exact commit of Mathlib and of everything it
pulls in. `lakefile.toml` names a revision only for the direct dependencies, so the
manifest is what pins the rest. `formal setup --mathlib` skips `lake update` whenever the
manifest exists.

To move to a newer Mathlib:

1. In `lakefile.toml`, bump both `rev` values. Mathlib and the REPL use the same Lean
   version tag.
2. Bump the version in `lean-toolchain`.
3. Regenerate the manifest and the build, then commit:

   ```sh
   cd lean_project
   lake update && lake exe cache get && lake build Warmup repl
   ```

Check a proof afterwards. A Mathlib update can break proofs that rely on lemma names or on
`simp` behaviour that changed.
