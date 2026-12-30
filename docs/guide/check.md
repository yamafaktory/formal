# Checking a spec

This page explains `formal check`, the HTTP loop, the lock of a spec and the GitHub Action.

## One command: `formal check`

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

On the spec of the [worked example](#one-session-over-http), before any proof or answer:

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

## The loop

`formal serve` offers the checks over HTTP for a long session. It also reads the JSON
[spec file](specs.md#the-spec-file) and reports a `stale` id when a function changes.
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

## One session over HTTP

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

## Approving a spec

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

## In CI: the GitHub Action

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
