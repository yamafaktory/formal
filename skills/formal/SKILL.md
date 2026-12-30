---
name: formal
description: Check pure logic (calculations, parsing, validation, state machines) with the formal CLI, which finds counterexamples and checks Lean 4 proofs. Use after you write or change such code, or when the user asks to verify or prove a property of it. Skip it for I/O, wiring and configuration.
license: MIT
compatibility: Needs the formal CLI on PATH (Linux or macOS) and a shell.
---

# formal

You write a Lean model of the code and the properties it must satisfy. One command does the rest:

```sh
formal check Ring.lean
```

It looks for counterexamples, proves what it can, and prints what is left. It needs no server. Run `formal status` first. When `formal` is missing, or `status` exits with a code other than 0, ask the user before you install anything: https://github.com/yamafaktory/formal#quick-start

## 1. Write the spec

Read the code first. For Rust, `formal model <file> <function>` writes a first model of a function. For Go and Python it reads small functions only. Rust threads and Tokio tasks become a state machine when formal knows their form. Compare it with the code as you would your own. Model what the code does, not what it should do. Keep the spec to core Lean: no import. Save the spec and its `proofs/` next to the code it models, or in a folder the project keeps, from the first run. A folder the system deletes takes them with it.

`Ring.lean`, for `wrap` in `ring.py`, which returns `index % size`:

```lean
namespace Ring

/-- code: ring.py wrap -/
def wrap (input : Int × Int) : Int := Int.fmod input.1 input.2

def wrap.inputs : List (Int × Int) :=
  [(7, 3), (-7, 3), (0, 3), (7, -3), (-7, -3)]

def wrap.valid (input : Int × Int) : Bool := input.2 != 0

def in_range : Prop :=
  ∀ index size : Int, 0 < size → 0 ≤ wrap (index, size) ∧ wrap (index, size) < size

end Ring
```

- One `namespace`. The models are `def`s. Each property is a `def <name> : Prop`.
- The `code:` line and `<name>.inputs` compare the model with the code. Cover the edge cases in the inputs. formal adds edge values, the code's own constants with their neighbours, and random inputs to them.
- `<name>.valid` keeps only the inputs it holds for. Define it when the code accepts fewer inputs than the model, such as a size that is not 0 or a number that fits in a byte. When the code takes a fixed-width integer such as `i64`, state its range in `valid`: formal then draws inputs at the bounds, where an overflow shows.
- A compared function must take one argument. Give it a tuple for several. Use numbers, `Float`, `Bool`, text, lists, tuples, `Option`, and structures and inductive types of your own. A structure crosses as a JSON object with its field names, and `.box 3 4` of `| box (w h : Int)` as `{"box": {"w": 3, "h": 4}}`. No type can hold a function or a proof.
- Use `List Char` for text. `%` and `/` on `Int` in Lean differ from most languages on negative numbers. Use `Int.fmod` and `Int.fdiv` for Python, which rounds down. Use `Int.tmod` and `Int.tdiv` for C, Java, JavaScript and Rust, which truncate.
- For a state machine, read `formal guide machines` first.

A spec can be true and still miss what the user asked for. formal never reads the request, so it cannot see that. When you can start a fresh agent run, give it the request in the user's words and the spec, without your own reasoning. Ask it whether the properties state the whole request: each input it covers, and each thing it says about the result. Correct what it names before you write a proof. One run that sees both found each gap in small specs.

## 2. Run `formal check` before you write any proof

Each line of the answer is one thing to do:

- `✓` holds. Leave it.
- `✗ … refuted` comes with a counterexample. Run it on the real code. Either the code is wrong, or the spec is. Never weaken a property only to make it pass.
- `not searched for a counterexample` means that the search gave no answer. When the property has no proof either, nothing says that it is true: read it again before you write a proof.
- `maybe vacuous` means that a hypothesis failed on each input the search drew. For each part of the property that has hypotheses, name one input that meets them. The parts of a case split need different inputs. A part that no input reaches proves nothing: correct that part.
- `inputs too few` names a change to the model that gives the same answers on every input formal tried. formal also searches 1,000 larger inputs for one that tells the change apart, when that search finishes in 30 seconds. Add an input where the change answers differently, when you know one.
- `too weak` names a change to the model that the property still accepts. The inputs tell that change apart, so the comparison with the code already rejects it on those inputs. Strengthen the property only when it must rule the change out on every input. Otherwise leave it.
- `code uses <name>` names a function of the same file that the compared function uses, and that no spec function is compared with. Model and compare it too, or make sure the inputs reach it.
- `code names <type>, and no input reaches a bound of it` means that `valid` or the model's own type stops short of the range of the code. Widen `valid` when the code accepts more, so that an overflow shows.
- `<name>.valid leaves out` counts the inputs that `valid` refuses and gives one of them. formal does not compare the code there. Widen `valid` when the code accepts that input.
- `code not read:` says why formal could not read the function, such as a file it did not find. The comparison still works.
- `` `%` with no guard ``, `` `/` with no guard `` and `Nat subtraction stops at 0` mark operations that Lean totalizes. Check what the code does there, and guard the operation or add an input that reaches it.
- `dead end` under a failed proof names a goal it leaves and values that make the goal false. No tactic proves a false goal. Go back to the step that made it, such as the wrong side of an `∨`, a wrong witness or a lemma that does not fit.
- `· … no proof` names the file and the theorem to write.
- `· … compare` gives the inputs. Pass `--inputs inputs.json` to write them to a file. Run the real code on each one, in order, with a script such as the one below. A tuple arrives as a list, and `List Char` as a string. Then pass `--answers answers.json`. Better, let formal run the script: `--run "python answers.py"` gives it the inputs on standard input and reads the answers it prints. That command runs in the sandbox. When it fails there because the code needs the network or files outside the current directory, ask the user before you add `--run-unconfined`. formal keeps a match while the spec and the file of the code read the same. After a change to either, or to a file the code imports, run the code again.
- `✗ … differs from` means that the model and the code disagree on that input. Correct the model, or report the bug in the code. Never change an answer or drop the input.
- `✗ trace … departs at step` means that the real system took a step the model does not allow. Correct the model, or report the bug in the code. Never edit the recorded trace.
- `one explanation` under a trace names the actions formal chose for steps that log none. Another choice can be the real one.
- `not compared` under a trace names what the log left out, so the trace says nothing about it. Log those fields when the property depends on them.
- `the inputs hold a list of <type>` means that drawn lists can miss a fault that needs one order of steps. When the list holds plain data, leave it. When it holds steps, write a state machine too, with a `code:` line on `step`, and keep the comparison on lists.
- `<n> runs of at most <k> actions` says how far the comparison of a machine with its code went. Two orders that reach the same state share the runs that go on from it. So keep in the state what the code keeps, such as the log of the steps. Name the numbers when you report the match.
- `answers apart` comes from `--second` and names an input where the two models disagree. formal adds the input to the ones the code answers, and the code's answer says which model is wrong. Correct this spec when it is the wrong one.
- `answers the same on every input: Lean proves it` means that the two models agree. They can still share a mistake, so the comparison with the code still counts.
- `not inductive: from … leads to …` names a state where every invariant holds and a step from it that breaks this one. formal does not know whether a run reaches that state. If one does, the property is false. If none does, add an invariant that rules the state out, and check again.
- `held in every state`, `held in all`, `not settled`, `not reached`, `never changes a state` and `inductive together` concern a state machine: `formal guide machines` explains them.

The script for `ring.py`, saved as `answers.py`. Without `--run`, start it as `python answers.py < inputs.json > answers.json`:

```python
import json
import sys

from ring import wrap

inputs = json.load(sys.stdin)
answers = {"Ring.wrap": [wrap(index, size) for index, size in inputs["Ring.wrap"]]}
json.dump(answers, sys.stdout)
```

When the user asks for a second model, or `formal check` suggests one under `inputs too few` and the user agrees, start a fresh agent run with the code and this skill, and without your spec. It writes its own spec, in a namespace of its own, with the same `code:` lines. Then run `formal check Ring.lean --second RingSecond.lean`. formal tries to prove each pair of functions equal, and otherwise searches for an input where they answer apart.

`✗ … differs from the spec approved in <lock>`, with exit code 3, means that the spec changed since a person approved it. Stop and show the change to the user. Never run `formal approve` yourself, and never edit the lock.

`! Lean ran outside the sandbox` means that Lean ran your proofs unconfined. Tell the user, with the reason the line gives.

`Lean rejected the spec` names the place to fix, in the spec or in one it imports. Fix it before you write a proof.

## 3. Write the proofs that are left

`proofs/Ring/in_range.lean` holds the theorem and not the spec:

```lean
theorem Ring.in_range.holds : Ring.in_range := by
  intro index size h
  have lo := Int.fmod_nonneg_of_pos index h
  have hi := Int.fmod_lt_of_pos index h
  exact ⟨lo, hi⟩
```

One file in `proofs/Ring/` can prove several properties: declare each `.holds` theorem in it.

While a proof with several lemmas is unfinished, run `formal check Ring.lean --draft proofs/Ring/in_range.lean`. It takes one Lean run and names each theorem that Lean rejects and each one that uses `sorry`, a `mutual` block at its first theorem. A draft verifies nothing: only `formal check` does.

Run `formal check` again from the same directory, with `--answers`. A failed proof comes with its first error and a hint. Change only that proof. Core Lean has `omega`, `simp`, `decide` and `grind`. `norm_num`, `linarith`, `split_ifs`, `lt_trichotomy` and `not_lt` come from Mathlib. When `formal status` shows Mathlib as built, a proof may start with `import Mathlib`.

formal runs Lean for you. Do not run `lean` or `lake` beside it.

## 4. Report

Exit code 0 means that everything holds, 1 that something does not, 2 that formal could not run the check, and 3 that the spec differs from the one a person approved.

Say "verified" of the code only when formal printed `✓` for the property, and `✓ … matches` for each function the property uses. Otherwise the property holds for the model only. A match covers the inputs formal compared and no others. Lean checks the theorem you wrote, not what you meant. So give the user each property in plain words, its preconditions, and what the model leaves out. Report a refuted or unproved property as such.

Commit the spec and its proofs next to the code.
