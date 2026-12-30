# What a result means

This page says what a verdict covers, what **formal** refuses, and which kernels check a proof.

## What "verified" means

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

## What a match with the code means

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
[bench/README.md](../../bench/README.md#translation-bugs) gives each bug.

## What formal refuses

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

## An independent kernel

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

### Doppio, on request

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

### What the replay costs

The replay costs little next to a check. These times come from four proofs that Lean
accepts, with Lean 4.35.0:

| Proof | Declarations | Full export | con-ron |
|---|---|---|---|
| `Sum.total_append`, in core Lean | 1273 | 1.0 s | 0.2 s |
| `Pystr.strip_ends_are_not_space` | 931 | 0.6 s | 0.2 s |
| `ProofCache.normalise_code_length_non_increasing` | 2490 | 2.0 s | 0.3 s |
| `ProofCache.framed_shifting_a_boundary_changes_the_payload` | 3527 | 4.8 s | 0.5 s |

The cache keeps each proof that passed, so a proof pays this once.

## Check the statement yourself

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
