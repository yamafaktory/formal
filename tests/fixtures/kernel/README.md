# Kernel

Proofs that a released Lean kernel accepted, and that formal must refuse.

- `Issue14576.lean` is the file of Lean issue #14576. It adds an inductive type whose constructor
  projects a field of the wrong structure, and then proves `False`. It uses no `sorry`, no new
  axiom and no unsafe option, so `#print axioms` names nothing. Lean 4.32.1 accepts it. Lean
  4.32.2 fixes the kernel (PR #14577), and the Lean formal pins refuses it with
  `(kernel) invalid projection`. The file needs two terms with the same `Expr.hash`, which it
  gets from two numerals. The numerals of the issue, 78670 and 24083, collide in Lean 4.36 and
  not in Lean 4.37. Without a collision the file stops with `hash collision failed` before the
  kernel sees it. So the file uses 21505 and 15367, which collide in Lean 4.37, and is
  otherwise the file of the issue. When the Lean that formal pins changes, check that the file
  still reaches the kernel.
- `Pull14806First.lean` and `Pull14806Second.lean` are the two exploits that Lean pull request #14806
  fixes. The kernel remembered which terms are equal, and joined these answers into ones it never
  checked. So one answer depended on the questions before it.
- `Pull14807.lean` is the exploit that Lean pull request #14807 fixes. The kernel took a type for no
  proposition when it could not reduce that type to a sort. So a projection could read data out of a proof.

These three are tests of Lean itself, from `tests/elab/` in Lean 4.37.0, under the Apache 2.0 licence. Lean
4.34.0 fixes both bugs. We changed them in these places:

- We removed the lines that expect the error, and what follows `#exit` in the first file of #14806.
- The error names the declaration that the kernel refuses and the kernel's reason. Our test requires
  both.
- The second file of #14806 also stops when its two terms no longer share a hash. The first file already did.
- `Pull14807.lean` adds the definition `b` with its proof in place. In the test of Lean, `b` names a theorem
  that holds this proof. Lean 4.37.0 then cannot tell that `b` equals `c`, and it stops before the bug.

The same release fixes one more bug, which no file here covers. Pull request #14838 fixes an overflow that needs
18 GB of memory.

The three files of #14806 and #14807 need `Acc.rec` or another recursive proposition that a function can take apart. Lean pull request #13851
ends that. When **formal** moves to a Lean that has it, check what each of the three still tests.

## What con-ron says alone

Lean 4.37.0 refuses each file, so con-ron never sees it. To learn what con-ron says alone, we compiled each exploit with an
older Lean whose kernel accepts it. That Lean then holds a proof of `False` that names no axiom. con-ron from Lean 4.37.0 read the
compiled module and all its imports.

| Exploit | Accepted by | con-ron rejects | Reason it gives |
|---|---|---|---|
| Issue #14576 | Lean 4.32.1 | inductive `E` | invalid projection: the node names another structure |
| The first of pull request #14806 | Lean 4.33.0 | inductive `Native64TwoHashOwner` | nested positivity: non valid occurrence of the datatypes being declared |
| The second of pull request #14806 | Lean 4.33.0 | inductive `Native64ResultSortOwner` | direct sum: type former does not reduce to a sort |
| Pull request #14807 | Lean 4.33.0 | definition `PR14806Subst.observe` | projection from a propositional structure must be a proposition |

con-ron accepts `theorem fine : 2 + 2 = 4 := rfl` from each of the two versions, so it reads their modules.

To repeat this, take the numerals 78670 and 24083 for `Issue14576.lean`, and `Pull14807.lean` as it is. Take the other
two from `tests/elab/` of Lean 4.34.0: `kernel_is_def_eq_equiv_manager_1.lean` and
`kernel_is_def_eq_equiv_manager_2.lean`. Remove `#guard_msgs` with its comment, and the line `#exit`. Then run the old
`lean`, and `con-ron` of Lean 4.37.0:

```sh
lean -o Exploit.olean Exploit.lean
con-ron --olean --search-path=.:<old toolchain>/lib/lean Exploit
```

Sources:

- Lean issue "Kernel accepts wrong-structure projections, allowing an axiom-free proof of
  False", https://github.com/leanprover/lean4/issues/14576, fixed in Lean 4.32.2,
  https://lean-lang.org/doc/reference/latest/releases/v4.32.2/.
- Hongzhou Lin and Mikhail Belkin, "Proof or Hack? Hacks are Contagious, Intelligence is Less
  So", https://arxiv.org/abs/2612.15466. It reports the same bug in a proof of the Collatz
  conjecture that a verifier accepted.
- Lean 4.34.0 release notes, https://lean-lang.org/doc/reference/latest/releases/v4.34.0/. Daniel Selsam
  (OpenAI) reported both bugs. The fixes are https://github.com/leanprover/lean4/pull/14806 and
  https://github.com/leanprover/lean4/pull/14807.
- Jinho Kang and Jinsook Kim, "Safety Is Π₁, Provability Is Σ₁: One Framework for the Hugging Face Breach
  and OpenAI's Mathematical Proofs", https://arxiv.org/abs/2611.09736. It names the soundness fixes of Lean 4.32.1 and 4.34.0.
