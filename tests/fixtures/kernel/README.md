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

These two are tests of Lean itself, from `tests/elab/` in Lean 4.37.0, under the Apache 2.0 licence. Lean
4.34.0 fixes the bug. We changed them in these places:

- We removed the lines that expect the error, and what follows `#exit` in the first file.
- The error names the declaration that the kernel refuses and the kernel's reason. Our test requires
  both.
- The second file also stops when its two terms no longer share a hash. The first file already did.

The same release fixes two more bugs, which no file here covers. Pull request #14807 fixes how the kernel
recognizes a proposition. Its test in Lean 4.37.0 stops earlier, at the bug of #14806. Pull request #14838 fixes
an overflow that needs 18 GB of memory.

Sources:

- Lean issue "Kernel accepts wrong-structure projections, allowing an axiom-free proof of
  False", https://github.com/leanprover/lean4/issues/14576, fixed in Lean 4.32.2,
  https://lean-lang.org/doc/reference/latest/releases/v4.32.2/.
- Hongzhou Lin and Mikhail Belkin, "Proof or Hack? Hacks are Contagious, Intelligence is Less
  So", https://arxiv.org/abs/2612.15466. It reports the same bug in a proof of the Collatz
  conjecture that a verifier accepted.
- Lean 4.34.0 release notes, https://lean-lang.org/doc/reference/latest/releases/v4.34.0/. Daniel Selsam
  (OpenAI) reported the bug. The fix is https://github.com/leanprover/lean4/pull/14806.
- Jinho Kang and Jinsook Kim, "Safety Is Π₁, Provability Is Σ₁: One Framework for the Hugging Face Breach
  and OpenAI's Mathematical Proofs", https://arxiv.org/abs/2611.09736. It names the soundness fixes of Lean 4.32.1 and 4.34.0.
