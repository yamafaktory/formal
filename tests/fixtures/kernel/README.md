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

Sources:

- Lean issue "Kernel accepts wrong-structure projections, allowing an axiom-free proof of
  False", https://github.com/leanprover/lean4/issues/14576, fixed in Lean 4.32.2,
  https://lean-lang.org/doc/reference/latest/releases/v4.32.2/.
- Hongzhou Lin and Mikhail Belkin, "Proof or Hack? Hacks are Contagious, Intelligence is Less
  So", https://arxiv.org/abs/2612.15466. It reports the same bug in a proof of the Collatz
  conjecture that a verifier accepted.
