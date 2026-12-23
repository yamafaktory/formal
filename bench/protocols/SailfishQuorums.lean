def four : Sailfish.Setup where
  n := 4
  rounds := 3
  gst := 2
  byzantine := fun p => decide (p = 3)
  quorum := fun q => decide (3 ≤ (q 0).toNat + (q 1).toNat + (q 2).toNat + (q 3).toNat)
  blocking := fun q => decide (2 ≤ (q 0).toNat + (q 1).toNat + (q 2).toNat + (q 3).toNat)
  leader := fun r => (r - 1) % 4

theorem four_fits : four.fits := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, ?_, ?_, ?_⟩
  · intro p h; simp [four] at h; subst h; decide
  · intro r; show (r - 1) % 4 < 4; omega
  · intro a b _ h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [four, decide_eq_true_eq]
    revert h0 h1 h2 h3
    generalize a 0 = a0; generalize a 1 = a1; generalize a 2 = a2; generalize a 3 = a3
    generalize b 0 = b0; generalize b 1 = b1; generalize b 2 = b2; generalize b 3 = b3
    revert a0 a1 a2 a3 b0 b1 b2 b3; decide
  · intro q
    simp only [four, decide_eq_true_eq]
    generalize q 0 = a0; generalize q 1 = a1; generalize q 2 = a2; generalize q 3 = a3
    revert a0 a1 a2 a3; decide
  · intro b q
    simp only [four, decide_eq_true_eq]
    intro hb hq
    have : (b 0 = true ∧ q 0 = true) ∨ (b 1 = true ∧ q 1 = true) ∨ (b 2 = true ∧ q 2 = true) ∨
        (b 3 = true ∧ q 3 = true) := by
      revert hb hq
      generalize q 0 = a0; generalize q 1 = a1; generalize q 2 = a2; generalize q 3 = a3
      generalize b 0 = b0; generalize b 1 = b1; generalize b 2 = b2; generalize b 3 = b3
      revert a0 a1 a2 a3 b0 b1 b2 b3; decide
    rcases this with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
