/-- Dijkstra's invariant: every node above the token is passive, or a node at or
below the token is black, or the token is black. -/
def Ewd840.Inv (s : Ewd840.State) : Prop :=
  (∀ i : Nat, s.tpos < i → i < s.n → s.active i = false) ∨
  (∃ j : Nat, j ≤ s.tpos ∧ s.black j = true) ∨ s.tblack = true

theorem Ewd840.inv_step (s : Ewd840.State) (a : Ewd840.Action) (h : Ewd840.Inv s) :
    Ewd840.Inv (Ewd840.step s a) := by
  cases a with
  | start n active black tpos =>
    simp only [Ewd840.step]
    split
    · exact Or.inr (Or.inr rfl)
    · exact h
  | initiateProbe =>
    simp only [Ewd840.step]
    split
    · refine Or.inl ?_
      intro i h1 h2
      have h1' : @LT.lt Nat _ (s.n - 1) i := h1
      have h2' : @LT.lt Nat _ i s.n := h2
      exact absurd h2' (by omega)
    · exact h
  | passToken i =>
    simp only [Ewd840.step]
    split
    · rename_i g
      obtain ⟨g1, g2, g3, g4⟩ := g
      simp only [Ewd840.index] at g1 g2
      cases hb : s.black i with
      | true => exact Or.inr (Or.inr (by simp))
      | false =>
        cases ht : s.tblack with
        | true => exact Or.inr (Or.inr (by simp))
        | false =>
          rcases h with h | ⟨j, hj, hj'⟩ | h
          · refine Or.inl ?_
            intro k h1 h2
            have h1' : @LT.lt Nat _ (i - 1) k := h1
            show s.active k = false
            by_cases hk : k = i
            · subst hk
              simpa [hb, ht] using g4
            · have hlt : @LT.lt Nat _ i k := by
                have hk' : ¬ @Eq Nat k i := hk
                omega
              exact h k (by rw [g3]; exact hlt) h2
          · refine Or.inr (Or.inl ⟨j, ?_, ?_⟩)
            · have hne : j ≠ i := by
                intro e; rw [e, hb] at hj'; cases hj'
              rw [g3] at hj
              have hj2 : @LE.le Nat _ j i := hj
              have hne' : ¬ @Eq Nat j i := hne
              show @LE.le Nat _ j (i - 1)
              omega
            · have hne : j ≠ i := by
                intro e; rw [e, hb] at hj'; cases hj'
              simp [hne, hj']
          · rw [ht] at h; cases h
    · exact h
  | sendMsg i j =>
    simp only [Ewd840.step]
    split
    · rename_i g
      obtain ⟨g1, g2, g3, g4⟩ := g
      simp only [Ewd840.index] at g1 g2
      rcases h with h | ⟨k, hk, hk'⟩ | h
      · have hi : i ≤ s.tpos := by
          apply Nat.le_of_not_lt
          intro hc
          have := h i hc g1
          rw [g3] at this; cases this
        by_cases hj : j ≤ s.tpos
        · refine Or.inl ?_
          intro k h1 h2
          have hne : k ≠ j := by
            intro e; subst e; exact absurd h1 (Nat.not_lt.mpr hj)
          simpa [hne] using h k h1 h2
        · refine Or.inr (Or.inl ⟨i, hi, ?_⟩)
          have : i < j := Nat.lt_of_le_of_lt hi (Nat.lt_of_not_le hj)
          simp [Ewd840.index, this]
      · refine Or.inr (Or.inl ⟨k, hk, ?_⟩)
        simp [hk']
      · exact Or.inr (Or.inr h)
    · exact h
  | deactivate i =>
    simp only [Ewd840.step]
    split
    · rcases h with h | h | h
      · refine Or.inl ?_
        intro k h1 h2
        have := h k h1 h2
        simp [this]
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact h

theorem Ewd840.inv_foldl (actions : List Ewd840.Action) :
    ∀ s, Ewd840.Inv s → Ewd840.Inv (actions.foldl Ewd840.step s) := by
  induction actions with
  | nil => intro s h; exact h
  | cons a as ih => intro s h; exact ih _ (Ewd840.inv_step s a h)

theorem Ewd840.detection_of_inv (s : Ewd840.State) (h : Ewd840.Inv s) :
    Ewd840.detection s := by
  intro _ h0 ht hb ha i hi
  simp only [Ewd840.index] at h0 hi
  rcases h with h | ⟨j, hj, hj'⟩ | h
  · by_cases e : i = s.tpos
    · rw [e]; exact ha
    · refine h i ?_ hi
      rw [h0] at e ⊢
      exact Nat.pos_of_ne_zero e
  · have e : j = s.tpos := by
      rw [h0] at hj ⊢
      exact Nat.le_zero.mp hj
    rw [e, hb] at hj'; cases hj'
  · rw [ht] at h; cases h

theorem Ewd840.detection.always.holds : Ewd840.detection.always := by
  intro actions
  exact Ewd840.detection_of_inv _
    (Ewd840.inv_foldl actions Ewd840.init (Or.inr (Or.inr rfl)))
