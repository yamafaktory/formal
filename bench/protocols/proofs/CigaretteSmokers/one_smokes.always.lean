namespace CigaretteSmokers

def Good (s : State) : Prop :=
  (∀ x, s.offered x = true → s.ingredient x = true) ∧ dealer_offers s ∧ one_smokes s

open Classical in
theorem good_step (s : State) (a : Action) (h : Good s) : Good (step s a) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases a with
  | start ing off m =>
    simp only [step]
    split
    · rename_i g
      refine ⟨g.2.2, Or.inr ⟨m, g.2.1, fun x => by simp⟩, ?_⟩
      intro a b ha
      simp at ha
    · exact ⟨h1, h2, h3⟩
  | startSmoking =>
    simp only [step]
    split
    · rename_i g
      obtain ⟨_, r, hr⟩ := g
      refine ⟨h1, Or.inl fun _ => rfl, ?_⟩
      rcases h2 with h2 | ⟨m, hm, hd⟩
      · rw [h2 r] at hr
        cases hr
      · have key : ∀ a, (s.ingredient a && decide (∀ x, s.ingredient x = true →
            x = a ∨ s.dealer x = true)) = true → m = a := by
          intro a ha
          rw [Bool.and_eq_true, decide_eq_true_eq] at ha
          rcases ha.2 m (h1 m hm) with h | h
          · exact h
          · exact absurd rfl ((hd m).1 h).2
        intro a b ha hb
        exact (key a ha).symm.trans (key b hb)
    · exact ⟨h1, h2, h3⟩
  | stopSmoking r m =>
    simp only [step]
    split
    · rename_i g
      refine ⟨h1, Or.inr ⟨m, g.2.2.2.2, fun x => by simp⟩, ?_⟩
      intro a b ha hb
      have k : ∀ y, (if y = r then false else s.smoking y) = true → s.smoking y = true := by
        intro y hy
        split at hy
        · cases hy
        · exact hy
      exact h3 a b (k a ha) (k b hb)
    · exact ⟨h1, h2, h3⟩

theorem good_foldl (l : List Action) : ∀ s, Good s → Good (l.foldl step s) := by
  induction l with
  | nil => exact fun _ h => h
  | cons a l ih => exact fun s h => ih _ (good_step s a h)

end CigaretteSmokers

theorem CigaretteSmokers.one_smokes.always.holds : CigaretteSmokers.one_smokes.always := by
  intro actions
  have h0 : CigaretteSmokers.Good CigaretteSmokers.init :=
    ⟨fun _ h => (by cases h), Or.inl fun _ => rfl, fun _ _ h => (by cases h)⟩
  exact (CigaretteSmokers.good_foldl actions _ h0).2.2
