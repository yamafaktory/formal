namespace Bakery.Proof

theorem most_le (f : Node → Nat) : ∀ {n u : Nat}, u < n → f u ≤ most f n
  | n + 1, u, h => by
    simp only [most]
    by_cases e : u = n
    · subst e; omega
    · have := most_le f (n := n) (u := u) (by omega); omega

structure Good (s : State) : Prop where
  below : ∀ u, s.pc u ≠ .idle → u < s.n
  zero : ∀ u, s.number u = 0 ↔ s.pc u = .idle
  apart : ∀ u w, s.number u ≠ 0 → s.number u = s.number w → u = w
  least : ∀ u w, s.pc u = .critical → s.number w = 0 ∨ s.number u ≤ s.number w

theorem good_begun (n : Nat) : Good (begun n) := by constructor <;> simp [begun]

theorem good_step (s : State) (a : Action) (h : Good s) : Good (step s a) := by
  obtain ⟨below, zero, apart, least⟩ := h
  have most_ge : ∀ u, s.number u ≤ most s.number s.n := fun u => by
    by_cases h : u < s.n
    · exact most_le _ h
    · have := (zero u).2 (Classical.byContradiction fun x => h (below u x)); omega
  cases a <;> simp only [step] <;> split <;> first
    | exact ⟨below, zero, apart, least⟩
    | exact good_begun _
    | (generalize most s.number s.n = m at *; constructor <;> grind)

theorem good_run (actions : List Action) : ∀ s, Good s → Good (actions.foldl step s) := by
  induction actions with
  | nil => exact fun _ h => h
  | cons a rest next => exact fun s h => next _ (good_step s a h)

end Bakery.Proof

theorem Bakery.mutual_exclusion.always.holds : Bakery.mutual_exclusion.always := by
  intro actions
  have good : Proof.Good (run actions) := Proof.good_run actions init (Proof.good_begun 0)
  intro i j hi hj
  have zero := good.zero
  exact good.apart i j (by grind) (by
    have a := good.least i j hi
    have b := good.least j i hj
    have c := (zero i).1
    have d := (zero j).1
    grind)
