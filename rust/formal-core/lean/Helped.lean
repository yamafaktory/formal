namespace Temporal

theorem leadsTo_of_helper {σ α β ι : Type} {init : σ} {step : σ → α → σ}
    {p q inv : σ → Prop} {assumed : (Nat → α) → Prop} {less : β → β → Prop}
    (founded : WellFounded less) (groups : ι → α → Prop) (member : ι → Prop)
    (fairness : ∀ run, assumed run → ∀ i, member i → weak init step (groups i) run)
    (possible : ∃ run, assumed run) (invariant : always init step inv) (μ : σ → β)
    (helper : σ → ι → Prop)
    (some_helper : ∀ s, inv s → p s → ¬ q s → ∃ i, member i ∧ helper s i)
    (kept : ∀ s a, inv s → p s → ¬ q s → ¬ q (step s a) →
      p (step s a) ∧ (less (μ (step s a)) (μ s) ∨ μ (step s a) = μ s))
    (same : ∀ s a i, inv s → p s → ¬ q s → helper s i → ¬ q (step s a) →
      less (μ (step s a)) (μ s) ∨ helper (step s a) i)
    (ready : ∀ s i, inv s → p s → ¬ q s → helper s i → enabled step (groups i) s)
    (helps : ∀ s a i, inv s → p s → ¬ q s → helper s i → groups i a → step s a ≠ s →
      ¬ q (step s a) → less (μ (step s a)) (μ s)) :
    leadsTo init step assumed p q := by
  refine ⟨possible, fun run hr n start => Classical.byContradiction fun none => ?_⟩
  have holds : ∀ j, inv (states init step run j) := fun j => invariant _ (reachable_states run j)
  have noq : ∀ m, n ≤ m → ¬ q (states init step run m) := fun m hm hq => none ⟨m, hm, hq⟩
  have never : ∀ k j, n ≤ j → p (states init step run j) → μ (states init step run j) = k →
      False := by
    intro k
    induction k using founded.induction with
    | _ k ih =>
      intro j hj hp hk
      obtain ⟨i, hm, hi⟩ := some_helper _ (holds j) hp (noq j hj)
      have stay : ∀ d, p (states init step run (j + d)) ∧ μ (states init step run (j + d)) = k ∧
          helper (states init step run (j + d)) i := by
        intro d
        induction d with
        | zero => exact ⟨hp, hk, hi⟩
        | succ d hd =>
          obtain ⟨h1, h2, h3⟩ := hd
          have now := noq (j + d) (by omega)
          have next : ¬ q (step (states init step run (j + d)) (run (j + d))) :=
            noq (j + d + 1) (by omega)
          obtain ⟨hp', le⟩ := kept _ (run (j + d)) (holds _) h1 now next
          have flat : ¬ less (μ (step (states init step run (j + d)) (run (j + d)))) k :=
            fun lt => ih _ lt (j + d + 1) (by omega) hp' rfl
          rw [h2] at le
          have hs := same _ (run (j + d)) i (holds _) h1 now h3 next
          rw [h2] at hs
          exact ⟨hp', le.resolve_left flat, hs.resolve_left flat⟩
      have at_ : ∀ m, j ≤ m → p (states init step run m) ∧ μ (states init step run m) = k ∧
          helper (states init step run m) i := fun m hm => by
        have := stay (m - j); rwa [Nat.add_sub_cancel' hm] at this
      obtain ⟨m, hjm, moved, a, ha, same_step⟩ := fairness run hr i hm j fun m hm =>
        ready _ i (holds m) (at_ m hm).1 (noq m (by omega)) (at_ m hm).2.2
      obtain ⟨h1, h2, h3⟩ := at_ m hjm
      have lt := helps _ a i (holds m) h1 (noq m (by omega)) h3 ha
        (by rw [same_step]; exact moved) (by rw [same_step]; exact noq (m + 1) (by omega))
      rw [same_step, h2] at lt
      exact ih _ lt (m + 1) (by omega) (at_ (m + 1) (by omega)).1 rfl
  exact never _ n (Nat.le_refl n) start rfl

theorem leadsTo_of_wider {σ α : Type} {init : σ} {step : σ → α → σ}
    {p wider q : σ → Prop} {assumed : (Nat → α) → Prop}
    (within : ∀ s, Reachable init step s → p s → wider s)
    (h : leadsTo init step assumed wider q) : leadsTo init step assumed p q :=
  ⟨h.1, fun run fair n start => h.2 run fair n (within _ (reachable_states run n) start)⟩

open Classical in
noncomputable def bit (p : Prop) : Nat := if p then 1 else 0

theorem bit_lt {a b : Prop} : bit a < bit b ↔ ¬ a ∧ b := by
  unfold bit; by_cases a <;> by_cases b <;> simp_all

theorem bit_eq {a b : Prop} : bit a = bit b ↔ (a ↔ b) := by
  unfold bit; by_cases a <;> by_cases b <;> simp_all

theorem lex_lt {β γ : Type} {l : β → β → Prop} {m : γ → γ → Prop} {a c : β} {b d : γ} :
    Prod.Lex l m (a, b) (c, d) ↔ l a c ∨ a = c ∧ m b d := by
  simp [Prod.lex_def]

open Classical in
noncomputable def atHelper (c : Nat → Prop) (f : Nat → Nat) : Nat :=
  if h : ∃ u, c u then f (Classical.choose h) else 0

theorem atHelper_eq {c : Nat → Prop} {f : Nat → Nat} {u : Nat} (h : c u)
    (one : ∀ v, c v → v = u) : atHelper c f = f u := by
  have some : ∃ u, c u := ⟨u, h⟩
  unfold atHelper
  rw [dif_pos some, one _ (Classical.choose_spec some)]

theorem total_balance {f g : Nat → Nat} {i m n : Nat} (size : m = n) (hi : i ≤ n)
    (same : ∀ u, u ≠ i → g u = f u) : total g m + f i = total f n + g i := by
  subst size
  induction m with
  | zero =>
    have e : i = 0 := by omega
    subst e
    exact Nat.add_comm _ _
  | succ m ih =>
    simp only [total]
    by_cases e : i = m + 1
    · subst e
      have low : ∀ k, k ≤ m → total g k = total f k := by
        intro k
        induction k with
        | zero => intro _; exact same 0 (by omega)
        | succ k ih => intro le; simp only [total]; rw [ih (by omega), same (k + 1) (by omega)]
      rw [low m (Nat.le_refl m)]
      omega
    · have rest := ih (by omega)
      rw [same (m + 1) (fun h => e h.symm)]
      omega

theorem total_change {f g : Nat → Nat} {i m n : Nat} (size : m = n) (hi : i ≤ n)
    (same : ∀ u, u ≠ i → g u = f u) (less : g i < f i) : total g m < total f n := by
  have balance := total_balance size hi same
  omega

theorem least_or_none (c : Nat → Prop) :
    (∀ u, ¬ c u) ∨ ∃ i, c i ∧ ∀ j, j < i → ¬ c j :=
  (Classical.em (∃ u, c u)).symm.imp (fun h u hu => h ⟨u, hu⟩) fun h => by
    obtain ⟨i, hi, low⟩ := least id h
    exact ⟨i, hi, fun j hj e => absurd (low j e) (Nat.not_le_of_lt hj)⟩

end Temporal
