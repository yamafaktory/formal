namespace Temporal

def looped {α : Type} (before : List α) (first : α) (rest : List α) (i : Nat) : α :=
  if h : i < before.length then before[i] else cycle first rest (i - before.length)

theorem cycle_around {α : Type} {first : α} {rest : List α} (j : Nat) {k : Nat}
    (h : k < (first :: rest).length) :
    cycle first rest (k + (first :: rest).length * j) = (first :: rest)[k] := by
  have small : (k + (first :: rest).length * j) % (rest.length + 1) = k := by
    rw [List.length_cons, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt h
  rw [cycle, small, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem states_before {σ α : Type} {init : σ} {step : σ → α → σ} {before : List α} {first : α}
    {rest : List α} (k : Nat) (h : k ≤ before.length) :
    states init step (looped before first rest) k = (before.take k).foldl step init := by
  induction k with
  | zero => simp [states]
  | succ k ih =>
    have lt : k < before.length := h
    simp only [states, ih (Nat.le_of_lt h), looped, dite_eq_left lt,
      List.take_succ_eq_append_getElem lt, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem states_around {σ α : Type} {init s : σ} {step : σ → α → σ} {before : List α} {first : α}
    {rest : List α} (reached : before.foldl step init = s)
    (around : (first :: rest).foldl step s = s) (j k : Nat) (h : k ≤ (first :: rest).length) :
    states init step (looped before first rest)
      (before.length + (first :: rest).length * j + k) = ((first :: rest).take k).foldl step s := by
  induction j generalizing k with
  | zero =>
    induction k with
    | zero =>
      have := states_before (init := init) (step := step) (first := first) (rest := rest)
        before.length (Nat.le_refl _)
      rw [List.take_length, reached] at this
      simpa using this
    | succ k ih =>
      have lt : k < (first :: rest).length := h
      have now := ih (Nat.le_of_lt h)
      have turn : looped before first rest (before.length + (first :: rest).length * 0 + k) =
          (first :: rest)[k] := by
        have := cycle_around (first := first) (rest := rest) 0 lt
        rw [looped, dite_eq_right (by omega)]
        simpa using this
      rw [← Nat.add_assoc, states, now, turn, List.take_succ_eq_append_getElem lt,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
  | succ j ih =>
    have back : states init step (looped before first rest)
        (before.length + (first :: rest).length * (j + 1)) = s := by
      have := ih (first :: rest).length (Nat.le_refl _)
      rw [List.take_length, around] at this
      rw [Nat.mul_succ, ← Nat.add_assoc]; exact this
    induction k with
    | zero => simpa using back
    | succ k ih' =>
      have lt : k < (first :: rest).length := h
      have turn : looped before first rest (before.length + (first :: rest).length * (j + 1) + k) =
          (first :: rest)[k] := by
        have : before.length + (first :: rest).length * (j + 1) + k - before.length =
            k + (first :: rest).length * (j + 1) := by omega
        rw [looped, dite_eq_right (by omega), this]
        exact cycle_around (j + 1) lt
      rw [← Nat.add_assoc, states, ih' (Nat.le_of_lt h), turn, List.take_succ_eq_append_getElem lt,
        List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A run refutes a property when `p` holds after `lead`, no later state reaches `q`, and each group
of the assumption moves in the loop at its end or cannot act in one state of that loop. -/
theorem not_leadsTo_of_loop {σ α ι : Type} {init : σ} (s : σ) {step : σ → α → σ} {p q : σ → Prop}
    {assumed : (Nat → α) → Prop} (groups : ι → α → Prop) (member : ι → Prop)
    (lead before : List α) (first : α) (rest : List α)
    (fairness : ∀ run, (∀ i, member i → weak init step (groups i) run) → assumed run)
    (reached : (lead ++ before).foldl step init = s) (around : (first :: rest).foldl step s = s)
    (waits : p (lead.foldl step init))
    (between : ∀ k, k < before.length → ¬ q ((lead ++ before.take k).foldl step init))
    (never : ∀ k, k < (first :: rest).length → ¬ q (((first :: rest).take k).foldl step s))
    (served : ∀ i, member i → ∃ k, k < (first :: rest).length ∧
      (¬ enabled step (groups i) (((first :: rest).take k).foldl step s) ∨
        taken step (groups i) (((first :: rest).take k).foldl step s)
          (((first :: rest).take (k + 1)).foldl step s))) :
    ¬ leadsTo init step assumed p q := by
  intro ⟨_, h⟩
  have at_ := fun j k h => states_around (init := init) (k := k) reached around j h
  have early := fun k h => states_before (init := init) (step := step) (first := first)
    (rest := rest) (before := lead ++ before) k h
  have fair : assumed (looped (lead ++ before) first rest) := by
    refine fairness _ fun i hi n on => ?_
    obtain ⟨k, hk, case⟩ := served i hi
    have late : n ≤ (lead ++ before).length + (first :: rest).length * n + k := by
      have : n ≤ (first :: rest).length * n := Nat.le_mul_of_pos_left n (by simp)
      omega
    rcases case with idle | moved
    · exact absurd (on _ late) (by rw [at_ n k (Nat.le_of_lt hk)]; exact idle)
    · refine ⟨_, late, ?_⟩
      rw [Nat.add_assoc _ k 1, at_ n k (Nat.le_of_lt hk), at_ n (k + 1) hk]
      exact moved
  obtain ⟨m, hm, hq⟩ := h _ fair lead.length (by
    rw [early lead.length (by simp), List.take_left']
    · exact waits
    · rfl)
  by_cases tail : m < (lead ++ before).length
  · rw [early m (Nat.le_of_lt tail), List.take_append, List.take_of_length_le hm] at hq
    exact between (m - lead.length) (by rw [List.length_append] at tail; omega) hq
  have split := Nat.div_add_mod (m - (lead ++ before).length) (first :: rest).length
  have lt := Nat.mod_lt (m - (lead ++ before).length) (y := (first :: rest).length) (by simp)
  have : m = (lead ++ before).length +
      (first :: rest).length * ((m - (lead ++ before).length) / (first :: rest).length) +
      (m - (lead ++ before).length) % (first :: rest).length := by omega
  rw [this, at_ _ _ (Nat.le_of_lt lt)] at hq
  exact never _ lt hq

end Temporal
