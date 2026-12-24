namespace Temporal

protected def closed {σ α : Type} [DecidableEq σ] (init : σ) (step : σ → α → σ) (p : σ → Prop)
    [DecidablePred p] (actions : List α) (t : Table (σ × List Nat)) : Bool :=
  (t.find 0).any (fun e => decide (e.1 = init)) &&
  t.every fun e =>
    decide (p e.1) && (Nat.beq actions.length e.2.length &&
      (actions.zip e.2).all fun m =>
        (t.find m.2).any fun next => decide (step e.1 m.1 = next.1))

theorem always_of_closed {σ α : Type} [DecidableEq σ] {init : σ} {step : σ → α → σ}
    {p : σ → Prop} [DecidablePred p] {actions : List α} (complete : ∀ b, b ∈ actions)
    {t : Table (σ × List Nat)} (h : Temporal.closed init step p actions t = true)
    (run : List α) : p (run.foldl step init) := by
  simp only [Temporal.closed, Bool.and_eq_true] at h
  obtain ⟨first, all⟩ := h
  suffices ∀ (run : List α) (s : σ), (∃ i e, t.find i = some e ∧ e.1 = s) → p (run.foldl step s) by
    refine this run init ?_
    obtain ⟨e, he, same⟩ := (Option.any_eq_true _ _).mp first
    exact ⟨0, e, he, of_decide_eq_true same⟩
  intro run
  induction run with
  | nil =>
    rintro s ⟨i, e, he, rfl⟩
    have row := Table.every_find all he
    simp only [Bool.and_eq_true] at row
    exact of_decide_eq_true row.1
  | cons a run ih =>
    rintro s ⟨i, e, he, rfl⟩
    have row := Table.every_find all he
    simp only [Bool.and_eq_true] at row
    obtain ⟨k, hk⟩ := zip_covers (Nat.eq_of_beq_eq_true row.2.1) a (complete a)
    obtain ⟨next, hn, same⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp row.2.2 _ hk)
    exact ih _ ⟨k, next, hn, (of_decide_eq_true same).symm⟩

end Temporal
