namespace OpenAddressing.CompleteProof

theorem always_of_step {P : State → Prop} (h0 : P init) (hs : ∀ s a, P s → P (step s a))
    (l : List Action) : P (run l) := by
  have key : ∀ (l : List Action) (s : State), P s → P (l.foldl step s) := by
    intro l
    induction l with
    | nil => intro s h; exact h
    | cons a l ih => intro s h; exact ih _ (hs s a h)
  exact key l init h0

/-- History holds only known fingerprints, a busy writer holds a known fingerprint, and a writer
that is done saw every fingerprint in the history. -/
def Known (s : State) : Prop :=
  (∀ f, s.history f → f ∈ s.const.fps) ∧
  (∀ p, s.pc p ≠ .pick → s.pc p ≠ .done → s.fp p ∈ s.const.fps) ∧
  (∀ p, s.pc p = .done → ∀ f ∈ s.const.fps, s.history f)

theorem known_flushed (s : State) (p : Writer) :
    (flushed s p).history = s.history ∧ (flushed s p).const = s.const ∧
      (flushed s p).pc = s.pc ∧ (flushed s p).fp = s.fp := by
  unfold flushed
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem known_move {s : State} (p : Writer) (a : Action) (h : Known s) : Known (move s p a) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases a with
  | flush q =>
    simp only [move]
    split
    · split
      · obtain ⟨e1, e2, e3, e4⟩ := known_flushed s p
        unfold Known
        rw [e1, e2, e3, e4]
        exact ⟨h1, h2, h3⟩
      · refine ⟨h1, ?_, ?_⟩ <;> (intro q; have := h2 q; have := h3 q; have := h2 p
                                 simp only [goto, update]; grind)
    · exact ⟨h1, h2, h3⟩
  | _ =>
    simp only [move, goto]
    repeat' split
    all_goals
      first
      | exact ⟨h1, h2, h3⟩
      | (refine ⟨?_, ?_, ?_⟩
         · intro f; have := h1 f; have := h2 p; simp only [update]; grind
         · intro q; have := h2 q; have := h2 p; simp only [update]; grind
         · intro q; have := h3 q; have := h3 p; simp only [update]; grind)

theorem known_step (s : State) (a : Action) (h : Known s) : Known (step s a) := by
  unfold step
  split
  · split
    · exact h
    · refine ⟨?_, ?_, ?_⟩ <;> simp [begun]
  · split
    · exact known_move _ _ h
    · exact h
  · exact h

end OpenAddressing.CompleteProof

theorem OpenAddressing.complete_as_safety.always.holds :
    OpenAddressing.complete_as_safety.always := by
  intro l
  have h := OpenAddressing.CompleteProof.always_of_step (P := OpenAddressing.CompleteProof.Known)
    (by refine ⟨?_, ?_, ?_⟩ <;> simp [OpenAddressing.init, OpenAddressing.begun])
    OpenAddressing.CompleteProof.known_step l
  intro p _ hd f
  exact ⟨h.1 f, h.2.2 p hd f⟩
