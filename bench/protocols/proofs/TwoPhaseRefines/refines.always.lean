namespace TwoPhaseRefines

structure Inv (s : State) : Prop where
  zero : s.n = 0 → ∀ r, s.rmState r = .working
  sent : ∀ r, s.tmPrepared r = true → s.preparedSent r = true
  prep : ∀ r, s.preparedSent r = true →
    s.rmState r = .prepared ∨ s.rmState r = .committed ∨ (s.rmState r = .aborted ∧ s.abortSent = true)
  com : s.commitSent = true →
    0 < s.n ∧ s.tmState = .committed ∧ ∀ r, r < s.n → s.tmPrepared r = true
  abo : s.abortSent = true → s.tmState = .aborted
  rmc : ∀ r, s.rmState r = .committed → s.commitSent = true

theorem inv_init : Inv init := by
  constructor <;> simp [init]

theorem inv_step (s : State) (a : Action) (h : Inv s) : Inv (step s a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases a <;> simp only [step] <;> split <;> try exact ⟨h1, h2, h3, h4, h5, h6⟩
  all_goals rename_i g
  all_goals constructor
  all_goals simp only [index] at *
  all_goals grind

theorem inv_run (actions : List Action) : Inv (run actions) := by
  have key : ∀ (l : List Action) (s : State), Inv s → Inv (l.foldl step s) := by
    intro l
    induction l with
    | nil => intro s h; exact h
    | cons a l ih => intro s h; exact ih _ (inv_step s a h)
  exact key actions init inv_init

theorem set_same (rm : Rm → RmState) (r : Rm) (v : RmState) (h : rm r = v) :
    (fun x => if x = r then v else rm x) = rm := by
  funext x
  by_cases e : x = r
  · subst e; simp [h]
  · simp [e]

theorem refines_of_inv (s : State) (h : Inv s) : refines s := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun z => funext (h1 z), fun a => ?_⟩
  -- once commit is sent, every resource manager is prepared or committed
  have hc : s.commitSent = true → canCommit s.n s.rmState := by
    intro c r hr
    have := h4 c
    have := h3 r (h2 r (this.2.2 r hr))
    grind
  cases a <;> simp only [step] <;> split <;> try exact Or.inl rfl
  all_goals rename_i r g
  · exact Or.inr ⟨r, g.1, Or.inl ⟨g.2, rfl⟩⟩
  · refine Or.inr ⟨r, g.1, Or.inr (Or.inr ⟨Or.inl g.2, ?_, rfl⟩)⟩
    intro q _ e
    have := hc (h6 q e) r g.1
    grind
  · rcases hc g.2 r g.1 with e | e
    · exact Or.inr ⟨r, g.1, Or.inr (Or.inl ⟨e, hc g.2, rfl⟩)⟩
    · exact Or.inl (set_same _ _ _ e)
  · have nc : notCommitted s.n s.rmState := by
      intro q _ e
      have := h4 (h6 q e)
      have := h5 g.2
      grind
    cases e : s.rmState r with
    | working => exact Or.inr ⟨r, g.1, Or.inr (Or.inr ⟨Or.inl e, nc, rfl⟩)⟩
    | prepared => exact Or.inr ⟨r, g.1, Or.inr (Or.inr ⟨Or.inr e, nc, rfl⟩)⟩
    | committed => exact absurd e (nc r g.1)
    | aborted => exact Or.inl (set_same _ _ _ e)

theorem refines.always.holds : refines.always :=
  fun actions => refines_of_inv _ (inv_run actions)

end TwoPhaseRefines
