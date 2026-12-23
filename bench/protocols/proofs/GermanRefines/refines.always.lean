namespace GermanRefines

theorem step_sim (s : State) (a : Action) :
    view (step s a) = view s ∨ (view s).next (view (step s a)) := by
  cases a with
  | start d => left; simp only [step]; split <;> rfl
  | store i d => left; simp only [step]; split <;> rfl
  | sendReqS i =>
    simp only [step]; split
    · next h => exact .inr ⟨i, .inl ⟨h.2.1, .inl ⟨h.2.2, rfl⟩⟩⟩
    · exact .inl rfl
  | sendReqE i =>
    simp only [step]; split
    · next h =>
      refine .inr ⟨i, .inl ⟨h.2.1, .inr ⟨?_, rfl⟩⟩⟩
      have h3 := h.2.2
      show s.cache i = .invalid ∨ s.cache i = .shared
      cases hc : s.cache i <;> simp_all
    · exact .inl rfl
  | recvReq i =>
    simp only [step]; split
    · next h => exact .inr ⟨i, .inr (.inl ⟨h.1, h.2, rfl⟩)⟩
    · exact .inl rfl
  | sendInv i =>
    simp only [step]; split
    · next h => exact .inr ⟨i, .inr (.inr (.inl ⟨h.1, h.2.1, h.2.2, rfl⟩))⟩
    · exact .inl rfl
  | sendInvAck i =>
    simp only [step]; split
    · next h => exact .inr ⟨i, .inr (.inr (.inr (.inl ⟨h.1, h.2, rfl⟩)))⟩
    · exact .inl rfl
  | recvInvAck i =>
    simp only [step]; split
    · next h =>
      refine .inr ⟨i, .inr (.inr (.inr (.inr (.inl ⟨h.1, h.2, ?_⟩))))⟩
      split
      · rfl
      · next hx =>
        have hx : s.exGntd = false := by simpa using hx
        simp only [view, hx]; rfl
    · exact .inl rfl
  | sendGnt i =>
    simp only [step]; split
    · next h =>
      exact .inr ⟨i, .inr (.inr (.inr (.inr (.inr (.inl
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, rfl⟩)))))⟩
    · exact .inl rfl
  | recvGnt i =>
    simp only [step]; split
    · next h => exact .inr ⟨i, .inr (.inr (.inr (.inr (.inr (.inr ⟨h, rfl⟩)))))⟩
    · exact .inl rfl

theorem idle_step (s : State) (a : Action)
    (h : s.started = false → view s = Control.init) :
    (step s a).started = false → view (step s a) = Control.init := by
  by_cases hs : s.started = false
  · have hv := h hs
    simp only [view, Control.init, Control.mk.injEq] at hv
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hv
    intro _
    cases a <;> simp_all [step, view, Control.init]
  · have : (step s a).started = s.started := by
      cases a <;> simp only [step] <;> (repeat' split) <;> simp_all
    intro h'
    exact absurd (this ▸ h') hs

theorem idle_foldl (as : List Action) (s : State)
    (h : s.started = false → view s = Control.init) :
    (as.foldl step s).started = false → view (as.foldl step s) = Control.init := by
  induction as generalizing s with
  | nil => exact h
  | cons a as ih => exact ih _ (idle_step s a h)

theorem refines.always.holds : refines.always := by
  intro actions
  exact ⟨idle_foldl actions init (fun _ => rfl), step_sim _⟩

end GermanRefines
