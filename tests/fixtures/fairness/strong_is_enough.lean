namespace Door

theorem possible : ∃ run, Temporal.weak init step (· = .turn) run ∧
    Temporal.strong init step entering run := by
  have : Nonempty Action := ⟨.turn⟩
  obtain ⟨run, fair⟩ := Temporal.strong_possible init step
    fun i => if i = 0 then (· = Action.turn) else entering
  exact ⟨run, Temporal.weak_of_strong (fair 0), fair 1⟩

theorem strong_is_enough.holds : strong_is_enough := by
  refine Temporal.eventually_of_leadsTo (p := fun _ => True) trivial ?_
  refine Temporal.leadsTo_of_strong (inv := fun _ => True) Nat.lt_wfRel.wf (fun _ : Unit => entering)
    (fun _ h _ => h.2) possible Temporal.always_true (fun _ => 0) (fun _ => ())
    (fun _ _ _ _ _ => .inr ⟨trivial, .inr ⟨rfl, rfl⟩⟩) (fun _ _ => ?_) ?_
  · refine Temporal.leadsTo_of_weak (inv := fun _ => True) Nat.lt_wfRel.wf
      (fun _ : Unit => (· = .turn)) (fun _ h _ => h.1) possible Temporal.always_true
      (fun _ => 0) (fun _ => ()) ?_ ?_ ?_
    · exact fun _ _ _ p _ => .inr ⟨p, .inr ⟨rfl, rfl⟩⟩
    · intro ⟨opened, inside⟩ _ _ waits
      refine ⟨.turn, rfl, ?_⟩
      cases opened <;> cases inside <;> simp_all [step]
    · intro ⟨opened, inside⟩ a _ _ waits turns moves
      subst turns
      refine .inl ?_
      have : inside = false := by cases inside <;> simp_all
      cases opened
      · exact .inr (.inr ⟨.enter, rfl, by simp [step, this]⟩)
      · exact absurd (.inr (.inr ⟨.enter, rfl, by simp [step, this]⟩)) waits
  · intro ⟨opened, inside⟩ a _ _ outside enters moves
    subst enters
    cases opened <;> simp_all [step]

end Door
