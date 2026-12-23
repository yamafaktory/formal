namespace OpenAddressing.SortedProof

theorem always_of_step {P : State → Prop} (h0 : P init) (hs : ∀ s a, P s → P (step s a))
    (l : List Action) : P (run l) := by
  have key : ∀ (l : List Action) (s : State), P s → P (l.foldl step s) := by
    intro l
    induction l with
    | nil => intro s h; exact h
    | cons a l ih => intro s h; exact ih _ (hs s a h)
  exact key l init h0

theorem le_largest {l : List Int} (h : l.Pairwise (· < ·)) (x : Int) (hx : x ∈ l) :
    x ≤ largest l := by
  rcases List.eq_nil_or_concat l with rfl | ⟨m, b, rfl⟩
  · simp at hx
  · simp only [List.concat_eq_append] at *
    rw [List.pairwise_append] at h
    have hb : largest (m ++ [b]) = b := by simp [largest]
    rw [hb]
    rcases List.mem_append.1 hx with hx | hx
    · exact Int.le_of_lt (h.2.2 x hx b (by simp))
    · simp at hx
      exact Int.le_of_eq hx

theorem mem_smaller {old new : List Int} {f g : Int} (h : g ∈ smaller old new f) :
    g ∈ old ∧ g < f ∧ largest new < g := by
  simpa [smaller] using h

theorem sorted_flush {old new : List Int} {f : Int}
    (ho : old.Pairwise (· < ·)) (hn : new.Pairwise (· < ·)) (hf : largest new < f) :
    (new ++ smaller old new f ++ [f]).Pairwise (· < ·) := by
  have hl := le_largest hn
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨hn, ho.filter _, ?_⟩, by simp, ?_⟩
  · intro a ha b hb
    exact Int.lt_of_le_of_lt (hl a ha) (mem_smaller hb).2.2
  · intro a ha b hb
    simp at hb
    subst hb
    rcases List.mem_append.1 ha with ha | ha
    · exact Int.lt_of_le_of_lt (hl a ha) hf
    · exact (mem_smaller ha).2.1

theorem sorted_merge {old new : List Int}
    (ho : old.Pairwise (· < ·)) (hn : new.Pairwise (· < ·)) :
    (new ++ larger old new).Pairwise (· < ·) := by
  have hl := le_largest hn
  unfold larger
  split
  · next h => subst h; simpa using ho
  · rw [List.pairwise_append]
    refine ⟨hn, ho.filter _, ?_⟩
    intro a ha b hb
    have hb' : largest new < b := by simpa using (List.mem_filter.1 hb).2
    exact Int.lt_of_le_of_lt (hl a ha) hb'

theorem sorted_flushed {s : State} (p : Writer) (h : sorted s) : sorted (flushed s p) := by
  obtain ⟨ho, hn⟩ := h
  unfold flushed
  dsimp only
  split
  · exact ⟨ho, hn⟩
  · next f _ =>
    split
    · next hf => exact ⟨ho, sorted_flush ho hn hf.1⟩
    · exact ⟨ho, hn⟩

theorem sorted_move {s : State} (p : Writer) (a : Action) (h : sorted s) :
    sorted (move s p a) := by
  cases a with
  | flush q =>
    simp only [move]
    split
    · split
      · exact sorted_flushed p h
      · exact ⟨sorted_merge h.1 h.2, List.Pairwise.nil⟩
    · exact h
  | _ =>
    simp only [move, goto]
    repeat' split
    all_goals exact h

theorem sorted_step (s : State) (a : Action) (h : sorted s) : sorted (step s a) := by
  unfold step
  split
  · split
    · exact h
    · exact ⟨List.Pairwise.nil, List.Pairwise.nil⟩
  · split
    · exact sorted_move _ _ h
    · exact h
  · exact h

end OpenAddressing.SortedProof

theorem OpenAddressing.sorted.always.holds : OpenAddressing.sorted.always :=
  OpenAddressing.SortedProof.always_of_step ⟨List.Pairwise.nil, List.Pairwise.nil⟩
    OpenAddressing.SortedProof.sorted_step
