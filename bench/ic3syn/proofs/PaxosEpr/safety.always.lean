namespace PaxosEpr.Proof

structure Good (s : State) : Prop where
  one_value : ∀ r v w, s.proposal r v = true → s.proposal r w = true → v = w
  voted : ∀ n r v, s.vote n r v = true → s.proposal r v = true
  left : ∀ n r b, s.one_b n r = true → b < r → s.left_rnd n b = true
  decided : ∀ n r v, s.decision n r v = true →
    ∃ a b, a < b ∧ b < 3 ∧ s.vote a r v = true ∧ s.vote b r v = true
  choosable : ∀ r1 r2 v1 v2, r1 < r2 → s.proposal r2 v2 = true → v1 ≠ v2 →
    ∀ a b, a < b → b < 3 →
      (s.left_rnd a r1 = true ∧ s.vote a r1 v1 = false) ∨
        (s.left_rnd b r1 = true ∧ s.vote b r1 v1 = false)

theorem two {q : List Nat} (h : quorum q) : ∃ a b, a < b ∧ b < 3 ∧ a ∈ q ∧ b ∈ q := by
  obtain ⟨nodup, below, many⟩ := h
  match q, nodup, below, many with
  | [], _, _, many => simp [size] at many
  | [_], _, _, many => simp [size] at many
  | x :: y :: rest, nodup, below, _ =>
    have hx := below x (by simp)
    have hy := below y (by simp)
    have : x ≠ y := by intro e; simp [e] at nodup
    simp only [size] at hx hy
    rcases Nat.lt_or_gt_of_ne this with lt | gt
    · exact ⟨x, y, lt, hy, by simp, by simp⟩
    · exact ⟨y, x, gt, hx, by simp, by simp⟩

theorem meets {q : List Nat} (h : quorum q) {a b : Nat} (lt : a < b) (hb : b < 3) :
    a ∈ q ∨ b ∈ q := by
  obtain ⟨x, y, xy, hy, mx, my⟩ := two h
  have : a = x ∨ a = y ∨ b = x ∨ b = y := by omega
  rcases this with e | e | e | e <;> subst e <;> simp [mx, my]

theorem good_init : Good init := by
  constructor <;> simp [init]

theorem good_step (s : State) (a : Action) (h : Good s) : Good (step s a) := by
  obtain ⟨one, voted, left, decided, choosable⟩ := h
  cases a with
  | send1a r =>
    exact ⟨one, voted, left, decided, choosable⟩
  | joinRound n r =>
    simp only [step]
    split
    · refine ⟨one, voted, ?_, decided, ?_⟩ <;> grind
    · exact ⟨one, voted, left, decided, choosable⟩
  | propose r v q =>
    simp only [step]
    split
    · rename_i guard
      obtain ⟨hq, joined, fresh, quiet⟩ := guard
      refine ⟨by grind, by grind, left, decided, ?_⟩
      intro r1 r2 v1 v2 lt new ne a b ab hb
      rcases meets hq ab hb with m | m <;> grind
    · exact ⟨one, voted, left, decided, choosable⟩
  | proposeMax r v top q =>
    simp only [step]
    split
    · rename_i guard
      obtain ⟨hq, joined, fresh, low, ⟨w, mw, hw⟩, latest⟩ := guard
      refine ⟨by grind, by grind, left, decided, ?_⟩
      intro r1 r2 v1 v2 lt new ne a b ab hb
      by_cases old : s.proposal r2 v2 = true
      · exact choosable r1 r2 v1 v2 lt old ne a b ab hb
      have e : r2 = r ∧ v2 = v := by grind
      obtain ⟨rfl, rfl⟩ := e
      by_cases before : r1 < top
      · exact choosable r1 top v1 v2 before (voted _ _ _ hw) ne a b ab hb
      have none : ∀ x ∈ q, s.left_rnd x r1 = true ∧ s.vote x r1 v1 = false := by
        intro x mx
        refine ⟨left x r2 r1 (joined x mx) lt, ?_⟩
        cases seen : s.vote x r1 v1 with
        | false => rfl
        | true =>
          have := latest x mx r1 v1 lt seen
          have e : r1 = top := by omega
          subst e
          exact absurd (one _ _ _ (voted _ _ _ seen) (voted _ _ _ hw)) ne
      rcases meets hq ab hb with m | m
      · exact .inl (none a m)
      · exact .inr (none b m)
    · exact ⟨one, voted, left, decided, choosable⟩
  | castVote n v r =>
    simp only [step]
    split
    · refine ⟨one, by grind, left, ?_, ?_⟩
      · intro m b w hd
        obtain ⟨x, y, xy, hy, vx, vy⟩ := decided m b w hd
        exact ⟨x, y, xy, hy, by grind, by grind⟩
      · intro r1 r2 v1 v2 lt new ne a b ab hb
        have := choosable r1 r2 v1 v2 lt new ne a b ab hb
        grind
    · exact ⟨one, voted, left, decided, choosable⟩
  | decide n r v q =>
    simp only [step]
    split
    · rename_i guard
      obtain ⟨hq, all⟩ := guard
      refine ⟨one, voted, left, ?_, choosable⟩
      intro m b w hd
      by_cases old : s.decision m b w = true
      · exact decided m b w old
      have e : b = r ∧ w = v := by grind
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨x, y, xy, hy, mx, my⟩ := two hq
      exact ⟨x, y, xy, hy, all x mx, all y my⟩
    · exact ⟨one, voted, left, decided, choosable⟩

theorem good_run (actions : List Action) : Good (run actions) := by
  have key : ∀ (l : List Action) (s : State), Good s → Good (l.foldl step s) := by
    intro l
    induction l with
    | nil => intro s h; exact h
    | cons a l ih => intro s h; exact ih _ (good_step s a h)
  exact key actions init good_init

/-- Two decisions name the same value. In the same round it is the value proposed there. In
different rounds the earlier value could still be chosen, and then no other value is proposed. -/
theorem agree {s : State} (h : Good s) {n m r b v w : Nat} (le : r ≤ b)
    (first : s.decision n r v = true) (second : s.decision m b w = true) : v = w := by
  obtain ⟨x, y, xy, hy, vx, vy⟩ := h.decided _ _ _ first
  obtain ⟨x', _, _, _, vx', _⟩ := h.decided _ _ _ second
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · by_cases e : v = w
    · exact e
    · have := h.choosable r b v w lt (h.voted _ _ _ vx') e x y xy hy
      simp [vx, vy] at this
  · exact h.one_value _ _ _ (h.voted _ _ _ vx) (h.voted _ _ _ vx')

end PaxosEpr.Proof

theorem PaxosEpr.safety.always.holds : PaxosEpr.safety.always := by
  intro actions n1 n2 r1 r2 v1 v2 d1 d2
  have h := PaxosEpr.Proof.good_run actions
  rcases Nat.le_total r1 r2 with le | le
  · exact PaxosEpr.Proof.agree h le d1 d2
  · exact (PaxosEpr.Proof.agree h le d2 d1).symm
