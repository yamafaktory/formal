namespace Ewd840Refines


def Inv (s : State) : Prop :=
  0 < s.n → s.tpos < s.n ∧
    ((∀ i, s.tpos < i → i < s.n → s.active i = false) ∨
      (∃ j, j ≤ s.tpos ∧ s.black j = true) ∨ s.tblack = true)

theorem inv_init : Inv init := by
  intro h
  exact absurd h (Nat.lt_irrefl 0)

theorem inv_step (s : State) (a : Action) (h : Inv s) : Inv (step s a) := by
  cases a with
  | start n active black tpos =>
    simp only [step]
    split
    · rename_i g
      intro _
      exact ⟨g.2.2, Or.inr (Or.inr rfl)⟩
    · exact h
  | initiateProbe =>
    simp only [step]
    split
    · rename_i g
      intro _
      have g1 := g.1
      refine ⟨?_, Or.inl ?_⟩
      · show s.n - 1 < s.n
        ((try dsimp only [Node, index, node] at *); omega)
      · intro i h1 h2
        have h1' : s.n - 1 < i := h1
        have h2' : i < s.n := h2
        ((try dsimp only [Node, index, node] at *); omega)
    · exact h
  | passToken i =>
    simp only [step]
    split
    · rename_i g
      obtain ⟨g1, g2, g3, g4⟩ := g
      have g1' : 0 < i := g1
      have g2' : i < s.n := g2
      intro hn
      obtain ⟨_, hc⟩ := h hn
      rw [g3] at hc
      refine ⟨?_, ?_⟩
      · show i - 1 < s.n
        ((try dsimp only [Node, index, node] at *); omega)
      · show (∀ k, i - 1 < k → k < s.n → s.active k = false) ∨
          (∃ j, j ≤ i - 1 ∧ (if j = i then false else s.black j) = true) ∨
          (s.black i || s.tblack) = true
        by_cases hb : s.black i = true
        · right; right; simp [hb]
        by_cases ht : s.tblack = true
        · right; right; simp [ht]
        rcases hc with hc | ⟨j, hj, hjb⟩ | hc
        · left
          intro k hk hkn
          by_cases e : k = i
          · subst e
            rcases g4 with g | g | g
            · exact g
            · exact absurd g hb
            · exact absurd g ht
          · exact hc k (by ((try dsimp only [Node, index, node] at *); omega)) hkn
        · right; left
          have e : j ≠ i := fun e => hb (e ▸ hjb)
          exact ⟨j, by ((try dsimp only [Node, index, node] at *); omega), by rw [if_neg e]; exact hjb⟩
        · exact absurd hc ht
    · exact h
  | sendMsg i j =>
    simp only [step]
    split
    · rename_i g
      obtain ⟨g1, g2, g3, g4⟩ := g
      have g1' : i < s.n := g1
      intro hn
      obtain ⟨hp, hc⟩ := h hn
      refine ⟨hp, ?_⟩
      show (∀ k, s.tpos < k → k < s.n → (if k = j then true else s.active k) = false) ∨
          (∃ k, k ≤ s.tpos ∧ (if k = i ∧ i < j then true else s.black k) = true) ∨
          s.tblack = true
      rcases hc with hc | ⟨k, hk, hkb⟩ | hc
      · have hi : i ≤ s.tpos := by
          apply Nat.le_of_not_lt
          intro hlt
          rw [hc i hlt g1'] at g3
          exact absurd g3 (by decide)
        by_cases hj : s.tpos < j
        · right; left
          exact ⟨i, hi, if_pos ⟨rfl, Nat.lt_of_le_of_lt hi hj⟩⟩
        · left
          intro k hk hkn
          have e : k ≠ j := fun e => hj (e ▸ hk)
          rw [if_neg e]
          exact hc k hk hkn
      · right; left
        refine ⟨k, hk, ?_⟩
        split
        · rfl
        · exact hkb
      · exact Or.inr (Or.inr hc)
    · exact h
  | deactivate i =>
    simp only [step]
    split
    · intro hn
      obtain ⟨hp, hc⟩ := h hn
      refine ⟨hp, ?_⟩
      rcases hc with hc | hc
      · left
        intro k hk hkn
        show (if k = i then false else s.active k) = false
        split
        · rfl
        · exact hc k hk hkn
      · exact Or.inr hc
    · exact h

theorem inv_term (s : State) (h : Inv s) (hn : 0 < s.n) (hd : (view s).detected) :
    terminated s.n s.active := by
  obtain ⟨_, hc⟩ := h hn
  obtain ⟨d1, d2, d3, d4⟩ := hd
  have d1' : s.tpos = 0 := d1
  intro i hi
  have hi' : i < s.n := hi
  rw [d1'] at hc d3 d4
  rcases hc with hc | ⟨j, hj, hjb⟩ | hc
  · by_cases e : i = 0
    · rw [e]; exact d4
    · exact hc i (by ((try dsimp only [Node, index, node] at *); omega)) hi'
  · have e : j = 0 := by ((try dsimp only [Node, index, node] at *); omega)
    rw [e, d3] at hjb
    exact absurd hjb (by decide)
  · rw [d2] at hc
    exact absurd hc (by decide)

/-- A step that keeps `n` and `active`, from a state that detects nothing. -/
theorem quiet (s t : State) (ht : Inv t) (hn : 0 < s.n) (en : t.n = s.n)
    (ea : t.active = s.active) (hd : ¬ (view s).detected) :
    (view s).same (view t) ∨ (view s).next s.n (view t) := by
  by_cases h : (view t).detected
  · right; right; right
    have := inv_term t ht (en ▸ hn) h
    rw [en, ea] at this
    exact ⟨this, h, ea⟩
  · left
    exact ⟨ea, ⟨fun x => absurd x h, fun x => absurd x hd⟩⟩

theorem refines_of_inv (s : State) (h : Inv s) : refines s := by
  intro a hpos
  have h' := inv_step s a h
  have stay : (view s).same (view s) ∨ (view s).next s.n (view s) :=
    Or.inl ⟨rfl, Iff.rfl⟩
  constructor
  · intro h0 hd
    exact inv_term _ h' hpos hd
  · intro hn
    cases a with
    | start n active black tpos =>
      have e : step s (.start n active black tpos) = s := by
        simp only [step]
        exact if_neg (fun g => by have := g.1; ((try dsimp only [Node, index, node] at *); omega))
      rw [e]; exact stay
    | initiateProbe =>
      by_cases g : 0 < s.n ∧ index s.tpos = 0 ∧ (s.tblack = true ∨ s.black s.tpos = true)
      · refine quiet s _ h' hn ?_ ?_ ?_
        · simp only [step]; rw [if_pos g]
        · simp only [step]; rw [if_pos g]
        · rintro ⟨_, d2, d3, _⟩
          rcases g.2.2 with g | g
          · rw [d2] at g; exact absurd g (by decide)
          · rw [d3] at g; exact absurd g (by decide)
      · have e : step s .initiateProbe = s := by simp only [step]; exact if_neg g
        rw [e]; exact stay
    | passToken i =>
      by_cases g : 0 < index i ∧ index i < s.n ∧ s.tpos = i ∧
          (s.active i = false ∨ s.black i = true ∨ s.tblack = true)
      · refine quiet s _ h' hn ?_ ?_ ?_
        · simp only [step]; rw [if_pos g]
        · simp only [step]; rw [if_pos g]
        · rintro ⟨d1, _⟩
          have g1 := g.1
          rw [g.2.2.1] at d1
          ((try dsimp only [Node, index, node] at *); omega)
      · have e : step s (.passToken i) = s := by simp only [step]; exact if_neg g
        rw [e]; exact stay
    | sendMsg i j =>
      by_cases g : index i < s.n ∧ index j < s.n ∧ s.active i = true ∧ j ≠ i
      · have en : (step s (.sendMsg i j)).n = s.n := by simp only [step]; rw [if_pos g]
        have ea : (step s (.sendMsg i j)).active =
            fun x => if x = j then true else s.active x := by
          simp only [step]; rw [if_pos g]
        right; right; left
        refine ⟨i, j, g.1, g.2.1, g.2.2.1, ea, ?_, ?_⟩
        · intro d
          have t := inv_term _ h' hpos d i (by rw [en]; exact g.1)
          rw [ea] at t
          simp [g.2.2.1] at t
        · intro d
          have t := inv_term s h hn d i g.1
          rw [g.2.2.1] at t
          exact absurd t (by decide)
      · have e : step s (.sendMsg i j) = s := by simp only [step]; exact if_neg g
        rw [e]; exact stay
    | deactivate i =>
      by_cases g : index i < s.n ∧ s.active i = true
      · have en : (step s (.deactivate i)).n = s.n := by simp only [step]; rw [if_pos g]
        have ea : (step s (.deactivate i)).active =
            fun x => if x = i then false else s.active x := by
          simp only [step]; rw [if_pos g]
        right; left
        refine ⟨i, g.1, g.2, ea, ?_⟩
        by_cases d : (view (step s (.deactivate i))).detected
        · right
          have t := inv_term _ h' hpos d
          rw [en] at t
          exact ⟨fun _ => t, fun _ => d⟩
        · left
          refine ⟨fun x => absurd x d, fun x => ?_⟩
          have t := inv_term s h hn x i g.1
          rw [g.2] at t
          exact absurd t (by decide)
      · have e : step s (.deactivate i) = s := by simp only [step]; exact if_neg g
        rw [e]; exact stay

theorem inv_foldl (actions : List Action) :
    ∀ s, Inv s → Inv (actions.foldl step s) := by
  induction actions with
  | nil => intro s h; exact h
  | cons a as ih => intro s h; exact ih _ (inv_step s a h)

end Ewd840Refines

theorem Ewd840Refines.refines.always.holds : Ewd840Refines.refines.always := by
  intro actions
  exact Ewd840Refines.refines_of_inv _ (Ewd840Refines.inv_foldl actions _ Ewd840Refines.inv_init)
