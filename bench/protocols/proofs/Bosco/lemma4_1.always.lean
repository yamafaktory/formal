import Spec.Bosco

namespace Bosco.Plemma4_1

theorem count_succ (n : Nat) (p : Proc → Bool) :
    count (n+1) p = count n p + (if p n = true then 1 else 0) := by
  unfold count proc
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : p n = true <;> simp [h]

theorem count_mono (n : Nat) (p q : Proc → Bool) (h : ∀ i, p i = true → q i = true) :
    count n p ≤ count n q := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count_succ, count_succ]
    have := h n
    by_cases h1 : p n = true
    · simp [h1, this h1]; exact ih
    · simp only [h1]; simp; omega

theorem count_add (n k : Nat) (p q : Proc → Bool)
    (h : ∀ i : Nat, i < k → p i = true → q i = true → False) :
    count n p + count n q ≤ n + (n - k) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count_succ, count_succ]
    have := h n
    by_cases hk : n < k
    · split <;> split <;> rename_i a b <;> first | omega | exact (this hk a b).elim
    · split <;> split <;> omega

/-- The processes that sent `m`, or that are faulty and may claim they did. -/
def may (n f : Nat) (sent : Proc → Bool → Bool) (m : Bool) (p : Proc) : Bool :=
  sent p m || decide (¬ p < n - f)

def backed (n t f : Nat) (sent : Proc → Bool → Bool) : Loc → Prop
  | .d0 => (n + 3 * t) / 2 + 1 ≤ count n (may n f sent false)
  | .d1 => (n + 3 * t) / 2 + 1 ≤ count n (may n f sent true)
  | .u0 => (n - t) / 2 + 1 ≤ count n (may n f sent false)
  | .u1 => (n - t) / 2 + 1 ≤ count n (may n f sent true)
  | _ => True

theorem may_mono (n f : Nat) (a b : Proc → Bool → Bool) (h : ∀ p m, a p m = true → b p m = true)
    (m : Bool) : count n (may n f a m) ≤ count n (may n f b m) := by
  apply count_mono
  intro i hi
  simp only [may, Bool.or_eq_true] at hi ⊢
  exact hi.imp (h i m) id

theorem backed_mono (n t f : Nat) (a b : Proc → Bool → Bool)
    (h : ∀ p m, a p m = true → b p m = true) (l : Loc) (hl : backed n t f a l) :
    backed n t f b l := by
  have h0 := may_mono n f a b h false
  have h1 := may_mono n f a b h true
  cases l <;> simp only [backed] at hl ⊢ <;> omega

structure Inv (s : State) : Prop where
  idle : s.n = 0 → ∀ p m, s.sent p m = false
  bounds : s.n ≠ 0 → 3 * s.t < s.n ∧ s.f ≤ s.t
  fresh : ∀ p, s.pc p = .v0 ∨ s.pc p = .v1 → ∀ m, s.sent p m = false
  once : ∀ p, s.sent p false = true → s.sent p true = true → False
  back : ∀ p, backed s.n s.t s.f s.sent (s.pc p)

theorem inv_init : Inv init := by
  constructor <;> simp [init, backed]

/-- A step that sends nothing and moves `self` to a backed place. -/
theorem inv_goto (s : State) (h : Inv s) (self : Proc) (l : Loc)
    (rc : Proc → Proc → Bool → Bool)
    (h0 : l ≠ .v0) (h1 : l ≠ .v1) (hb : backed s.n s.t s.f s.sent l) :
    Inv { s with rcvd := rc, pc := fun p => if p = self then l else s.pc p } := by
  refine ⟨h.idle, h.bounds, ?_, h.once, ?_⟩
  · intro p hp
    by_cases e : p = self
    · simp [e, h0, h1] at hp
    · simp only [e, if_false] at hp; exact h.fresh p hp
  · intro p
    by_cases e : p = self
    · simpa [e] using hb
    · simpa [e] using h.back p

/-- A step in which `self` sends its first message, `b`. -/
theorem inv_send (s : State) (h : Inv s) (hn : 0 < s.n) (self : Proc) (l : Loc) (b : Bool)
    (rc : Proc → Proc → Bool → Bool)
    (hv : s.pc self = .v0 ∨ s.pc self = .v1) (hl : l = .s0 ∨ l = .s1) :
    Inv { s with
      rcvd := rc
      pc := fun p => if p = self then l else s.pc p
      sent := fun p m => if p = self ∧ m = b then true else s.sent p m } := by
  have hf := h.fresh self hv
  refine ⟨fun e => absurd e (by simp only; omega), h.bounds, ?_, ?_, ?_⟩
  · intro p hp m
    by_cases e : p = self
    · rcases hl with hl | hl <;> simp [e, hl] at hp
    · simp only [e, if_false] at hp
      simpa [e] using h.fresh p hp m
  · intro p
    by_cases e : p = self
    · subst e; cases b <;> simp [hf]
    · simpa [e] using h.once p
  · intro p
    by_cases e : p = self
    · rcases hl with hl | hl <;> simp [e, hl, backed]
    · simp only [e, if_false]
      refine backed_mono _ _ _ s.sent _ ?_ _ (h.back p)
      intro q m hq
      simp [hq]

theorem inv_step (s : State) (a : Action) (h : Inv s) : Inv (step s a) := by
  cases a with
  | start n t f proposes =>
    simp only [step]
    split
    · rename_i hc
      have hs := h.idle hc.1
      refine ⟨fun _ => hs, fun _ => hc.2, fun p _ => hs p, ?_, ?_⟩
      · intro p hp; simp [hs] at hp
      · intro p
        by_cases e : proposes p = true <;> simp [e, backed]
    · exact h
  | move self r what =>
    simp only [step]
    split
    · rename_i hc
      obtain ⟨hn, _, hr, _⟩ := hc
      have hm : ∀ m, count s.n (fun p => r p m) ≤ count s.n (may s.n s.f s.sent m) := by
        intro m
        apply count_mono
        intro i hi
        simp only [may, Bool.or_eq_true, decide_eq_true_eq]
        exact (hr i m hi).2
      have m0 := hm false
      have m1 := hm true
      cases what with
      | none => exact ⟨h.idle, h.bounds, h.fresh, h.once, h.back⟩
      | v0 =>
        dsimp only
        split
        · rename_i hv
          exact inv_send s h hn self .s0 false _ (Or.inl hv) (Or.inl rfl)
        · exact h
      | v1 =>
        dsimp only
        split
        · rename_i hv
          exact inv_send s h hn self .s1 true _ (Or.inr hv) (Or.inr rfl)
        · exact h
      | oneStep0 =>
        dsimp only
        split
        · rename_i g
          exact inv_goto s h self .d0 _ (by simp) (by simp) (Nat.le_trans g.2.2 m0)
        · exact h
      | oneStep1 =>
        dsimp only
        split
        · rename_i g
          exact inv_goto s h self .d1 _ (by simp) (by simp) (Nat.le_trans g.2.2 m1)
        · exact h
      | underlying0 =>
        dsimp only
        split
        · rename_i g
          exact inv_goto s h self .u0 _ (by simp) (by simp) (Nat.le_trans g.2.2.1 m0)
        · exact h
      | underlying1 =>
        dsimp only
        split
        · rename_i g
          exact inv_goto s h self .u1 _ (by simp) (by simp) (Nat.le_trans g.2.2.1 m1)
        · exact h
      | undecided =>
        dsimp only
        split
        · rename_i g
          refine inv_goto s h self _ _ ?_ ?_ ?_
          · split <;> simp
          · split <;> simp
          · split
            · exact Nat.le_trans g.2.2.1 m0
            · exact Nat.le_trans g.2.2.2.1 m1
        · exact h
    · exact h

theorem inv_foldl (actions : List Action) (s : State) (h : Inv s) : Inv (actions.foldl step s) := by
  induction actions generalizing s with
  | nil => exact h
  | cons a as ih => exact ih _ (inv_step s a h)

theorem overlap (s : State) (h : Inv s) :
    count s.n (may s.n s.f s.sent false) + count s.n (may s.n s.f s.sent true)
      ≤ s.n + (s.n - (s.n - s.f)) := by
  apply count_add
  intro i hi h0 h1
  simp only [may, Bool.or_eq_true, decide_eq_true_eq] at h0 h1
  exact h.once i (h0.resolve_right (fun k => k hi)) (h1.resolve_right (fun k => k hi))

end Bosco.Plemma4_1

theorem Bosco.lemma4_1.always.holds : Bosco.lemma4_1.always := by
  intro actions
  have h : Bosco.Plemma4_1.Inv (Bosco.run actions) :=
    Bosco.Plemma4_1.inv_foldl actions _ Bosco.Plemma4_1.inv_init
  intro p q hp _ hd hu
  have b1 := h.back p
  have b2 := h.back q
  rw [hd] at b1
  rw [hu] at b2
  simp only [Bosco.Plemma4_1.backed] at b1 b2
  have o := Bosco.Plemma4_1.overlap _ h
  have hn : (Bosco.run actions).n ≠ 0 := by
    unfold Bosco.correct at hp
    omega
  have b := h.bounds hn
  omega
