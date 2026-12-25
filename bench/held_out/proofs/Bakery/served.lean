namespace Temporal

theorem sum_le {f g : Nat → Nat} (n : Nat) (h : ∀ j, j ≤ n → g j ≤ f j) : total g n ≤ total f n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    have := ih fun j hj => h j (by omega)
    have := h (n + 1) (Nat.le_refl _)
    simp only [total]; omega

theorem sum_falls {f g : Nat → Nat} {n i : Nat} (hi : i ≤ n) (h : ∀ j, j ≤ n → g j ≤ f j)
    (less : g i < f i) : total g n < total f n := by
  induction n with
  | zero =>
    have e : i = 0 := by omega
    subst e; exact less
  | succ n ih =>
    simp only [total]
    by_cases e : i = n + 1
    · subst e
      have := sum_le n fun j hj => h j (by omega)
      omega
    · have := ih (by omega) fun j hj => h j (by omega)
      have := h (n + 1) (Nat.le_refl _)
      omega

theorem leadsTo_of_helper {σ α β ι : Type} {init : σ} {step : σ → α → σ}
    {p q inv : σ → Prop} {assumed : (Nat → α) → Prop} {less : β → β → Prop}
    (founded : WellFounded less) (groups : ι → α → Prop) (member : ι → Prop)
    (fairness : ∀ run, assumed run → ∀ i, member i → weak init step (groups i) run)
    (possible : ∃ run, assumed run) (invariant : always init step inv) (μ : σ → β)
    (helper : σ → ι → Prop)
    (some_helper : ∀ s, inv s → p s → ¬ q s → ∃ i, member i ∧ helper s i)
    (kept : ∀ s a, inv s → p s → ¬ q s → ¬ q (step s a) →
      p (step s a) ∧ (less (μ (step s a)) (μ s) ∨ μ (step s a) = μ s))
    (same : ∀ s a i, inv s → p s → ¬ q s → helper s i → ¬ q (step s a) →
      less (μ (step s a)) (μ s) ∨ helper (step s a) i)
    (ready : ∀ s i, inv s → p s → ¬ q s → helper s i → enabled step (groups i) s)
    (helps : ∀ s a i, inv s → p s → ¬ q s → helper s i → groups i a → step s a ≠ s →
      ¬ q (step s a) → less (μ (step s a)) (μ s)) :
    leadsTo init step assumed p q := by
  refine ⟨possible, fun run hr n start => Classical.byContradiction fun none => ?_⟩
  have holds : ∀ j, inv (states init step run j) := fun j => invariant _ (reachable_states run j)
  have noq : ∀ m, n ≤ m → ¬ q (states init step run m) := fun m hm hq => none ⟨m, hm, hq⟩
  have never : ∀ k j, n ≤ j → p (states init step run j) → μ (states init step run j) = k →
      False := by
    intro k
    induction k using founded.induction with
    | _ k ih =>
      intro j hj hp hk
      obtain ⟨i, hm, hi⟩ := some_helper _ (holds j) hp (noq j hj)
      have stay : ∀ d, p (states init step run (j + d)) ∧ μ (states init step run (j + d)) = k ∧
          helper (states init step run (j + d)) i := by
        intro d
        induction d with
        | zero => exact ⟨hp, hk, hi⟩
        | succ d hd =>
          obtain ⟨h1, h2, h3⟩ := hd
          have now := noq (j + d) (by omega)
          have next : ¬ q (step (states init step run (j + d)) (run (j + d))) :=
            noq (j + d + 1) (by omega)
          obtain ⟨hp', le⟩ := kept _ (run (j + d)) (holds _) h1 now next
          have flat : ¬ less (μ (step (states init step run (j + d)) (run (j + d)))) k :=
            fun lt => ih _ lt (j + d + 1) (by omega) hp' rfl
          rw [h2] at le
          have hs := same _ (run (j + d)) i (holds _) h1 now h3 next
          rw [h2] at hs
          exact ⟨hp', le.resolve_left flat, hs.resolve_left flat⟩
      have at_ : ∀ m, j ≤ m → p (states init step run m) ∧ μ (states init step run m) = k ∧
          helper (states init step run m) i := fun m hm => by
        have := stay (m - j); rwa [Nat.add_sub_cancel' hm] at this
      obtain ⟨m, hjm, moved, a, ha, same_step⟩ := fairness run hr i hm j fun m hm =>
        ready _ i (holds m) (at_ m hm).1 (noq m (by omega)) (at_ m hm).2.2
      obtain ⟨h1, h2, h3⟩ := at_ m hjm
      have lt := helps _ a i (holds m) h1 (noq m (by omega)) h3 ha
        (by rw [same_step]; exact moved) (by rw [same_step]; exact noq (m + 1) (by omega))
      rw [same_step, h2] at lt
      exact ih _ lt (m + 1) (by omega) (at_ (m + 1) (by omega)).1 rfl
  exact never _ n (Nat.le_refl n) start rfl

open Classical in
noncomputable def bit (p : Prop) : Nat := if p then 1 else 0

end Temporal

namespace Bakery

theorem most_le (f : Nat → Nat) : ∀ {n u : Nat}, u < n → f u ≤ most f n
  | n + 1, u, h => by
    simp only [most]
    by_cases e : u = n
    · subst e; omega
    · have := most_le f (n := n) (u := u) (by omega); omega

def below (s : State) : Prop := ∀ u, s.pc u ≠ .idle → u < s.n
def zeros (s : State) : Prop := ∀ u, s.number u = 0 ↔ s.pc u = .idle
def apart (s : State) : Prop := ∀ u w, s.number u ≠ 0 → s.number u = s.number w → u = w
def low (s : State) : Prop := ∀ u w, s.pc u = .critical → s.number w = 0 ∨ s.number u ≤ s.number w

def before (t : Nat) (s : State) (u : Nat) : Nat :=
  if s.pc u ≠ .idle ∧ s.number u < s.number t then (if s.pc u = .critical then 1 else 2) else 0
def spare (s : State) (u : Nat) : Nat := if s.pc u = .idle then 1 else 0

def rank (t : Nat) (s : State) : Nat × Nat := (Temporal.total (before t s) s.n, Temporal.total (spare s) s.n)

def down (x y : Nat × Nat) : Prop := x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2

theorem founded : WellFounded (fun x y : Nat × Nat => down x y) := by
  refine Subrelation.wf (r := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).rel) ?_ (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [down] at h
  simp only [Prod.lex, WellFoundedRelation.rel, Prod.lex_def]
  exact h

def inv (n : Nat) (s : State) : Prop := s.n = n ∧ below s ∧ zeros s ∧ apart s ∧ low s

theorem ask_below (s s2 : State) (i : Node) (h0 : below s) (h1 : zeros s) (h2 : apart s) (h3 : low s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.number hs) u
    have n0 := congrArg State.n hs
    clear hs ne
    dsimp only at *
    have big : ∀ u, s.number u ≤ most s.number s.n := fun u => by
      by_cases h : u < s.n
      · exact most_le _ h
      · have := (h1 u).2 (Classical.byContradiction fun x => h (h0 u x)); omega
    generalize most s.number s.n = m at *
    simp only [below, zeros, apart, low] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem ask_zeros (s s2 : State) (i : Node) (h0 : below s) (h1 : zeros s) (h2 : apart s) (h3 : low s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : zeros s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.number hs) u
    have n0 := congrArg State.n hs
    clear hs ne
    dsimp only at *
    have big : ∀ u, s.number u ≤ most s.number s.n := fun u => by
      by_cases h : u < s.n
      · exact most_le _ h
      · have := (h1 u).2 (Classical.byContradiction fun x => h (h0 u x)); omega
    generalize most s.number s.n = m at *
    simp only [below, zeros, apart, low] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem ask_apart (s s2 : State) (i : Node) (h0 : below s) (h1 : zeros s) (h2 : apart s) (h3 : low s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.number hs) u
    have n0 := congrArg State.n hs
    clear hs ne
    dsimp only at *
    have big : ∀ u, s.number u ≤ most s.number s.n := fun u => by
      by_cases h : u < s.n
      · exact most_le _ h
      · have := (h1 u).2 (Classical.byContradiction fun x => h (h0 u x)); omega
    generalize most s.number s.n = m at *
    simp only [below, zeros, apart, low] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem ask_low (s s2 : State) (i : Node) (h0 : below s) (h1 : zeros s) (h2 : apart s) (h3 : low s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : low s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.number hs) u
    have n0 := congrArg State.n hs
    clear hs ne
    dsimp only at *
    have big : ∀ u, s.number u ≤ most s.number s.n := fun u => by
      by_cases h : u < s.n
      · exact most_le _ h
      · have := (h1 u).2 (Classical.byContradiction fun x => h (h0 u x)); omega
    generalize most s.number s.n = m at *
    simp only [below, zeros, apart, low] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem ask_down (s s2 : State) (t : Nat) (i : Node) (h0 : below s) (h1 : zeros s) (h2 : apart s) (h3 : low s) (hs : s2 = step s (.ask i)) (ht : t < s.n)
    (hp : s.pc t = .waiting) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : down (rank t s2) (rank t s) := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.number hs) u
    have n0 := congrArg State.n hs
    clear hs ne
    dsimp only at *
    have big : ∀ u, s.number u ≤ most s.number s.n := fun u => by
      by_cases h : u < s.n
      · exact most_le _ h
      · have := (h1 u).2 (Classical.byContradiction fun x => h (h0 u x)); omega
    generalize most s.number s.n = m at *
    have it : t ≠ i := fun e => by rw [e, g.2] at hp; cases hp
    have nt : s2.number t = s.number t := by rw [f1, if_neg it]
    have bt := big t
    have x : before t s2 = before t s := by
      funext u; have a := f0 u; have b := f1 u
      unfold before; rw [nt]
      by_cases e : u = i
      · subst e; rw [if_pos rfl] at a b; rw [if_neg (by omega), if_neg (by simp [g.2])]
      · rw [if_neg e] at a b; rw [a, b]
    have y : Temporal.total (spare s2) s.n < Temporal.total (spare s) s.n := by
      refine Temporal.sum_falls (Nat.le_of_lt g.1) (fun u _ => ?_) (by unfold spare; rw [f0, if_pos rfl, g.2]; decide)
      unfold spare; rw [f0]; split <;> split <;> simp_all
    exact .inr ⟨by simp only [rank]; rw [x, n0], by simp only [rank]; rw [n0]; exact y⟩
  · exact absurd hs ne

theorem enter_below (s s2 : State) (i : Node) (h0 : below s) (h1 : zeros s) (h2 : apart s) (h3 : low s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.number hs) u
    have n0 := congrArg State.n hs
    clear hs ne
    dsimp only at *
    have all : ∀ j, s.number j = 0 ∨ s.number i ≤ s.number j := fun j => by
      by_cases h : j < s.n
      · exact g.2.2 j h
      · exact .inl ((h1 j).2 (Classical.byContradiction fun x => h (h0 j x)))
    simp only [below, zeros, apart, low] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem enter_zeros (s s2 : State) (i : Node) (h0 : below s) (h1 : zeros s) (h2 : apart s) (h3 : low s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : zeros s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.number hs) u
    have n0 := congrArg State.n hs
    clear hs ne
    dsimp only at *
    have all : ∀ j, s.number j = 0 ∨ s.number i ≤ s.number j := fun j => by
      by_cases h : j < s.n
      · exact g.2.2 j h
      · exact .inl ((h1 j).2 (Classical.byContradiction fun x => h (h0 j x)))
    simp only [below, zeros, apart, low] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem enter_apart (s s2 : State) (i : Node) (h0 : below s) (h1 : zeros s) (h2 : apart s) (h3 : low s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.number hs) u
    have n0 := congrArg State.n hs
    clear hs ne
    dsimp only at *
    have all : ∀ j, s.number j = 0 ∨ s.number i ≤ s.number j := fun j => by
      by_cases h : j < s.n
      · exact g.2.2 j h
      · exact .inl ((h1 j).2 (Classical.byContradiction fun x => h (h0 j x)))
    simp only [below, zeros, apart, low] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem enter_low (s s2 : State) (i : Node) (h0 : below s) (h1 : zeros s) (h2 : apart s) (h3 : low s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : low s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.number hs) u
    have n0 := congrArg State.n hs
    clear hs ne
    dsimp only at *
    have all : ∀ j, s.number j = 0 ∨ s.number i ≤ s.number j := fun j => by
      by_cases h : j < s.n
      · exact g.2.2 j h
      · exact .inl ((h1 j).2 (Classical.byContradiction fun x => h (h0 j x)))
    simp only [below, zeros, apart, low] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem enter_down (s s2 : State) (t : Nat) (i : Node) (h0 : below s) (h1 : zeros s) (h2 : apart s) (h3 : low s) (hs : s2 = step s (.enter i)) (ht : t < s.n)
    (hp : s.pc t = .waiting) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : down (rank t s2) (rank t s) := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.number hs) u
    have n0 := congrArg State.n hs
    clear hs ne
    dsimp only at *
    have all : ∀ j, s.number j = 0 ∨ s.number i ≤ s.number j := fun j => by
      by_cases h : j < s.n
      · exact g.2.2 j h
      · exact .inl ((h1 j).2 (Classical.byContradiction fun x => h (h0 j x)))
    have nt : s2.number t = s.number t := by rw [f1]
    have it : i ≠ t := fun e => hq (by rw [f0, if_pos e.symm])
    have zt : s.number t ≠ 0 := fun e => by have := (h1 t).1 e; rw [hp] at this; cases this
    have zi : s.number i ≠ 0 := fun e => by have := (h1 i).1 e; rw [g.2.1] at this; cases this
    have lt : s.number i < s.number t := by
      have a : s.number i ≠ s.number t := fun e => it (h2 i t zi e)
      have b := all t
      omega
    have at_i : before t s2 i < before t s i := by
      have a := f0 i; have b := f1 i; have c := h1 i
      unfold before; rw [nt]; clear f0 f1 h0 h1 h2 h3; grind
    refine .inl ?_
    simp only [rank]; rw [n0]
    refine Temporal.sum_falls (Nat.le_of_lt g.1) (fun u _ => ?_) at_i
    by_cases e : u = i
    · subst e; exact Nat.le_of_lt at_i
    · have a := f0 u; have b := f1 u
      unfold before; rw [nt]; clear f0 f1 h0 h1 h2 h3; grind
  · exact absurd hs ne

theorem leave_below (s s2 : State) (i : Node) (h0 : below s) (h1 : zeros s) (h2 : apart s) (h3 : low s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.number hs) u
    have n0 := congrArg State.n hs
    clear hs ne
    dsimp only at *
    simp only [below, zeros, apart, low] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem leave_zeros (s s2 : State) (i : Node) (h0 : below s) (h1 : zeros s) (h2 : apart s) (h3 : low s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : zeros s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.number hs) u
    have n0 := congrArg State.n hs
    clear hs ne
    dsimp only at *
    simp only [below, zeros, apart, low] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem leave_apart (s s2 : State) (i : Node) (h0 : below s) (h1 : zeros s) (h2 : apart s) (h3 : low s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.number hs) u
    have n0 := congrArg State.n hs
    clear hs ne
    dsimp only at *
    simp only [below, zeros, apart, low] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem leave_low (s s2 : State) (i : Node) (h0 : below s) (h1 : zeros s) (h2 : apart s) (h3 : low s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : low s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.number hs) u
    have n0 := congrArg State.n hs
    clear hs ne
    dsimp only at *
    simp only [below, zeros, apart, low] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem leave_down (s s2 : State) (t : Nat) (i : Node) (h0 : below s) (h1 : zeros s) (h2 : apart s) (h3 : low s) (hs : s2 = step s (.leave i)) (ht : t < s.n)
    (hp : s.pc t = .waiting) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : down (rank t s2) (rank t s) := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.number hs) u
    have n0 := congrArg State.n hs
    clear hs ne
    dsimp only at *
    have it : i ≠ t := fun e => by rw [← e, g.2] at hp; cases hp
    have nt : s2.number t = s.number t := by rw [f1, if_neg (Ne.symm it)]
    have zt : s.number t ≠ 0 := fun e => by have := (h1 t).1 e; rw [hp] at this; cases this
    have zi : s.number i ≠ 0 := fun e => by have := (h1 i).1 e; rw [g.2] at this; cases this
    have lt : s.number i < s.number t := by
      have a : s.number i ≠ s.number t := fun e => it (h2 i t zi e)
      have b := h3 i t g.2
      omega
    have at_i : before t s2 i < before t s i := by
      have a := f0 i; have b := f1 i; have c := h1 i
      unfold before; rw [nt]; clear f0 f1 h0 h1 h2 h3; grind
    refine .inl ?_
    simp only [rank]; rw [n0]
    refine Temporal.sum_falls (Nat.le_of_lt g.1) (fun u _ => ?_) at_i
    by_cases e : u = i
    · subst e; exact Nat.le_of_lt at_i
    · have a := f0 u; have b := f1 u
      unfold before; rw [nt]; clear f0 f1 h0 h1 h2 h3; grind
  · exact absurd hs ne

theorem inv_all {n : Nat} (hn : 0 < n) : Temporal.always (begun n) step (inv n) :=
  Temporal.always_of_inductive
    (by simp only [inv, begun, below, zeros, apart, low]; grind)
    (fun s a h => by
      by_cases ne : step s a = s
      · rw [ne]; exact h
      obtain ⟨hz, h0, h1, h2, h3⟩ := h
      cases a with
      | start m => exact (ne (by simp only [step]; rw [if_neg (by omega)])).elim
      | ask i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, ask_below s _ i h0 h1 h2 h3 rfl ne, ask_zeros s _ i h0 h1 h2 h3 rfl ne, ask_apart s _ i h0 h1 h2 h3 rfl ne, ask_low s _ i h0 h1 h2 h3 rfl ne⟩
      | enter i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, enter_below s _ i h0 h1 h2 h3 rfl ne, enter_zeros s _ i h0 h1 h2 h3 rfl ne, enter_apart s _ i h0 h1 h2 h3 rfl ne, enter_low s _ i h0 h1 h2 h3 rfl ne⟩
      | leave i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, leave_below s _ i h0 h1 h2 h3 rfl ne, leave_zeros s _ i h0 h1 h2 h3 rfl ne, leave_apart s _ i h0 h1 h2 h3 rfl ne, leave_low s _ i h0 h1 h2 h3 rfl ne⟩)

theorem lowered {n t : Nat} (ht : t < n) (s : State) (a : Action) (h : inv n s) (hp : s.pc t = .waiting)
    (hq : (step s a).pc t ≠ .critical) (ne : step s a ≠ s) : down (rank t (step s a)) (rank t s) := by
  obtain ⟨hz, h0, h1, h2, h3⟩ := h
  subst hz
  cases a with
  | start m => exact absurd (by simp only [step]; rw [if_neg (by omega)]) ne
  | ask i => exact ask_down s _ t i h0 h1 h2 h3 rfl ht hp hq ne
  | enter i => exact enter_down s _ t i h0 h1 h2 h3 rfl ht hp hq ne
  | leave i => exact leave_down s _ t i h0 h1 h2 h3 rfl ht hp hq ne

theorem least (f : Nat → Nat) : ∀ n, 0 < n → ∃ i, i < n ∧ ∀ j, j < n → f i ≤ f j
  | n + 1, _ => by
    by_cases z : 0 < n
    · obtain ⟨i, hi, h⟩ := least f n z
      by_cases c : f i ≤ f n
      · exact ⟨i, by omega, fun j hj => by
          by_cases e : j = n
          · subst e; exact c
          · exact h j (by omega)⟩
      · exact ⟨n, by omega, fun j hj => by
          by_cases e : j = n
          · subst e; exact Nat.le_refl _
          · have := h j (by omega); omega⟩
    · exact ⟨0, by omega, fun j hj => by have : j = 0 := by omega
                                         subst this; exact Nat.le_refl _⟩

theorem some_moves (s : State) (t : Nat) (ht : t < s.n)
    (idle : ∀ u, u < s.n → ∀ a, moves u a → step s a = s) : False := by
  have go : ∀ u, u < s.n → ∀ a, moves u a → (step s a).pc u = s.pc u := fun u hu a m => by rw [idle u hu a m]
  have wait : ∀ u, u < s.n → s.pc u = .waiting := fun u hu => by
    cases c : s.pc u with
    | waiting => rfl
    | idle => have := go u hu (.ask u) (by simp [moves]); simp [step, hu, c] at this
    | critical => have := go u hu (.leave u) (by simp [moves]); simp [step, hu, c] at this
  obtain ⟨i, hi, low⟩ := least s.number s.n (by omega)
  have := go i hi (.enter i) (by simp [moves])
  simp only [step] at this
  rw [if_pos ⟨hi, wait i hi, fun j hj => .inr (low j hj)⟩] at this
  simp [wait i hi] at this

theorem waits (s : State) (a : Action) (t : Nat) (hp : s.pc t = .waiting) (hq : (step s a).pc t ≠ .critical) (hn : t < s.n) :
    (step s a).pc t = .waiting := by
  obtain ⟨s2, hs⟩ : ∃ s2, s2 = step s a := ⟨_, rfl⟩
  rw [← hs] at hq ⊢
  cases a <;> simp only [step] at hs <;> split at hs <;> have f0 := congrFun (congrArg State.pc hs) t <;>
    clear hs <;> (try dsimp only at f0) <;> grind

theorem served.holds : served := by
  intro n t ht
  have facts := inv_all (Nat.zero_lt_of_lt ht)
  exact Temporal.leadsTo_of_helper (inv := Temporal.Reachable (begun n) step) founded (fun u => moves u) (· < n)
    (fun run hr => hr)
    (by obtain ⟨run, h⟩ := @Temporal.strong_possible State Action ⟨.start 0⟩ (begun n) step (fun u => moves u)
        exact ⟨run, fun u _ => Temporal.weak_of_strong (h u)⟩)
    (fun _ r => r) (rank t) (fun s u => Temporal.enabled step (moves u) s)
    (fun s h hp _ => by
      have hz := (facts _ h).1
      subst hz
      apply Classical.byContradiction
      intro none
      exact some_moves s t ht fun u hu a ha =>
        Classical.byContradiction fun ne => none ⟨u, hu, a, ha, ne⟩)
    (fun s a h hp _ hq => ⟨waits s a t hp hq (by have := (facts _ h).1; omega),
      (Classical.em (step s a = s)).elim (fun e => .inr (by rw [e])) fun ne =>
        .inl (lowered ht s a (facts _ h) hp hq ne)⟩)
    (fun s a u h hp _ hu hq => (Classical.em (step s a = s)).elim (fun e => .inr (by rw [e]; exact hu))
      fun ne => .inl (lowered ht s a (facts _ h) hp hq ne))
    (fun s u h hp _ hu => hu)
    (fun s a u h hp _ hu ha ne hq => lowered ht s a (facts _ h) hp hq ne)

end Bakery
