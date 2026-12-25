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

namespace Clh

def below (s : State) : Prop := ∀ u, s.pc u ≠ .idle → u < s.n
def owners (s : State) : Prop := ∀ u w, s.mine u = s.mine w → u = w
def locks (s : State) : Prop := ∀ u, s.locked (s.mine u) = 0 ↔ s.pc u = .idle
def held (s : State) : Prop := ∀ c, s.locked c ≠ 0 → ∃ u, s.mine u = c
def mark (s : State) : Prop := ∀ u w, s.pc u ≠ .idle → s.pc w = .idle → s.pred u ≠ s.mine w
def apart (s : State) : Prop := ∀ u w, s.pc u ≠ .idle → s.pc w ≠ .idle → s.pred u = s.pred w → u = w
def ends (s : State) : Prop := (∀ u, s.pc u ≠ .idle → s.pred u ≠ s.tail) ∧ ∀ w, s.pc w = .idle → s.tail ≠ s.mine w
def front (s : State) : Prop := ∀ u, s.pc u = .critical → s.locked (s.pred u) = 0

def order (s : State) : Prop := ∃ (q : Nat → Nat) (m : Nat), (∀ u, s.pc u ≠ .idle → q u < m) ∧
  ∀ u w, s.pc u ≠ .idle → s.pc w ≠ .idle → s.pred u = s.mine w → q w < q u

inductive Ahead (s : State) : Nat → Nat → Prop
  | here {c u} : s.pc u ≠ .idle → s.mine u = c → Ahead s c u
  | there {c w u} : s.pc w ≠ .idle → s.mine w = c → Ahead s (s.pred w) u → Ahead s c u

theorem Ahead.active {s : State} {c u : Nat} (h : Ahead s c u) : s.pc u ≠ .idle := by
  induction h with
  | here a _ => exact a
  | there _ _ _ ih => exact ih

def weight : Phase → Nat
  | .waiting => 2
  | .critical => 1
  | .idle => 0

open Classical in
noncomputable def part (t : Nat) (s : State) (u : Nat) : Nat := if Ahead s (s.pred t) u then weight (s.pc u) else 0

noncomputable def rank (t : Nat) (s : State) : Nat := Temporal.total (part t s) s.n

def helper (t : Nat) (s : State) (u : Nat) : Prop := (u = t ∨ Ahead s (s.pred t) u) ∧ s.locked (s.pred u) = 0

def inv (n : Nat) (s : State) : Prop := s.n = n ∧ below s ∧ owners s ∧ locks s ∧ held s ∧ mark s ∧ apart s ∧ ends s ∧ front s ∧ order s

theorem ask_below (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem ask_owners (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : owners s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem ask_locks (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : locks s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem ask_held (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : held s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem ask_mark (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : mark s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem ask_apart (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem ask_ends (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : ends s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem ask_front (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : front s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem ask_order (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (h8 : order s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : order s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    obtain ⟨q, m, small, up⟩ := h8
    refine ⟨fun u => if u = i then m else q u, m + 1, fun u hu => ?_, fun u w hu hw e => ?_⟩
    · have := small u; have := f0 u; dsimp only; grind
    · have a := f0 u; have b := f0 w; have c := f1 w; have d := f2 u; have x := small w; have y := up u w; have z := h4 u i
      have v := h6.2 i g.2
      dsimp only; clear f0 f1 f2 f3 h0 h1 h2 h3 h4 h5 h6 h7 up small; grind
  · exact absurd hs ne

theorem enter_below (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem enter_owners (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : owners s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem enter_locks (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : locks s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem enter_held (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : held s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem enter_mark (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : mark s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem enter_apart (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem enter_ends (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : ends s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem enter_front (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : front s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem enter_order (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (h8 : order s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : order s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    obtain ⟨q, m, small, up⟩ := h8
    refine ⟨q, m, fun u hu => small u ?_, fun u w hu hw e => up u w ?_ ?_ ?_⟩
    · have := f0 u; grind
    · have := f0 u; grind
    · have := f0 w; grind
    · have := f1 w; have := f2 u; grind
  · exact absurd hs ne

theorem leave_below (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem leave_owners (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : owners s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem leave_locks (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : locks s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem leave_held (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : held s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem leave_mark (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : mark s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem leave_apart (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem leave_ends (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : ends s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem leave_front (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : front s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    simp only [below, owners, locks, held, mark, apart, ends, front] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem leave_order (s s2 : State) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (h8 : order s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : order s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    obtain ⟨q, m, small, up⟩ := h8
    refine ⟨q, m, fun u hu => small u ?_, fun u w hu hw e => up u w ?_ ?_ ?_⟩
    · have := f0 u; grind
    · have := f0 u; grind
    · have := f0 w; grind
    · have := f1 w; have := f2 u; grind
  · exact absurd hs ne

theorem walk {s s2 : State} (P : Nat → Prop)
    (same : ∀ w, P (s.mine w) → s.pc w ≠ .idle → s2.pc w ≠ .idle ∧ s2.mine w = s.mine w ∧ s2.pred w = s.pred w ∧ P (s.pred w))
    {c u : Nat} (h : Ahead s c u) : P c → Ahead s2 c u := by
  induction h with
  | here a e => intro p; subst e; have x := same _ p a; exact .here x.1 x.2.1
  | there a e _ ih => intro p; subst e; have x := same _ p a; exact .there x.1 x.2.1 (x.2.2.1 ▸ ih x.2.2.2)

theorem rank_le {s s2 : State} {t : Nat} (n : s2.n = s.n) (p : s2.pred t = s.pred t)
    (back : ∀ u, Ahead s2 (s.pred t) u → Ahead s (s.pred t) u)
    (w : ∀ u, Ahead s2 (s.pred t) u → weight (s2.pc u) ≤ weight (s.pc u)) :
    ∀ u, u ≤ s.n → part t s2 u ≤ part t s u := by
  intro u _
  unfold part; rw [p]
  by_cases h : Ahead s2 (s.pred t) u
  · rw [if_pos h, if_pos (back u h)]; exact w u h
  · rw [if_neg h]; exact Nat.zero_le _

theorem finish {s s2 : State} {t i : Nat} (n : s2.n = s.n) (hi : i < s.n)
    (le : ∀ u, u ≤ s.n → part t s2 u ≤ part t s u)
    (lt : Ahead s (s.pred t) i → part t s2 i < part t s i)
    (keep : ¬ Ahead s (s.pred t) i → ∀ u, helper t s u → helper t s2 u) (it : ¬ (i = t)) :
    rank t s2 < rank t s ∨ rank t s2 = rank t s ∧ (∀ u, helper t s u → helper t s2 u) ∧ ¬ helper t s i := by
  unfold rank; rw [n]
  by_cases a : Ahead s (s.pred t) i
  · exact .inl (Temporal.sum_falls (Nat.le_of_lt hi) le (lt a))
  · rcases Nat.lt_or_eq_of_le (Temporal.sum_le _ le) with h | h
    · exact .inl h
    · exact .inr ⟨h, keep a, fun x => x.1.elim it a⟩

theorem ask_moved (s s2 : State) (t : Nat) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.ask i)) (ht : t < s.n)
    (hp : s.pc t = .waiting) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) :
    (rank t s2 < rank t s ∨ rank t s2 = rank t s) ∧ ∀ u, helper t s u → helper t s2 u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    have at' : s.pc t ≠ .idle := by rw [hp]; decide
    have it : t ≠ i := fun e => by rw [e, g.2] at hp; cases hp
    have pt : s2.pred t = s.pred t := by rw [f2, if_neg it]
    have go : ∀ u, Ahead s (s.pred t) u → Ahead s2 (s.pred t) u := fun u h => by
      refine walk (fun _ => True) (fun w _ a => ?_) h trivial
      have ne : w ≠ i := fun e => a (by rw [e]; exact g.2)
      exact ⟨by rw [f0, if_neg ne]; exact a, by rw [f1], by rw [f2, if_neg ne], trivial⟩
    have back : ∀ u, Ahead s2 (s.pred t) u → Ahead s (s.pred t) u := fun u h => by
      refine walk (fun c => c ≠ s.mine i) (fun w p a => ?_) h (h4 t i at' g.2)
      have ne : w ≠ i := fun e => p (by rw [f1, e])
      have a2 : s.pc w ≠ .idle := by rw [f0, if_neg ne] at a; exact a
      exact ⟨a2, (f1 w).symm, by rw [f2, if_neg ne], by rw [f2, if_neg ne]; exact h4 w i a2 g.2⟩
    refine ⟨Nat.lt_or_eq_of_le ?_, fun u hu => ?_⟩
    · unfold rank; rw [n0]
      refine Temporal.sum_le _ (rank_le n0 pt back fun u h => ?_)
      have ne : u ≠ i := fun e => (back u h).active (by rw [e]; exact g.2)
      rw [f0, if_neg ne]; exact Nat.le_refl _
    · have a : s.pc u ≠ .idle := hu.1.elim (fun e => by rw [e]; exact at') Ahead.active
      have ne : u ≠ i := fun e => a (by rw [e]; exact g.2)
      exact ⟨hu.1.imp id fun h => by rw [pt]; exact go u h, by rw [f2, if_neg ne, f3, if_neg (h4 u i a g.2)]; exact hu.2⟩
  · exact absurd hs ne

theorem enter_moved (s s2 : State) (t : Nat) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.enter i)) (ht : t < s.n)
    (hp : s.pc t = .waiting) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) :
    rank t s2 < rank t s ∨ rank t s2 = rank t s ∧ (∀ u, helper t s u → helper t s2 u) ∧ ¬ helper t s i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    have it : i ≠ t := fun e => hq (by rw [f0, if_pos e.symm])
    have pt : s2.pred t = s.pred t := by rw [f2]
    have ia : s.pc i ≠ .idle := by rw [g.2.1]; decide
    have same : ∀ w, s2.pc w ≠ .idle ↔ s.pc w ≠ .idle := fun w => by
      rw [f0]; by_cases e : w = i
      · subst e; rw [if_pos rfl]; exact ⟨fun _ => ia, fun _ => by decide⟩
      · rw [if_neg e]
    have go : ∀ u, Ahead s (s.pred t) u → Ahead s2 (s.pred t) u := fun u h =>
      walk (fun _ => True) (fun w _ a => ⟨(same w).2 a, f1 w, f2 w, trivial⟩) h trivial
    have back : ∀ u, Ahead s2 (s.pred t) u → Ahead s (s.pred t) u := fun u h =>
      walk (fun _ => True) (fun w _ a => ⟨(same w).1 a, (f1 w).symm, (f2 w).symm, trivial⟩) h trivial
    refine finish n0 g.1 (rank_le n0 pt back fun u _ => ?_) (fun a => ?_) (fun _ u hu => ?_) it
    · rw [f0]; by_cases e : u = i
      · subst e; rw [if_pos rfl, g.2.1]; decide
      · rw [if_neg e]; exact Nat.le_refl _
    · unfold part; rw [pt, if_pos a, if_pos (go i a), f0, if_pos rfl, g.2.1]; decide
    · exact ⟨hu.1.imp id fun h => by rw [pt]; exact go u h, by rw [f2, f3]; exact hu.2⟩
  · exact absurd hs ne

theorem leave_moved (s s2 : State) (t : Nat) (i : Node) (h0 : below s) (h1 : owners s) (h2 : locks s) (h3 : held s) (h4 : mark s) (h5 : apart s) (h6 : ends s) (h7 : front s) (hs : s2 = step s (.leave i)) (ht : t < s.n)
    (hp : s.pc t = .waiting) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) :
    rank t s2 < rank t s ∨ rank t s2 = rank t s ∧ (∀ u, helper t s u → helper t s2 u) ∧ ¬ helper t s i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.mine hs) u
    have f2 := fun u => congrFun (congrArg State.pred hs) u
    have f3 := fun c => congrFun (congrArg State.locked hs) c
    have n0 := congrArg State.n hs
    have n1 := congrArg State.tail hs
    clear hs ne
    dsimp only at *
    have it : i ≠ t := fun e => by rw [← e, g.2] at hp; cases hp
    have pt : s2.pred t = s.pred t := by rw [f2]
    have gone : s2.pc i = .idle := by rw [f0, if_pos rfl]
    have back : ∀ u, Ahead s2 (s.pred t) u → Ahead s (s.pred t) u := fun u h => by
      refine walk (fun _ => True) (fun w _ a => ?_) h trivial
      have ne : w ≠ i := fun e => a (by rw [e]; exact gone)
      exact ⟨by rw [f0, if_neg ne] at a; exact a, by rw [f1, if_neg ne], (f2 w).symm, trivial⟩
    refine finish n0 g.1 (rank_le n0 pt back fun u h => ?_) (fun a => ?_) (fun far u hu => ?_) it
    · have ne : u ≠ i := fun e => h.active (by rw [e]; exact gone)
      rw [f0, if_neg ne]; exact Nat.le_refl _
    · unfold part; rw [pt, if_pos a, if_neg fun x => x.active gone, g.2]; decide
    · refine ⟨hu.1.imp id fun h => ?_, by rw [f2, f3]; split <;> first | rfl | exact hu.2⟩
      rw [pt]
      refine walk (fun c => ¬ Ahead s c i) (fun w p a => ?_) h far
      have ne : w ≠ i := fun e => p (.here (by rw [g.2]; decide) (by rw [e]))
      exact ⟨by rw [f0, if_neg ne]; exact a, by rw [f1, if_neg ne], f2 w, fun x => p (.there a rfl x)⟩
  · exact absurd hs ne

theorem inv_all {n : Nat} (hn : 0 < n) : Temporal.always (begun n) step (inv n) :=
  Temporal.always_of_inductive
    (by refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨fun _ => 0, 0, ?_, ?_⟩⟩ <;>
          simp [begun, below, owners, locks, held, mark, apart, ends, front])
    (fun s a h => by
      by_cases ne : step s a = s
      · rw [ne]; exact h
      obtain ⟨hz, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
      cases a with
      | start m => exact (ne (by simp only [step]; rw [if_neg (by omega)])).elim
      | ask i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, ask_below s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, ask_owners s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, ask_locks s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, ask_held s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, ask_mark s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, ask_apart s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, ask_ends s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, ask_front s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, ask_order s _ i h0 h1 h2 h3 h4 h5 h6 h7 h8 rfl ne⟩
      | enter i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, enter_below s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, enter_owners s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, enter_locks s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, enter_held s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, enter_mark s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, enter_apart s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, enter_ends s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, enter_front s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, enter_order s _ i h0 h1 h2 h3 h4 h5 h6 h7 h8 rfl ne⟩
      | leave i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, leave_below s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, leave_owners s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, leave_locks s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, leave_held s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, leave_mark s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, leave_apart s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, leave_ends s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, leave_front s _ i h0 h1 h2 h3 h4 h5 h6 h7 rfl ne, leave_order s _ i h0 h1 h2 h3 h4 h5 h6 h7 h8 rfl ne⟩)

theorem lowered {n t : Nat} (ht : t < n) (s : State) (a : Action) (h : inv n s) (hp : s.pc t = .waiting)
    (hq : (step s a).pc t ≠ .critical) (ne : step s a ≠ s) :
    rank t (step s a) < rank t s ∨ rank t (step s a) = rank t s ∧
      (∀ u, helper t s u → helper t (step s a) u) ∧ ∀ u, moves u a → ¬ helper t s u := by
  obtain ⟨hz, h0, h1, h2, h3, h4, h5, h6, h7, _⟩ := h
  subst hz
  cases a with
  | start m => exact absurd (by simp only [step]; rw [if_neg (by omega)]) ne
  | ask i =>
    have x := ask_moved s _ t i h0 h1 h2 h3 h4 h5 h6 h7 rfl ht hp hq ne
    refine x.1.imp id fun e => ⟨e, x.2, fun u m hu => ?_⟩
    have e : u = i := by simp [moves] at m; exact m.symm
    have a : s.pc u ≠ .idle := hu.1.elim (fun e => by rw [e, hp]; decide) Ahead.active
    apply ne; simp only [step]; rw [if_neg fun g => a (by rw [e]; exact g.2)]
  | enter i =>
    exact (enter_moved s _ t i h0 h1 h2 h3 h4 h5 h6 h7 rfl ht hp hq ne).imp id fun ⟨x, y, z⟩ => ⟨x, y, fun u m => by
      have e : u = i := by simp [moves] at m; exact m.symm
      rw [e]; exact z⟩
  | leave i =>
    exact (leave_moved s _ t i h0 h1 h2 h3 h4 h5 h6 h7 rfl ht hp hq ne).imp id fun ⟨x, y, z⟩ => ⟨x, y, fun u m => by
      have e : u = i := by simp [moves] at m; exact m.symm
      rw [e]; exact z⟩

theorem first {s : State} (h2 : locks s) (h3 : held s) (q : Nat → Nat)
    (up : ∀ u w, s.pc u ≠ .idle → s.pc w ≠ .idle → s.pred u = s.mine w → q w < q u) (d : Nat) :
    ∀ u, q u = d → s.pc u ≠ .idle → s.locked (s.pred u) = 0 ∨ ∃ w, Ahead s (s.pred u) w ∧ s.locked (s.pred w) = 0 := by
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro u e a
    by_cases z : s.locked (s.pred u) = 0
    · exact .inl z
    obtain ⟨w, hw⟩ := h3 _ z
    have aw : s.pc w ≠ .idle := fun x => z (by rw [← hw]; exact (h2 w).2 x)
    rcases ih (q w) (e ▸ up u w a aw hw.symm) w rfl aw with y | ⟨v, y, yz⟩
    · exact .inr ⟨w, .here aw hw, y⟩
    · exact .inr ⟨v, .there aw hw y, yz⟩

theorem helper_moves (s : State) (t u : Nat) (h0 : below s) (hp : s.pc t = .waiting) (hu : helper t s u) :
    Temporal.enabled step (moves u) s := by
  have a : s.pc u ≠ .idle := hu.1.elim (fun e => by rw [e, hp]; decide) Ahead.active
  have lt := h0 u a
  have wake : ∀ a, moves u a → (step s a).pc u ≠ s.pc u → Temporal.enabled step (moves u) s :=
    fun a m x => ⟨a, m, fun e => x (by rw [e])⟩
  cases c : s.pc u with
  | idle => exact (a c).elim
  | waiting => exact wake (.enter u) (by simp [moves]) (by simp only [step]; rw [if_pos ⟨lt, c, hu.2⟩]; simp [c])
  | critical => exact wake (.leave u) (by simp [moves]) (by simp [step, lt, c])

theorem waits (s : State) (a : Action) (t : Nat) (hp : s.pc t = .waiting) (hq : (step s a).pc t ≠ .critical) (hn : t < s.n) :
    (step s a).pc t = .waiting := by
  obtain ⟨s2, hs⟩ : ∃ s2, s2 = step s a := ⟨_, rfl⟩
  rw [← hs] at hq ⊢
  cases a <;> simp only [step] at hs <;> split at hs <;> have f0 := congrFun (congrArg State.pc hs) t <;>
    clear hs <;> (try dsimp only at f0) <;> grind

theorem served.holds : served := by
  intro n t ht
  have facts := inv_all (Nat.zero_lt_of_lt ht)
  exact Temporal.leadsTo_of_helper (inv := Temporal.Reachable (begun n) step) Nat.lt_wfRel.wf (fun u => moves u) (· < n)
    (fun run hr => hr)
    (by obtain ⟨run, h⟩ := @Temporal.strong_possible State Action ⟨.start 0⟩ (begun n) step (fun u => moves u)
        exact ⟨run, fun u _ => Temporal.weak_of_strong (h u)⟩)
    (fun _ r => r) (rank t) (fun s u => helper t s u)
    (fun s h hp _ => by
      obtain ⟨hz, h0, h1, h2, h3, h4, h5, h6, h7, q, m, small, up⟩ := facts _ h
      subst hz
      rcases first h2 h3 q up _ t rfl (by rw [hp]; decide) with z | ⟨w, a, z⟩
      · exact ⟨t, ht, .inl rfl, z⟩
      · exact ⟨w, h0 w a.active, .inr a, z⟩)
    (fun s a h hp _ hq => ⟨waits s a t hp hq (by have := (facts _ h).1; omega),
      (Classical.em (step s a = s)).elim (fun e => .inr (by rw [e])) fun ne =>
        (lowered ht s a (facts _ h) hp hq ne).imp id fun x => x.1⟩)
    (fun s a u h hp _ hu hq => (Classical.em (step s a = s)).elim (fun e => .inr (by rw [e]; exact hu))
      fun ne => (lowered ht s a (facts _ h) hp hq ne).imp id fun x => x.2.1 u hu)
    (fun s u h hp _ hu => helper_moves s t u (facts _ h).2.1 hp hu)
    (fun s a u h hp _ hu ha ne hq => (lowered ht s a (facts _ h) hp hq ne).elim id fun x => (x.2.2 u ha hu).elim)

end Clh
