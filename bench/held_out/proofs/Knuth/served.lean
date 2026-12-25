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

def ordered (b : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ordered b f n * b + f n

theorem ordered_le {b : Nat} {f g : Nat → Nat} : ∀ {n : Nat}, (∀ u, u < n → g u ≤ f u) → ordered b g n ≤ ordered b f n
  | 0, _ => Nat.le_refl _
  | n + 1, h => by
    simp only [ordered]
    exact Nat.add_le_add (Nat.mul_le_mul_right b (ordered_le fun u hu => h u (by omega))) (h n (by omega))

theorem ordered_falls {b : Nat} {f g : Nat → Nat} {i : Nat} (falls : g i < f i)
    (below : ∀ u, u < i → g u ≤ f u) (small : ∀ u, g u < b) :
    ∀ {n : Nat}, i < n → ordered b g n < ordered b f n
  | n + 1, h => by
    simp only [ordered]
    by_cases e : i = n
    · subst e
      have := Nat.mul_le_mul_right b (ordered_le (b := b) below)
      omega
    · have less := ordered_falls falls below small (n := n) (by omega)
      have room := Nat.mul_le_mul_right b (Nat.succ_le_of_lt less)
      have last := small n
      rw [Nat.succ_mul] at room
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

theorem leadsTo_of_wider {σ α : Type} {init : σ} {step : σ → α → σ}
    {p wider q : σ → Prop} {assumed : (Nat → α) → Prop}
    (within : ∀ s, Reachable init step s → p s → wider s)
    (h : leadsTo init step assumed wider q) : leadsTo init step assumed p q :=
  ⟨h.1, fun run fair n start => h.2 run fair n (within _ (reachable_states run n) start)⟩

open Classical in
noncomputable def bit (p : Prop) : Nat := if p then 1 else 0

end Temporal

namespace Knuth

def below (s : State) : Prop := (∀ u, s.pc u ≠ .idle → u < s.n) ∧ (0 < s.n → s.k < s.n)

def owns (p : Phase) : Prop := p = .taking ∨ p = .critical ∨ p = .leaving

def controls (s : State) : Prop :=
  ∀ u, (s.control u = 0 ↔ s.pc u = .idle) ∧ (s.control u = 1 ↔ s.pc u = .scanning ∨ s.pc u = .choosing) ∧ s.control u ≤ 2

def single (s : State) : Prop := ∀ u w, owns (s.pc u) → owns (s.pc w) → u = w

def named (s : State) : Prop := ∀ u, s.pc u = .critical → s.k = u

def away (s : State) (t u : Thread) : Nat := if t ≤ u then u - t else u + s.n - t

def inside (s : State) (u : Thread) : Prop := s.pc u = .critical ∨ s.pc u = .leaving

def busy (s : State) : Prop := ∃ u, u < s.n ∧ s.pc u = .critical

def passed (s : State) (u : Thread) : Prop :=
  s.pc u = .choosing ∨ s.pc u = .checking ∨ s.pc u = .raising ∨ s.pc u = .taking

instance : Decidable (inside s u) := by unfold inside; infer_instance
instance : Decidable (busy s) := by unfold busy; infer_instance
instance : Decidable (passed s u) := by unfold passed; infer_instance

def last (s : State) : Nat := if busy s then (if s.k = 0 then s.n - 1 else s.k - 1) else s.k

def ahead (t : Thread) (s : State) (u : Thread) : Nat :=
  if u ≠ t ∧ (passed s u ∨ away s t u ≤ away s t (last s)) then 1 else 0

def rest : Phase → Nat
  | .critical => 3
  | .leaving => 2
  | .idle => 1
  | _ => 0

def behind (s : State) (u : Thread) : Prop := ∃ j, j < s.n ∧ j ≠ u ∧ before s j u ∧ s.control j ≠ 0

instance : Decidable (behind s u) := by unfold behind; infer_instance

def late (s : State) (u : Thread) : Prop := passed s u ∧ behind s u

instance : Decidable (late s u) := by unfold late; infer_instance

def left : Phase → Nat
  | .scanning => 5
  | .choosing => 4
  | .checking => 3
  | .raising => 2
  | .taking => 2
  | _ => 0

def alone : Phase → Nat
  | .raising => 6
  | phase => left phase

def hinders (s : State) : Prop := ∃ u, u < s.n ∧ inside s u
def crowded (s : State) : Prop := ∃ u, u < s.n ∧ late s u
instance : Decidable (hinders s) := by unfold hinders; infer_instance
instance : Decidable (crowded s) := by unfold crowded; infer_instance

def served.helper (_ : Thread) (s : State) (u : Thread) : Prop :=
  if hinders s then inside s u
  else if crowded s then late s u
  else s.pc u ≠ .idle ∧ ¬ behind s u
instance : Decidable (served.helper t s u) := by unfold served.helper; infer_instance

def place (n t j : Nat) : Nat := if t + (n - 1 - j) < n then t + (n - 1 - j) else t + (n - 1 - j) - n

def ring (t : Nat) (s : State) : Nat := Temporal.ordered 2 (fun j => ahead t s (place s.n t j)) s.n

theorem ahead_small (t : Nat) (s : State) (u : Nat) : ahead t s u < 2 := by unfold ahead; split <;> omega

theorem ring_le {s s2 : State} {t : Nat} (n : s2.n = s.n) (ht : t < s.n)
    (h : ∀ v, v < s.n → ahead t s2 v ≤ ahead t s v) : ring t s2 ≤ ring t s := by
  unfold ring; rw [n]
  exact Temporal.ordered_le fun u hu => h _ (by unfold place; split <;> omega)

theorem away_eq (n t u : Nat) (ht : t < n) (hu : u < n) :
    place n t (n - 1 - (if t ≤ u then u - t else u + n - t)) = u := by
  by_cases c : t ≤ u
  · rw [if_pos c]; unfold place; split <;> omega
  · rw [if_neg c]; unfold place; split <;> omega

theorem away_place (n t j : Nat) (ht : t < n) (hj : j < n) :
    (if t ≤ place n t j then place n t j - t else place n t j + n - t) = n - 1 - j := by
  unfold place
  by_cases c : t + (n - 1 - j) < n
  · rw [if_pos c, if_pos (by omega)]; omega
  · rw [if_neg c, if_neg (by omega)]; omega

theorem away_lt (n t u : Nat) (ht : t < n) (hu : u < n) : (if t ≤ u then u - t else u + n - t) < n := by
  split <;> omega

theorem ring_lt {s s2 : State} {t i : Nat} (n : s2.n = s.n) (ht : t < s.n) (hi : i < s.n)
    (falls : ahead t s2 i < ahead t s i)
    (h : ∀ v, v < s.n → away s t i < away s t v → ahead t s2 v ≤ ahead t s v) : ring t s2 < ring t s := by
  unfold ring; rw [n]
  have e : place s.n t (s.n - 1 - away s t i) = i := away_eq s.n t i ht hi
  have la : away s t i < s.n := away_lt s.n t i ht hi
  refine Temporal.ordered_falls (i := s.n - 1 - away s t i) (by simp only [e]; exact falls) (fun u hu => ?_)
    (fun u => ahead_small t s2 _) (by omega)
  refine h _ (by unfold place; split <;> omega) ?_
  have q : away s t (place s.n t u) = s.n - 1 - u := away_place s.n t u ht (by omega)
  rw [q]; omega

def sum_rest (s : State) : Nat := Temporal.total (fun u => rest (s.pc u)) s.n
def lates (s : State) : Nat := if hinders s then 0 else Temporal.total (fun u => if late s u then 1 else 0) s.n
def works (s : State) : Nat :=
  if hinders s then 0
  else if crowded s then Temporal.total (fun u => if late s u then left (s.pc u) else 0) s.n
  else Temporal.total (fun u => if s.pc u ≠ .idle ∧ ¬ behind s u then alone (s.pc u) else 0) s.n

def rank (t : Nat) (s : State) : Nat × Nat × Nat × Nat := (ring t s, sum_rest s, lates s, works s)

def down (x y : Nat × Nat × Nat × Nat) : Prop :=
  x.1 < y.1 ∨ x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ x.2.1 = y.2.1 ∧ (x.2.2.1 < y.2.2.1 ∨ x.2.2.1 = y.2.2.1 ∧ x.2.2.2 < y.2.2.2))

theorem down_of {a b c d a' b' c' d' : Nat} (x : a ≤ a') (y : b ≤ b') (z : c ≤ c') (w : c < c' ∨ d < d') :
    down (a, b, c, d) (a', b', c', d') := by simp only [down]; omega

theorem same_or_down {a b c d a' : Nat} (x : a ≤ a') : down (a, b, c, d) (a', b, c, d) ∨ (a, b, c, d) = (a', b, c, d) := by
  by_cases e : a = a'
  · subst e; exact .inr rfl
  · left; simp only [down]; omega

theorem behind_total (s : State) (i j : Nat) (hi : i < s.n) (hj : j < s.n) (ne : i ≠ j) (ci : s.control i ≠ 0) (cj : s.control j ≠ 0) :
    behind s i ∨ behind s j := by
  by_cases c : before s j i
  · exact .inl ⟨j, hj, fun e => ne e.symm, c, cj⟩
  · refine .inr ⟨i, hi, ne, ?_, ci⟩
    simp only [before] at *; split <;> split at c <;> omega

theorem moved (s s2 : State) (t i : Nat) (hi : i < s.n) (n : s2.n = s.n) (hin : hinders s2 ↔ hinders s)
    (beh : ∀ u, behind s2 u ↔ behind s u) (pcs : ∀ u, u ≠ i → s2.pc u = s.pc u)
    (r : ring t s2 ≤ ring t s) (e : sum_rest s2 = sum_rest s)
    (ni : s.pc i ≠ .idle) (nj : s2.pc i ≠ .idle) (out : ¬ inside s i) (out2 : ¬ inside s2 i)
    (pa : passed s2 i → passed s i ∨ ¬ behind s i)
    (nb : ¬ passed s i → ¬ behind s i)
    (le : late s i → ¬ passed s2 i ∨ left (s2.pc i) < left (s.pc i))
    (al : ¬ hinders s → ¬ behind s i → ¬ crowded s → alone (s2.pc i) < alone (s.pc i)) :
    down (rank t s2) (rank t s) ∨
      rank t s2 = rank t s ∧ (∀ u, served.helper t s u → served.helper t s2 u) ∧ ¬ served.helper t s i := by
  have lt : ∀ u, u ≠ i → (late s2 u ↔ late s u) := fun u ne => by
    unfold late passed; rw [beh u, pcs u ne]
  have li : late s2 i → late s i := fun ⟨p, b⟩ => by
    have b := (beh i).1 b
    exact ⟨(pa p).resolve_right fun x => x b, b⟩
  have ll : ∀ u, late s2 u → late s u := fun u l => by
    by_cases ne : u = i
    · subst ne; exact li l
    · exact (lt u ne).1 l
  by_cases hh : hinders s
  · have hh2 := hin.2 hh
    have a : rank t s2 = (ring t s2, sum_rest s, 0, 0) := by simp only [rank, lates, works, hh2, if_true, e]
    have b : rank t s = (ring t s, sum_rest s, 0, 0) := by simp only [rank, lates, works, hh, if_true]
    rw [a, b]
    refine (same_or_down r).imp id fun q => ⟨q, fun u hu => ?_, ?_⟩
    · unfold served.helper at *; rw [if_pos hh] at hu; rw [if_pos hh2]
      by_cases ne : u = i
      · subst ne; exact (out hu).elim
      · unfold inside at *; rw [pcs u ne]; exact hu
    · unfold served.helper; rw [if_pos hh]; exact out
  have hh2 : ¬ hinders s2 := fun x => hh (hin.1 x)
  have L : ∀ x, x ≤ s.n → (fun u => if late s2 u then 1 else 0) x ≤ (fun u => if late s u then 1 else 0) x := fun x _ => by
    have := ll x; (try dsimp only); split <;> split <;> first | omega | (rename_i p q; exact (q (this p)).elim)
  have z : lates s2 ≤ lates s := by
    unfold lates; rw [if_neg hh, if_neg hh2, n]; exact Temporal.sum_le _ L
  by_cases l : late s i
  · left
    have c : crowded s := ⟨i, hi, l⟩
    refine down_of r (Nat.le_of_eq e) z ?_
    by_cases l2 : late s2 i
    · right
      have c2 : crowded s2 := ⟨i, by rw [n]; exact hi, l2⟩
      have lf := (le l).resolve_left fun x => x l2.1
      unfold works; rw [if_neg hh, if_neg hh2, if_pos c, if_pos c2, n]
      refine Temporal.sum_falls (Nat.le_of_lt hi) (fun x _ => ?_) (by (try dsimp only); rw [if_pos l, if_pos l2]; exact lf)
      (try dsimp only)
      by_cases ne : x = i
      · subst ne; rw [if_pos l, if_pos l2]; exact Nat.le_of_lt lf
      · rw [pcs x ne]; by_cases q : late s x
        · rw [if_pos q, if_pos ((lt x ne).2 q)]; exact Nat.le_refl _
        · rw [if_neg q, if_neg fun y => q ((lt x ne).1 y)]; exact Nat.le_refl _
    · left
      unfold lates; rw [if_neg hh, if_neg hh2, n]
      exact Temporal.sum_falls (Nat.le_of_lt hi) L (by (try dsimp only); rw [if_pos l, if_neg l2]; exact Nat.zero_lt_one)
  have l2 : ¬ late s2 i := fun x => l (li x)
  have eqv : ∀ u, late s2 u ↔ late s u := fun u => by
    by_cases ne : u = i
    · subst ne; exact ⟨fun x => (l2 x).elim, fun x => (l x).elim⟩
    · exact lt u ne
  have ze : lates s2 = lates s := by unfold lates; rw [if_neg hh, if_neg hh2, n]; simp only [eqv]
  by_cases c : crowded s
  · have c2 : crowded s2 := by obtain ⟨u, hu, w⟩ := c; exact ⟨u, by rw [n]; exact hu, (eqv u).2 w⟩
    have we : works s2 = works s := by
      unfold works; rw [if_neg hh, if_neg hh2, if_pos c, if_pos c2, n]
      congr 1; funext x
      by_cases ne : x = i
      · subst ne; rw [if_neg l, if_neg l2]
      · simp only [eqv, pcs x ne]
    unfold rank; rw [e, ze, we]
    refine (same_or_down r).imp id fun q => ⟨q, fun u hu => ?_, ?_⟩
    · unfold served.helper at *; rw [if_neg hh, if_pos c] at hu; rw [if_neg hh2, if_pos c2]; exact (eqv u).2 hu
    · unfold served.helper; rw [if_neg hh, if_pos c]; exact l
  · left
    have c2 : ¬ crowded s2 := fun ⟨u, hu, w⟩ => c ⟨u, by rw [← n]; exact hu, (eqv u).1 w⟩
    have b : ¬ behind s i := fun b => by
      by_cases p : passed s i
      · exact l ⟨p, b⟩
      · exact nb p b
    have f := al hh b c
    refine down_of r (Nat.le_of_eq e) z (.inr ?_)
    unfold works; rw [if_neg hh, if_neg hh2, if_neg c, if_neg c2, n]
    have at_i : (if s2.pc i ≠ .idle ∧ ¬ behind s2 i then alone (s2.pc i) else 0) < (if s.pc i ≠ .idle ∧ ¬ behind s i then alone (s.pc i) else 0) := by
      rw [if_pos ⟨nj, fun x => b ((beh i).1 x)⟩, if_pos ⟨ni, b⟩]; exact f
    refine Temporal.sum_falls (Nat.le_of_lt hi) (fun x _ => ?_) at_i
    (try dsimp only)
    by_cases ne : x = i
    · subst ne; exact Nat.le_of_lt at_i
    · rw [pcs x ne]; simp only [beh]; exact Nat.le_refl _

theorem ask_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem ask_controls (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : controls s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem ask_single (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : single s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem ask_named (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : named s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem ask_last (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.ask i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : last s2 = last s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    have b : busy s2 ↔ busy s := by
      simp only [busy, controls, single, named, below, owns] at *
      constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
    unfold last; simp only [b, n0, n1]
  · exact absurd hs ne

theorem ask_ring (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.ask i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) (lt : last s2 = last s) : ∀ v, v < s.n → ahead t s2 v ≤ ahead t s v := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    intro v hv
    have fv := f0 v
    unfold ahead
    simp only [lt, away, n0, passed] at *
    clear f0 f1 h0 h1 h2 h3
    grind (splits := 24)
  · exact absurd hs ne

theorem pass_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.pass i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem pass_controls (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.pass i)) (ne : s2 ≠ s) : controls s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem pass_single (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.pass i)) (ne : s2 ≠ s) : single s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem pass_named (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.pass i)) (ne : s2 ≠ s) : named s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem pass_last (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.pass i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : last s2 = last s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    have b : busy s2 ↔ busy s := by
      simp only [busy, controls, single, named, below, owns] at *
      constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
    unfold last; simp only [b, n0, n1]
  · exact absurd hs ne

theorem pass_ring (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.pass i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) (lt : last s2 = last s) : ∀ v, v < s.n → ahead t s2 v ≤ ahead t s v := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    have la : last s = s.k ∧ away s t i ≤ away s t s.k ∨ i = t := by
      by_cases e : i = t
      · exact .inr e
      left
      have ct : s.control t ≠ 0 := by have := h1 t; have := h0.1 t; simp only [passed] at *; grind
      have nb : ¬ busy s := by
        rintro ⟨u, hu, w⟩
        have ku := h3 u w
        have cu := h1 u
        have := g.2.2 u hu (by simp only [before]; split <;> grind)
        grind
      refine ⟨by unfold last; rw [if_neg nb], ?_⟩
      have bt : ¬ before s t i := fun x => ct (g.2.2 t ht x)
      have kn := h0.2 (Nat.zero_lt_of_lt ht)
      simp only [before] at bt; unfold away; grind
    intro v hv
    have fv := f0 v
    unfold ahead
    simp only [lt, away, n0, passed] at *
    clear f0 f1 h0 h1 h2 h3
    grind (splits := 24)
  · exact absurd hs ne

theorem choose_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.choose i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem choose_controls (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.choose i)) (ne : s2 ≠ s) : controls s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem choose_single (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.choose i)) (ne : s2 ≠ s) : single s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem choose_named (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.choose i)) (ne : s2 ≠ s) : named s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem choose_last (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.choose i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : last s2 = last s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    have b : busy s2 ↔ busy s := by
      simp only [busy, controls, single, named, below, owns] at *
      constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
    unfold last; simp only [b, n0, n1]
  · exact absurd hs ne

theorem choose_ring (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.choose i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) (lt : last s2 = last s) : ∀ v, v < s.n → ahead t s2 v ≤ ahead t s v := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    intro v hv
    have fv := f0 v
    unfold ahead
    simp only [lt, away, n0, passed] at *
    clear f0 f1 h0 h1 h2 h3
    grind (splits := 24)
  · exact absurd hs ne

theorem retry_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.retry i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem retry_controls (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.retry i)) (ne : s2 ≠ s) : controls s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem retry_single (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.retry i)) (ne : s2 ≠ s) : single s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem retry_named (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.retry i)) (ne : s2 ≠ s) : named s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem retry_last (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.retry i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : last s2 = last s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    have b : busy s2 ↔ busy s := by
      simp only [busy, controls, single, named, below, owns] at *
      constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
    unfold last; simp only [b, n0, n1]
  · exact absurd hs ne

theorem retry_ring (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.retry i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) (lt : last s2 = last s) : ∀ v, v < s.n → ahead t s2 v ≤ ahead t s v := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    intro v hv
    have fv := f0 v
    unfold ahead
    simp only [lt, away, n0, passed] at *
    clear f0 f1 h0 h1 h2 h3
    grind (splits := 24)
  · exact absurd hs ne

theorem again_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.again i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem again_controls (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.again i)) (ne : s2 ≠ s) : controls s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem again_single (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.again i)) (ne : s2 ≠ s) : single s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem again_named (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.again i)) (ne : s2 ≠ s) : named s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem again_last (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.again i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : last s2 = last s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    have b : busy s2 ↔ busy s := by
      simp only [busy, controls, single, named, below, owns] at *
      constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
    unfold last; simp only [b, n0, n1]
  · exact absurd hs ne

theorem again_ring (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.again i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) (lt : last s2 = last s) : ∀ v, v < s.n → ahead t s2 v ≤ ahead t s v := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    intro v hv
    have fv := f0 v
    unfold ahead
    simp only [lt, away, n0, passed] at *
    clear f0 f1 h0 h1 h2 h3
    grind (splits := 24)
  · exact absurd hs ne

theorem settle_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.settle i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem settle_controls (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.settle i)) (ne : s2 ≠ s) : controls s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem settle_single (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.settle i)) (ne : s2 ≠ s) : single s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem settle_named (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.settle i)) (ne : s2 ≠ s) : named s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem settle_last (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.settle i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : last s2 = last s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    have b : busy s2 ↔ busy s := by
      simp only [busy, controls, single, named, below, owns] at *
      constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
    unfold last; simp only [b, n0, n1]
  · exact absurd hs ne

theorem settle_ring (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.settle i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) (lt : last s2 = last s) : ∀ v, v < s.n → ahead t s2 v ≤ ahead t s v := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    intro v hv
    have fv := f0 v
    unfold ahead
    simp only [lt, away, n0, passed] at *
    clear f0 f1 h0 h1 h2 h3
    grind (splits := 24)
  · exact absurd hs ne

theorem enter_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem enter_controls (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : controls s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem enter_single (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : single s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem enter_named (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : named s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem enter_ring (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.enter i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ring t s2 < ring t s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    have it : i ≠ t := by have := f0 t; grind
    have pi := f0 i
    have nb : ¬ busy s := by
      rintro ⟨u, hu, w⟩
      have := h2 u i (.inr (.inl w)) (.inl g.2); subst this; rw [g.2] at w; cases w
    have b2 : busy s2 := ⟨i, by rw [n0]; exact g.1, by rw [pi, if_pos rfl]⟩
    have l2 : last s2 = if i = 0 then s.n - 1 else i - 1 := by unfold last; rw [if_pos b2, n1, n0]
    refine ring_lt n0 ht g.1 ?_ fun v hv far => ?_
    · unfold ahead; rw [l2]; simp only [passed, away, n0, pi] at *; grind (splits := 24)
    · have fv := f0 v
      unfold ahead; rw [l2]; simp only [passed, away, n0] at *
      clear f0 f1 h0 h1 h2 h3
      grind (splits := 24)
  · exact absurd hs ne

theorem leave_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem leave_controls (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : controls s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem leave_single (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : single s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem leave_named (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : named s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem leave_last (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.leave i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : last s2 = last s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    have b : busy s := ⟨i, g⟩
    have b2 : ¬ busy s2 := by
      rintro ⟨u, hu, w⟩
      have := f0 u; have := h2 u i
      simp only [owns] at *; grind
    have := h3 i g.2
    unfold last; rw [if_pos b, if_neg b2, n1]; subst this; rfl
  · exact absurd hs ne

theorem leave_ring (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.leave i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) (lt : last s2 = last s) : ∀ v, v < s.n → ahead t s2 v ≤ ahead t s v := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    intro v hv
    have fv := f0 v
    unfold ahead
    simp only [lt, away, n0, passed] at *
    clear f0 f1 h0 h1 h2 h3
    grind (splits := 24)
  · exact absurd hs ne

theorem finish_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.finish i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem finish_controls (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.finish i)) (ne : s2 ≠ s) : controls s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem finish_single (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.finish i)) (ne : s2 ≠ s) : single s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem finish_named (s s2 : State) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.finish i)) (ne : s2 ≠ s) : named s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    simp only [below, controls, single, named, owns] at *
    grind (splits := 20)
  · exact absurd hs ne

theorem finish_last (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.finish i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : last s2 = last s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    have b : busy s2 ↔ busy s := by
      simp only [busy, controls, single, named, below, owns] at *
      constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
    unfold last; simp only [b, n0, n1]
  · exact absurd hs ne

theorem finish_ring (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.finish i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) (lt : last s2 = last s) : ∀ v, v < s.n → ahead t s2 v ≤ ahead t s v := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.control hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.k hs
    clear hs ne
    dsimp only at *
    intro v hv
    have fv := f0 v
    unfold ahead
    simp only [lt, away, n0, passed] at *
    clear f0 f1 h0 h1 h2 h3
    grind (splits := 24)
  · exact absurd hs ne

theorem rest_falls {s s2 : State} {t i : Nat} (hi : i < s.n) (n : s2.n = s.n) (r : ring t s2 ≤ ring t s)
    (pcs : ∀ u, u ≠ i → s2.pc u = s.pc u) (f : rest (s2.pc i) < rest (s.pc i)) : down (rank t s2) (rank t s) := by
  have x : sum_rest s2 < sum_rest s := by
    unfold sum_rest; rw [n]
    refine Temporal.sum_falls (Nat.le_of_lt hi) (fun u _ => ?_) f
    by_cases ne : u = i
    · subst ne; exact Nat.le_of_lt f
    · rw [pcs u ne]; exact Nat.le_refl _
  simp only [down, rank]; omega

theorem rest_same {s s2 : State} {i : Nat} (n : s2.n = s.n)
    (pcs : ∀ u, u ≠ i → s2.pc u = s.pc u) (f : rest (s2.pc i) = rest (s.pc i)) : sum_rest s2 = sum_rest s := by
  unfold sum_rest; rw [n]; congr 1; funext u
  by_cases ne : u = i
  · subst ne; exact f
  · rw [pcs u ne]

theorem hinders_same {s s2 : State} {i : Nat} (n : s2.n = s.n) (pcs : ∀ u, u ≠ i → s2.pc u = s.pc u)
    (a : ¬ inside s i) (b : ¬ inside s2 i) : hinders s2 ↔ hinders s := by
  have e : ∀ u, inside s2 u ↔ inside s u := fun u => by
    by_cases ne : u = i
    · subst ne; exact ⟨fun x => (b x).elim, fun x => (a x).elim⟩
    · unfold inside; rw [pcs u ne]
  unfold hinders; simp only [e, n]

theorem behind_same {s s2 : State} (n : s2.n = s.n) (k : s2.k = s.k)
    (c : ∀ u, s2.control u = 0 ↔ s.control u = 0) (u : Nat) : behind s2 u ↔ behind s u := by
  unfold behind before; simp only [n, k, ne_eq, c]

def inv (n : Nat) (s : State) : Prop := s.n = n ∧ below s ∧ controls s ∧ single s ∧ named s

theorem founded : WellFounded (fun x y : Nat × Nat × Nat × Nat => down x y) := by
  refine Subrelation.wf (r := (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))).rel) ?_
    (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))).wf
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [down] at h
  simp only [Prod.lex, WellFoundedRelation.rel, Prod.lex_def]
  exact h

theorem pass_moved (s s2 : State) (t i : Nat) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.pass i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : down (rank t s2) (rank t s) ∨
      rank t s2 = rank t s ∧ (∀ u, served.helper t s u → served.helper t s2 u) ∧ ¬ served.helper t s i := by
  have la := pass_last s s2 t i h0 h1 h2 h3 hs ht hp hq ne
  have ri := pass_ring s s2 t i h0 h1 h2 h3 hs ht hp hq ne la
  have g : i < s.n ∧ s.pc i = .scanning ∧ (∀ j, j < s.n → before s j i → s.control j = 0) := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have n : s2.n = s.n := by rw [hs]
  have pcs : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have pi : s2.pc i = .choosing := by rw [hs]; simp
  have gp := g.2.1
  have r := ring_le n ht ri
  have nbh : ¬ behind s i := fun ⟨j, hj, _, b, c⟩ => c (g.2.2 j hj b)
  have hi := g.1
  have a : ¬ inside s i := by simp [inside, gp]
  have b : ¬ inside s2 i := by simp [inside, pi]
  exact moved s s2 t i hi n (hinders_same n pcs a b)
    (behind_same n (by rw [hs]) fun u => by rw [hs])
    pcs r (rest_same n pcs (by rw [pi, gp]; rfl)) (by rw [gp]; decide) (by rw [pi]; decide) a b
    (fun _ => .inr nbh) (fun _ => nbh) (fun x => (nbh x.2).elim)
    (fun _ _ _ => by rw [pi, gp]; decide)

theorem choose_moved (s s2 : State) (t i : Nat) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.choose i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : down (rank t s2) (rank t s) ∨
      rank t s2 = rank t s ∧ (∀ u, served.helper t s u → served.helper t s2 u) ∧ ¬ served.helper t s i := by
  have la := choose_last s s2 t i h0 h1 h2 h3 hs ht hp hq ne
  have ri := choose_ring s s2 t i h0 h1 h2 h3 hs ht hp hq ne la
  have g : i < s.n ∧ s.pc i = .choosing := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have n : s2.n = s.n := by rw [hs]
  have pcs : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have pi : s2.pc i = .checking := by rw [hs]; simp
  have gp := g.2
  have r := ring_le n ht ri
  have hi := g.1
  have a : ¬ inside s i := by simp [inside, gp]
  have b : ¬ inside s2 i := by simp [inside, pi]
  exact moved s s2 t i hi n (hinders_same n pcs a b)
    (behind_same n (by rw [hs]) fun u => by rw [hs]; have := (h1 i).1; rw [gp] at this; dsimp only; by_cases e : u = i <;> simp_all)
    pcs r (rest_same n pcs (by rw [pi, gp]; rfl)) (by rw [gp]; decide) (by rw [pi]; decide) a b
    (fun _ => .inl (by simp [passed, gp])) (fun x => (x (by simp [passed, gp])).elim) (fun _ => .inr (by rw [pi, gp]; decide))
    (fun _ _ _ => by rw [pi, gp]; decide)

theorem retry_moved (s s2 : State) (t i : Nat) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.retry i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : down (rank t s2) (rank t s) ∨
      rank t s2 = rank t s ∧ (∀ u, served.helper t s u → served.helper t s2 u) ∧ ¬ served.helper t s i := by
  have la := retry_last s s2 t i h0 h1 h2 h3 hs ht hp hq ne
  have ri := retry_ring s s2 t i h0 h1 h2 h3 hs ht hp hq ne la
  have g : i < s.n ∧ s.pc i = .checking ∧ (∃ j, j < s.n ∧ j ≠ i ∧ s.control j = 2) := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have n : s2.n = s.n := by rw [hs]
  have pcs : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have pi : s2.pc i = .raising := by rw [hs]; simp
  have gp := g.2.1
  have r := ring_le n ht ri
  have hi := g.1
  have a : ¬ inside s i := by simp [inside, gp]
  have b : ¬ inside s2 i := by simp [inside, pi]
  exact moved s s2 t i hi n (hinders_same n pcs a b)
    (behind_same n (by rw [hs]) fun u => by rw [hs])
    pcs r (rest_same n pcs (by rw [pi, gp]; rfl)) (by rw [gp]; decide) (by rw [pi]; decide) a b
    (fun _ => .inl (by simp [passed, gp])) (fun x => (x (by simp [passed, gp])).elim) (fun _ => .inr (by rw [pi, gp]; decide))
    (fun hh b c => by
      obtain ⟨_, _, j, hj, ji, cj⟩ := g
      have ci : s.control i ≠ 0 := fun x => by have := (h1 i).1.1 x; rw [gp] at this; cases this
      have bj := (behind_total s i j hi hj (fun e => ji e.symm) ci (by omega)).resolve_left b
      refine (c ⟨j, hj, ?_, bj⟩).elim
      have x := h1 j
      have y : ¬ inside s j := fun y => hh ⟨j, hj, y⟩
      unfold inside at y; unfold passed
      cases p : s.pc j <;> simp_all)

theorem again_moved (s s2 : State) (t i : Nat) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.again i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : down (rank t s2) (rank t s) ∨
      rank t s2 = rank t s ∧ (∀ u, served.helper t s u → served.helper t s2 u) ∧ ¬ served.helper t s i := by
  have la := again_last s s2 t i h0 h1 h2 h3 hs ht hp hq ne
  have ri := again_ring s s2 t i h0 h1 h2 h3 hs ht hp hq ne la
  have g : i < s.n ∧ s.pc i = .raising := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have n : s2.n = s.n := by rw [hs]
  have pcs : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have pi : s2.pc i = .scanning := by rw [hs]; simp
  have gp := g.2
  have r := ring_le n ht ri
  have hi := g.1
  have a : ¬ inside s i := by simp [inside, gp]
  have b : ¬ inside s2 i := by simp [inside, pi]
  exact moved s s2 t i hi n (hinders_same n pcs a b)
    (behind_same n (by rw [hs]) fun u => by rw [hs]; have := (h1 i).1; rw [gp] at this; dsimp only; by_cases e : u = i <;> simp_all)
    pcs r (rest_same n pcs (by rw [pi, gp]; rfl)) (by rw [gp]; decide) (by rw [pi]; decide) a b
    (fun _ => .inl (by simp [passed, gp])) (fun x => (x (by simp [passed, gp])).elim) (fun _ => .inl (by simp [passed, pi]))
    (fun _ _ _ => by rw [pi, gp]; decide)

theorem settle_moved (s s2 : State) (t i : Nat) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.settle i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : down (rank t s2) (rank t s) ∨
      rank t s2 = rank t s ∧ (∀ u, served.helper t s u → served.helper t s2 u) ∧ ¬ served.helper t s i := by
  have la := settle_last s s2 t i h0 h1 h2 h3 hs ht hp hq ne
  have ri := settle_ring s s2 t i h0 h1 h2 h3 hs ht hp hq ne la
  have g : i < s.n ∧ s.pc i = .checking ∧ (∀ j, j < s.n → j ≠ i → s.control j ≠ 2) := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have n : s2.n = s.n := by rw [hs]
  have pcs : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have pi : s2.pc i = .taking := by rw [hs]; simp
  have gp := g.2.1
  have r := ring_le n ht ri
  have hi := g.1
  have a : ¬ inside s i := by simp [inside, gp]
  have b : ¬ inside s2 i := by simp [inside, pi]
  exact moved s s2 t i hi n (hinders_same n pcs a b)
    (behind_same n (by rw [hs]) fun u => by rw [hs])
    pcs r (rest_same n pcs (by rw [pi, gp]; rfl)) (by rw [gp]; decide) (by rw [pi]; decide) a b
    (fun _ => .inl (by simp [passed, gp])) (fun x => (x (by simp [passed, gp])).elim) (fun _ => .inr (by rw [pi, gp]; decide))
    (fun _ _ _ => by rw [pi, gp]; decide)

theorem ask_moved (s s2 : State) (t i : Nat) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.ask i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : down (rank t s2) (rank t s) := by
  have la := ask_last s s2 t i h0 h1 h2 h3 hs ht hp hq ne
  have ri := ask_ring s s2 t i h0 h1 h2 h3 hs ht hp hq ne la
  have g : i < s.n ∧ s.pc i = .idle := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have n : s2.n = s.n := by rw [hs]
  have pcs : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have pi : s2.pc i = .scanning := by rw [hs]; simp
  have gp := g.2
  have r := ring_le n ht ri
  exact rest_falls g.1 n r pcs (by rw [pi, gp]; decide)

theorem leave_moved (s s2 : State) (t i : Nat) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.leave i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : down (rank t s2) (rank t s) := by
  have la := leave_last s s2 t i h0 h1 h2 h3 hs ht hp hq ne
  have ri := leave_ring s s2 t i h0 h1 h2 h3 hs ht hp hq ne la
  have g : i < s.n ∧ s.pc i = .critical := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have n : s2.n = s.n := by rw [hs]
  have pcs : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have pi : s2.pc i = .leaving := by rw [hs]; simp
  have gp := g.2
  have r := ring_le n ht ri
  exact rest_falls g.1 n r pcs (by rw [pi, gp]; decide)

theorem finish_moved (s s2 : State) (t i : Nat) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (hs : s2 = step s (.finish i)) (ht : t < s.n)
    (hp : (s.pc t = .scanning ∨ passed s t)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : down (rank t s2) (rank t s) := by
  have la := finish_last s s2 t i h0 h1 h2 h3 hs ht hp hq ne
  have ri := finish_ring s s2 t i h0 h1 h2 h3 hs ht hp hq ne la
  have g : i < s.n ∧ s.pc i = .leaving := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have n : s2.n = s.n := by rw [hs]
  have pcs : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have pi : s2.pc i = .idle := by rw [hs]; simp
  have gp := g.2
  have r := ring_le n ht ri
  exact rest_falls g.1 n r pcs (by rw [pi, gp]; decide)

theorem lowered {n t : Nat} (ht : t < n) (s : State) (a : Action) (h : inv n s) (hp : (s.pc t = .scanning ∨ passed s t))
    (hq : (step s a).pc t ≠ .critical) (ne : step s a ≠ s) :
    down (rank t (step s a)) (rank t s) ∨ rank t (step s a) = rank t s ∧
      (∀ u, served.helper t s u → served.helper t (step s a) u) ∧ ∀ u, moves u a → ¬ served.helper t s u := by
  obtain ⟨hz, h0, h1, h2, h3⟩ := h
  subst hz
  cases a with
  | start m => exact absurd (by simp only [step]; rw [if_neg (by omega)]) ne
  | enter i => exact .inl (.inl (enter_ring s _ t i h0 h1 h2 h3 rfl ht hp hq ne))
  | pass i =>
    exact (pass_moved s _ t i h0 h1 h2 h3 rfl ht hp hq ne).imp id fun ⟨x, y, z⟩ => ⟨x, y, fun u m => by
      have e : u = i := by simp [moves] at m; exact m.symm
      rw [e]; exact z⟩
  | choose i =>
    exact (choose_moved s _ t i h0 h1 h2 h3 rfl ht hp hq ne).imp id fun ⟨x, y, z⟩ => ⟨x, y, fun u m => by
      have e : u = i := by simp [moves] at m; exact m.symm
      rw [e]; exact z⟩
  | retry i =>
    exact (retry_moved s _ t i h0 h1 h2 h3 rfl ht hp hq ne).imp id fun ⟨x, y, z⟩ => ⟨x, y, fun u m => by
      have e : u = i := by simp [moves] at m; exact m.symm
      rw [e]; exact z⟩
  | again i =>
    exact (again_moved s _ t i h0 h1 h2 h3 rfl ht hp hq ne).imp id fun ⟨x, y, z⟩ => ⟨x, y, fun u m => by
      have e : u = i := by simp [moves] at m; exact m.symm
      rw [e]; exact z⟩
  | settle i =>
    exact (settle_moved s _ t i h0 h1 h2 h3 rfl ht hp hq ne).imp id fun ⟨x, y, z⟩ => ⟨x, y, fun u m => by
      have e : u = i := by simp [moves] at m; exact m.symm
      rw [e]; exact z⟩
  | ask i => exact .inl (ask_moved s _ t i h0 h1 h2 h3 rfl ht hp hq ne)
  | leave i => exact .inl (leave_moved s _ t i h0 h1 h2 h3 rfl ht hp hq ne)
  | finish i => exact .inl (finish_moved s _ t i h0 h1 h2 h3 rfl ht hp hq ne)

theorem inv_all {n : Nat} (hn : 0 < n) : Temporal.always (begun n) step (inv n) :=
  Temporal.always_of_inductive
    (by simp only [inv, begun, below, controls, single, named, owns]; grind)
    (fun s a h => by
      by_cases ne : step s a = s
      · rw [ne]; exact h
      obtain ⟨hz, h0, h1, h2, h3⟩ := h
      cases a with
      | start m => exact (ne (by simp only [step]; rw [if_neg (by omega)])).elim
      | ask i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, ask_below s _ i h0 h1 h2 h3 rfl ne, ask_controls s _ i h0 h1 h2 h3 rfl ne, ask_single s _ i h0 h1 h2 h3 rfl ne, ask_named s _ i h0 h1 h2 h3 rfl ne⟩
      | pass i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, pass_below s _ i h0 h1 h2 h3 rfl ne, pass_controls s _ i h0 h1 h2 h3 rfl ne, pass_single s _ i h0 h1 h2 h3 rfl ne, pass_named s _ i h0 h1 h2 h3 rfl ne⟩
      | choose i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, choose_below s _ i h0 h1 h2 h3 rfl ne, choose_controls s _ i h0 h1 h2 h3 rfl ne, choose_single s _ i h0 h1 h2 h3 rfl ne, choose_named s _ i h0 h1 h2 h3 rfl ne⟩
      | retry i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, retry_below s _ i h0 h1 h2 h3 rfl ne, retry_controls s _ i h0 h1 h2 h3 rfl ne, retry_single s _ i h0 h1 h2 h3 rfl ne, retry_named s _ i h0 h1 h2 h3 rfl ne⟩
      | again i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, again_below s _ i h0 h1 h2 h3 rfl ne, again_controls s _ i h0 h1 h2 h3 rfl ne, again_single s _ i h0 h1 h2 h3 rfl ne, again_named s _ i h0 h1 h2 h3 rfl ne⟩
      | settle i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, settle_below s _ i h0 h1 h2 h3 rfl ne, settle_controls s _ i h0 h1 h2 h3 rfl ne, settle_single s _ i h0 h1 h2 h3 rfl ne, settle_named s _ i h0 h1 h2 h3 rfl ne⟩
      | enter i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, enter_below s _ i h0 h1 h2 h3 rfl ne, enter_controls s _ i h0 h1 h2 h3 rfl ne, enter_single s _ i h0 h1 h2 h3 rfl ne, enter_named s _ i h0 h1 h2 h3 rfl ne⟩
      | leave i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, leave_below s _ i h0 h1 h2 h3 rfl ne, leave_controls s _ i h0 h1 h2 h3 rfl ne, leave_single s _ i h0 h1 h2 h3 rfl ne, leave_named s _ i h0 h1 h2 h3 rfl ne⟩
      | finish i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, finish_below s _ i h0 h1 h2 h3 rfl ne, finish_controls s _ i h0 h1 h2 h3 rfl ne, finish_single s _ i h0 h1 h2 h3 rfl ne, finish_named s _ i h0 h1 h2 h3 rfl ne⟩)

theorem waits (s : State) (a : Action) (t : Nat) (hp : (s.pc t = .scanning ∨ passed s t)) (hq : (step s a).pc t ≠ .critical) (hn : t < s.n) :
    (step s a).pc t = .scanning ∨ passed (step s a) t := by
  obtain ⟨s2, hs⟩ : ∃ s2, s2 = step s a := ⟨_, rfl⟩
  rw [← hs] at hq ⊢
  unfold passed at *
  cases a <;> simp only [step] at hs <;> split at hs <;> have f0 := congrFun (congrArg State.pc hs) t <;>
    clear hs <;> (try dsimp only at f0) <;> grind

def far (s : State) (u : Nat) : Nat := if u ≤ s.k then s.k - u else s.k + s.n - u

theorem far_of_before (s : State) (j u : Nat) (hk : s.k < s.n) (hj : j < s.n) (hu : u < s.n) (b : before s j u) :
    far s j < far s u := by
  unfold far; unfold before at b
  split at b <;> (repeat' split) <;> omega

theorem front (s : State) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (d : Nat) : ∀ u, far s u = d → u < s.n → s.pc u ≠ .idle →
    ∃ w, w < s.n ∧ s.pc w ≠ .idle ∧ ¬ behind s w := by
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro u e hu c
    by_cases b : behind s u
    · obtain ⟨j, hj, _, b, z⟩ := b
      exact ih (far s j) (e ▸ far_of_before s j u (h0.2 (by omega)) hj hu b) j rfl hj fun x => z ((h1 j).1.2 x)
    · exact ⟨u, hu, c, b⟩

theorem some_helper (s : State) (t : Nat) (h0 : below s) (h1 : controls s) (h2 : single s) (h3 : named s) (ht : t < s.n) (hp : (s.pc t = .scanning ∨ passed s t)) : ∃ u, u < s.n ∧ served.helper t s u := by
  unfold served.helper
  by_cases hh : hinders s
  · obtain ⟨u, hu, x⟩ := hh; exact ⟨u, hu, by rw [if_pos ⟨u, hu, x⟩]; exact x⟩
  by_cases c : crowded s
  · obtain ⟨u, hu, x⟩ := c; exact ⟨u, hu, by rw [if_neg hh, if_pos ⟨u, hu, x⟩]; exact x⟩
  obtain ⟨u, hu, x⟩ := front s h0 h1 h2 h3 _ t rfl ht (by unfold passed at hp; grind)
  exact ⟨u, hu, by rw [if_neg hh, if_neg c]; exact x⟩

theorem helper_moves (s : State) (t u : Nat) (h0 : below s) (hu : served.helper t s u) :
    Temporal.enabled step (moves u) s := by
  have act : s.pc u ≠ .idle := by
    unfold served.helper inside late passed at hu; split at hu
    · grind
    · split at hu <;> grind
  have lt := h0.1 u act
  have wake : ∀ a, moves u a → (step s a).pc u ≠ s.pc u → Temporal.enabled step (moves u) s :=
    fun a m x => ⟨a, m, fun e => x (by rw [e])⟩
  cases c : s.pc u with
  | idle => exact (act c).elim
  | scanning =>
    have nb : ¬ behind s u := by
      unfold served.helper inside late passed at hu; split at hu
      · grind
      · split at hu <;> grind
    have free : ∀ j, j < s.n → before s j u → s.control j = 0 := fun j hj b =>
      Classical.byContradiction fun z => nb ⟨j, hj, fun e => by subst e; simp only [before] at b; split at b <;> omega, b, z⟩
    exact wake (.pass u) (by simp [moves]) (by simp only [step]; rw [if_pos ⟨lt, c, free⟩]; simp [c])
  | choosing => exact wake (.choose u) (by simp [moves]) (by simp [step, lt, c])
  | checking =>
    by_cases z : ∃ j, j < s.n ∧ j ≠ u ∧ s.control j = 2
    · exact wake (.retry u) (by simp [moves]) (by simp only [step]; rw [if_pos ⟨lt, c, z⟩]; simp [c])
    · exact wake (.settle u) (by simp [moves])
        (by simp only [step]; rw [if_pos ⟨lt, c, fun j hj ne x => z ⟨j, hj, ne, x⟩⟩]; simp [c])
  | raising => exact wake (.again u) (by simp [moves]) (by simp [step, lt, c])
  | taking => exact wake (.enter u) (by simp [moves]) (by simp [step, lt, c])
  | critical => exact wake (.leave u) (by simp [moves]) (by simp [step, lt, c])
  | leaving => exact wake (.finish u) (by simp [moves]) (by simp [step, lt, c])

theorem served.holds : served := by
  intro n t ht
  have facts := inv_all (Nat.zero_lt_of_lt ht)
  refine Temporal.leadsTo_of_wider (wider := fun s => (s.pc t = .scanning ∨ passed s t)) (fun s _ hp => .inl hp) ?_
  exact Temporal.leadsTo_of_helper (inv := Temporal.Reachable (begun n) step) founded (fun u => moves u) (· < n)
    (fun run hr => hr)
    (by obtain ⟨run, h⟩ := @Temporal.strong_possible State Action ⟨.start 0⟩ (begun n) step (fun u => moves u)
        exact ⟨run, fun u _ => Temporal.weak_of_strong (h u)⟩)
    (fun _ r => r) (rank t) (fun s u => served.helper t s u)
    (fun s h hp _ => by
      obtain ⟨hz, h0, h1, h2, h3⟩ := facts _ h
      subst hz
      exact some_helper s t h0 h1 h2 h3 ht hp)
    (fun s a h hp _ hq => ⟨waits s a t hp hq (by have := (facts _ h).1; omega),
      (Classical.em (step s a = s)).elim (fun e => .inr (by rw [e])) fun ne =>
        (lowered ht s a (facts _ h) hp hq ne).imp id fun x => x.1⟩)
    (fun s a u h hp _ hu hq => (Classical.em (step s a = s)).elim (fun e => .inr (by rw [e]; exact hu))
      fun ne => (lowered ht s a (facts _ h) hp hq ne).imp id fun x => x.2.1 u hu)
    (fun s u h hp _ hu => helper_moves s t u (facts _ h).2.1 hu)
    (fun s a u h hp _ hu ha ne hq => (lowered ht s a (facts _ h) hp hq ne).elim id fun x => (x.2.2 u ha hu).elim)

end Knuth
