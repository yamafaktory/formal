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

namespace LamportThreeBit

def below (s : State) : Prop := ∀ u, s.pc u ≠ .idle → u < s.n
def parts (s : State) : Prop := ∀ u, s.y u = false ↔ s.pc u = .idle
def bits (s : State) : Prop := (∀ u, s.pc u = .idle ∨ s.pc u = .raising ∨ s.pc u = .closing → s.x u = false) ∧
  ∀ u, s.pc u = .checking → s.x u = true

def lastOf (y : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => if y k = true then k else lastOf y k

theorem last_spec (y : Nat → Bool) (t : Nat) (yt : y t = true) : ∀ n, t < n →
    lastOf y n < n ∧ y (lastOf y n) = true ∧ t ≤ lastOf y n ∧ ∀ q, q < n → lastOf y n < q → y q = false
  | n + 1, h => by
    unfold lastOf
    by_cases c : y n = true
    · rw [if_pos c]; exact ⟨by omega, c, by omega, fun q _ _ => by omega⟩
    · rw [if_neg c]
      have ne : t ≠ n := fun e => c (e ▸ yt)
      obtain ⟨a, b, d, e⟩ := last_spec y t yt n (by omega)
      refine ⟨by omega, b, d, fun q hq l => ?_⟩
      by_cases x : q = n
      · subst x; simpa using c
      · exact e q (by omega) l

def last (s : State) : Nat := lastOf s.y s.n

def star (s : State) (f : Nat) : Prop :=
  f < s.n ∧ s.y f = true ∧ s.z f = s.z (last s) ∧ ∀ j, j < f → s.y j = true → s.z j ≠ s.z (last s)

theorem greatest (y : Nat → Bool) : ∀ f, (∀ q, q < f → y q = false) ∨
    ∃ p, p < f ∧ y p = true ∧ ∀ q, q < f → p < q → y q = false
  | 0 => .inl fun q h => by omega
  | f + 1 => by
    by_cases c : y f = true
    · exact .inr ⟨f, by omega, c, fun q _ _ => by omega⟩
    · have c2 : y f = false := by simpa using c
      rcases greatest y f with no | ⟨p, hp, yp, up⟩
      · exact .inl fun q hq => by
          by_cases e : q = f
          · subst e; exact c2
          · exact no q (by omega)
      · exact .inr ⟨p, by omega, yp, fun q hq l => by
          by_cases e : q = f
          · subst e; exact c2
          · exact up q (by omega) l⟩

theorem star_exists (s : State) (t : Nat) (ht : t < s.n) (yt : s.y t = true) : ∃ f, star s f := by
  obtain ⟨a, b, _, _⟩ := last_spec s.y t yt s.n ht
  have go : ∀ d f, f = d → f < s.n → s.y f = true → s.z f = s.z (last s) → ∃ f, star s f := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
      intro f e hf y z
      by_cases c : ∃ j, j < f ∧ s.y j = true ∧ s.z j = s.z (last s)
      · obtain ⟨j, hj, yj, zj⟩ := c
        exact ih j (by omega) j rfl (by omega) yj zj
      · exact ⟨f, hf, y, z, fun j hj yj zj => c ⟨j, hj, yj, zj⟩⟩
  exact go _ _ rfl a b rfl

theorem two {a b c : Bool} (x : a ≠ c) (y : b ≠ c) : a = b := by cases a <;> cases b <;> cases c <;> simp_all

theorem first_of_star (s : State) (f : Nat) (h : star s f) : first s f := by
  obtain ⟨hf, yf, zf, low⟩ := h
  obtain ⟨a, b, _, d⟩ := last_spec s.y f yf s.n hf
  refine ⟨hf, yf, ?_, fun j hj yj c => ?_⟩
  · rcases greatest s.y f with no | ⟨p, hp, yp, up⟩
    · exact .inr ⟨no, last s, a, b, d, zf⟩
    · exact .inl ⟨p, hp, yp, fun q hq l => up q hq l, fun e => low p hp yp (by rw [← e]; exact zf)⟩
  · have zj := low j hj yj
    rcases c with ⟨p, hp, yp, _, ne⟩ | ⟨_, m, hm, ym, top, e⟩
    · exact ne (two zj (low p (by omega) yp))
    · have : m = last s := by
        rcases Nat.lt_trichotomy m (last s) with l | l | l
        · have := top (last s) a l; have b' : s.y (last s) = true := b; rw [b'] at this; cases this
        · exact l
        · have := d m hm l; rw [ym] at this; cases this
      rw [this] at e; exact zj e

theorem star_of_first (s : State) (f : Nat) (h : first s f) : star s f := by
  obtain ⟨g, hg⟩ := star_exists s f h.1 h.2.1
  have k := first_of_star s g hg
  have : f = g := by
    rcases Nat.lt_trichotomy f g with l | l | l
    · exact (k.2.2.2 f l h.2.1 h.2.2.1).elim
    · exact l
    · exact (h.2.2.2 g l k.2.1 k.2.2.1).elim
  subst this; exact hg

theorem star_one {s : State} {f g : Nat} (a : star s f) (b : star s g) : f = g := by
  rcases Nat.lt_trichotomy f g with l | l | l
  · exact (b.2.2.2 f l a.2.1 a.2.2.1).elim
  · exact l
  · exact (a.2.2.2 g l b.2.1 b.2.2.1).elim

def clear (s : State) (u : Nat) : Prop := ∀ j, j < s.n → within (s.f u) u j → s.y j = false

open Classical in
noncomputable def dig (act free : Prop) : Phase → Nat
  | .hiding | .closing => if act then 3 else 1
  | .critical | .checking => if act then 2 else 4
  | .scanning => if act then 2 else if free then 4 else 0
  | _ => if act then 2 else 0

open Classical in
noncomputable def above (t : Nat) (s : State) (u : Nat) : Nat :=
  if t < u then dig (s.z u ≠ s.z t) (clear s u) (s.pc u) else 0

open Classical in
noncomputable def under (t : Nat) (s : State) (u : Nat) : Nat :=
  if u < t then dig (s.z u = s.z (last s)) (clear s u) (s.pc u) else 0

open Classical in
noncomputable def val (s : State) (u : Nat) : Nat :=
  match s.pc u with
  | .raising | .checking => 3
  | .reading => if s.x u = true then 2 else 0
  | .scanning => if clear s u then 4 else if s.x u = true then 1 else 0
  | .critical | .hiding => 1
  | _ => 0

def own (s : State) (u : Nat) : Nat :=
  match s.pc u with
  | .scanning => if s.f u = u then (if s.x u = true then 4 else 7) else 9
  | .reading => if s.x u = true then 5 else 8
  | .raising => 6
  | .checking => 3
  | .critical => 2
  | .hiding => 1
  | _ => 0

open Classical in
noncomputable def others (s : State) (u : Nat) : Nat := if star s u then 0 else val s u

open Classical in
noncomputable def mine (s : State) (u : Nat) : Nat := if star s u then own s u else 0

def crowd (s : State) : Prop := ∃ w, w < s.n ∧ 0 < others s w

def away (s : State) (u : Nat) : Nat := if s.y u = true then 0 else 1

def helper (s : State) (u : Nat) : Prop := (crowd s ∧ 0 < others s u) ∨ (¬ crowd s ∧ star s u)

open Classical in
noncomputable def rank (t : Nat) (s : State) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (Temporal.ordered 5 (above t s) s.n, s.n - last s, Temporal.ordered 5 (under t s) s.n,
    Temporal.total (away s) s.n, Temporal.total (others s) s.n,
    if crowd s then 0 else Temporal.total (mine s) s.n)

def down (x y : Nat × Nat × Nat × Nat × Nat × Nat) : Prop :=
  x.1 < y.1 ∨ x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ x.2.1 = y.2.1 ∧ (x.2.2.1 < y.2.2.1 ∨ x.2.2.1 = y.2.2.1 ∧
    (x.2.2.2.1 < y.2.2.2.1 ∨ x.2.2.2.1 = y.2.2.2.1 ∧ (x.2.2.2.2.1 < y.2.2.2.2.1 ∨ x.2.2.2.2.1 = y.2.2.2.2.1 ∧
      x.2.2.2.2.2 < y.2.2.2.2.2))))

theorem founded : WellFounded (fun x y : Nat × Nat × Nat × Nat × Nat × Nat => down x y) := by
  let r := Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))))
  refine Subrelation.wf (r := r.rel) ?_ r.wf
  rintro ⟨a, b, c, d, e, f⟩ ⟨a', b', c', d', e', f'⟩ h
  simp only [down] at h
  simp only [r, Prod.lex, WellFoundedRelation.rel, Prod.lex_def]
  exact h

theorem dig_small (a b : Prop) (p : Phase) : dig a b p < 5 := by unfold dig; split <;> (repeat' split) <;> omega

theorem above_small (t : Nat) (s : State) (u : Nat) : above t s u < 5 := by
  unfold above; split
  · exact dig_small _ _ _
  · omega

theorem under_small (t : Nat) (s : State) (u : Nat) : under t s u < 5 := by
  unfold under; split
  · exact dig_small _ _ _
  · omega

theorem dig_mono {a a2 b b2 : Prop} (p : Phase) (x : a2 ↔ a) (y : b2 → b) : dig a2 b2 p ≤ dig a b p := by
  have e : a2 = a := propext x
  subst e; unfold dig; split <;> (repeat' split) <;> first | omega | (exfalso; simp_all; done)

/-- What a step of thread `i` that keeps `y` and `z` does. -/
theorem quiet {s s2 : State} {t i : Nat} (hi : i < s.n) (ht : t < s.n) (n : s2.n = s.n) (y : s2.y = s.y) (z : s2.z = s.z)
    (same : ∀ u, u ≠ i → s2.pc u = s.pc u ∧ s2.x u = s.x u ∧ s2.f u = s.f u)
    (d1 : above t s2 i ≤ above t s i) (d3 : under t s2 i ≤ under t s i)
    (v : ¬ star s i → val s2 i < val s i ∨ val s2 i = 0 ∧ val s i = 0)
    (o : star s i → ¬ crowd s → own s2 i < own s i) :
    down (rank t s2) (rank t s) ∨
      rank t s2 = rank t s ∧ (∀ u, helper s u → helper s2 u) ∧ ¬ helper s i := by
  have la : last s2 = last s := by unfold last; rw [n, y]
  have cl : ∀ u, u ≠ i → (clear s2 u ↔ clear s u) := fun u hu => by unfold clear; rw [n, y, (same u hu).2.2]
  have st : ∀ u, star s2 u ↔ star s u := fun u => by unfold star; rw [n, y, z, la]
  have a : Temporal.ordered 5 (above t s2) s.n ≤ Temporal.ordered 5 (above t s) s.n :=
    Temporal.ordered_le fun u _ => by
      by_cases e : u = i
      · subst e; exact d1
      · unfold above; rw [z, (same u e).1]; split
        · exact dig_mono _ Iff.rfl (cl u e).1
        · exact Nat.le_refl _
  have b : Temporal.ordered 5 (under t s2) s.n ≤ Temporal.ordered 5 (under t s) s.n :=
    Temporal.ordered_le fun u _ => by
      by_cases e : u = i
      · subst e; exact d3
      · unfold under; rw [z, la, (same u e).1]; split
        · exact dig_mono _ Iff.rfl (cl u e).1
        · exact Nat.le_refl _
  have c : away s2 = away s := by funext u; unfold away; rw [y]
  have vs : ∀ u, u ≠ i → val s2 u = val s u := fun u hu => by
    have p := same u hu
    unfold val; rw [p.1, p.2.1, propext (cl u hu)]
  have ot : ∀ u, u ≠ i → others s2 u = others s u := fun u hu => by unfold others; rw [propext (st u), vs u hu]
  have oi : others s2 i < others s i ∨ others s2 i = 0 ∧ others s i = 0 := by
    unfold others; rw [propext (st i)]
    by_cases q : star s i
    · rw [if_pos q, if_pos q]; exact .inr ⟨rfl, rfl⟩
    · rw [if_neg q, if_neg q]; exact v q
  rcases oi with lt | ⟨z2, z1⟩
  · left
    have f := Temporal.sum_falls (f := others s) (g := others s2) (Nat.le_of_lt hi) (fun u _ => by
      by_cases e : u = i
      · subst e; exact Nat.le_of_lt lt
      · exact Nat.le_of_eq (ot u e)) lt
    simp only [down, rank]; rw [n, la, c]; omega
  have eo : others s2 = others s := by
    funext u
    by_cases e : u = i
    · subst e; rw [z1, z2]
    · exact ot u e
  have cr : crowd s2 ↔ crowd s := by unfold crowd; rw [n, eo]
  have hh : ∀ u, helper s u → helper s2 u := fun u h => by unfold helper at *; rw [propext cr, eo, propext (st u)]; exact h
  by_cases k : crowd s
  · by_cases l : Temporal.ordered 5 (above t s2) s.n < Temporal.ordered 5 (above t s) s.n ∨
        Temporal.ordered 5 (under t s2) s.n < Temporal.ordered 5 (under t s) s.n
    · left; simp only [down, rank]; rw [n, la, c]; omega
    · right
      refine ⟨?_, hh, fun h => ?_⟩
      · unfold rank; rw [n, la, c, eo, if_pos k, if_pos (cr.2 k)]
        rw [show Temporal.ordered 5 (above t s2) s.n = Temporal.ordered 5 (above t s) s.n by omega,
          show Temporal.ordered 5 (under t s2) s.n = Temporal.ordered 5 (under t s) s.n by omega]
      · rcases h with ⟨_, p⟩ | ⟨p, _⟩
        · omega
        · exact p k
  by_cases q : star s i
  · left
    have oo := o q k
    have f := Temporal.sum_falls (f := mine s) (g := mine s2) (Nat.le_of_lt hi) (fun u _ => by
      unfold mine; rw [propext (st u)]
      by_cases e : u = i
      · subst e; rw [if_pos q, if_pos q]; exact Nat.le_of_lt oo
      · rw [if_neg fun x => e (star_one x q)]; exact Nat.zero_le _)
      (by unfold mine; rw [propext (st i), if_pos q, if_pos q]; exact oo)
    simp only [down, rank]; rw [n, la, c, eo, if_neg k, if_neg fun x => k (cr.1 x)]; omega
  · have em : Temporal.total (mine s2) s.n = Temporal.total (mine s) s.n := by
      congr 1; funext u; unfold mine; rw [propext (st u)]
      by_cases e : u = i
      · subst e; rw [if_neg q, if_neg q]
      · have p := same u e
        unfold own; rw [p.1, p.2.1, p.2.2]
    by_cases l : Temporal.ordered 5 (above t s2) s.n < Temporal.ordered 5 (above t s) s.n ∨
        Temporal.ordered 5 (under t s2) s.n < Temporal.ordered 5 (under t s) s.n
    · left; simp only [down, rank]; rw [n, la, c]; omega
    · right
      refine ⟨?_, hh, fun h => ?_⟩
      · unfold rank; rw [n, la, c, eo, if_neg k, if_neg fun x => k (cr.1 x), em]
        rw [show Temporal.ordered 5 (above t s2) s.n = Temporal.ordered 5 (above t s) s.n by omega,
          show Temporal.ordered 5 (under t s2) s.n = Temporal.ordered 5 (under t s) s.n by omega]
      · rcases h with ⟨p, _⟩ | ⟨_, p⟩
        · exact k p
        · exact q p

theorem ask_down {s s2 : State} {t i : Nat} (hi : i < s.n) (ht : t < s.n) (yt : s.y t = true) (yi : s.y i = false)
    (n : s2.n = s.n) (z : s2.z = s.z) (f : s2.f = s.f) (yn : ∀ u, s2.y u = if u = i then true else s.y u)
    (pi : s.pc i = .idle) (pi2 : s2.pc i = .raising) (pn : ∀ u, u ≠ i → s2.pc u = s.pc u) :
    down (rank t s2) (rank t s) := by
  have cl : ∀ u, clear s2 u → clear s u := fun u h j hj w => by
    have := h j (by rw [n]; exact hj) (by rw [f]; exact w)
    rw [yn] at this; split at this
    · cases this
    · exact this
  have dd : ∀ (a : Prop) u, dig a (clear s2 u) (s2.pc u) ≤ dig a (clear s u) (s.pc u) := fun a u => by
    by_cases e : u = i
    · subst e; rw [pi, pi2]; unfold dig; exact Nat.le_refl _
    · rw [pn u e]; exact dig_mono _ Iff.rfl (cl u)
  have a : Temporal.ordered 5 (above t s2) s.n ≤ Temporal.ordered 5 (above t s) s.n :=
    Temporal.ordered_le fun u _ => by
      unfold above; rw [z]; split
      · exact dd _ u
      · exact Nat.le_refl _
  have yt2 : s2.y t = true := by rw [yn]; split <;> first | rfl | exact yt
  obtain ⟨l1, l2, l3, l4⟩ := last_spec s.y t yt s.n ht
  obtain ⟨m1, m2, m3, m4⟩ := last_spec s2.y t yt2 s2.n (by rw [n]; exact ht)
  change last s < s.n at l1; change s.y (last s) = true at l2; change last s2 < s2.n at m1
  change ∀ q, q < s2.n → last s2 < q → s2.y q = false at m4
  have up : last s ≤ last s2 := by
    apply Classical.byContradiction; intro no
    have := m4 (last s) (by rw [n]; exact l1) (by omega)
    rw [yn] at this; split at this
    · cases this
    · rw [l2] at this; cases this
  by_cases e : last s2 = last s
  · have b : Temporal.ordered 5 (under t s2) s.n ≤ Temporal.ordered 5 (under t s) s.n :=
      Temporal.ordered_le fun u _ => by
        unfold under; rw [z, e]; split
        · exact dd _ u
        · exact Nat.le_refl _
    have c : Temporal.total (away s2) s.n < Temporal.total (away s) s.n := by
      refine Temporal.sum_falls (Nat.le_of_lt hi) (fun u _ => ?_) ?_
      · unfold away; rw [yn]; by_cases q : u = i
        · rw [if_pos q, if_pos rfl]; exact Nat.zero_le _
        · rw [if_neg q]; exact Nat.le_refl _
      · unfold away; rw [yn, if_pos rfl, if_pos rfl, yi, if_neg (by decide)]; exact Nat.zero_lt_one
    simp only [down, rank]; rw [n, e]; omega
  · simp only [down, rank]; rw [n] at m1 ⊢; omega

theorem leave_down {s s2 : State} {t i : Nat} (hi : i < s.n) (ht : t < s.n) (yt : s.y t = true) (it : i ≠ t)
    (n : s2.n = s.n) (y : s2.y = s.y) (f : s2.f = s.f) (zn : ∀ u, s2.z u = if u = i then !s.z i else s.z u)
    (pi : s.pc i = .critical) (pi2 : s2.pc i = .hiding) (pn : ∀ u, u ≠ i → s2.pc u = s.pc u) :
    down (rank t s2) (rank t s) := by
  have la : last s2 = last s := by unfold last; rw [n, y]
  have cl : ∀ u, clear s2 u ↔ clear s u := fun u => by unfold clear; rw [n, y, f]
  have zt : s2.z t = s.z t := by rw [zn, if_neg (Ne.symm it)]
  obtain ⟨_, _, l3, _⟩ := last_spec s.y t yt s.n ht
  change t ≤ last s at l3
  have zi : s2.z i = !s.z i := by rw [zn, if_pos rfl]
  have ab : ∀ u, u ≠ i → above t s2 u ≤ above t s u := fun u e => by
    unfold above; rw [zn u, if_neg e, zt, pn u e]; split
    · exact dig_mono _ Iff.rfl (cl u).1
    · exact Nat.le_refl _
  rcases Nat.lt_or_gt_of_ne it with l | l
  · have a : Temporal.ordered 5 (above t s2) s.n ≤ Temporal.ordered 5 (above t s) s.n :=
      Temporal.ordered_le fun u _ => by
        by_cases e : u = i
        · subst e; unfold above; rw [if_neg (by omega)]; exact Nat.zero_le _
        · exact ab u e
    have li : ¬ last s = i := by omega
    have zl : s2.z (last s) = s.z (last s) := by rw [zn, if_neg li]
    have b : Temporal.ordered 5 (under t s2) s.n < Temporal.ordered 5 (under t s) s.n := by
      refine Temporal.ordered_falls (i := i) ?_ (fun u hu => ?_) (under_small t s2) hi
      · unfold under; rw [if_pos l, if_pos l, la, zl, zi, pi, pi2]; unfold dig
        cases s.z i <;> cases s.z (last s) <;> simp
      · have e : u ≠ i := by omega
        unfold under; rw [zn u, if_neg e, la, zl, pn u e]; split
        · exact dig_mono _ Iff.rfl (cl u).1
        · exact Nat.le_refl _
    simp only [down, rank]; rw [n, la]; omega
  · have b : Temporal.ordered 5 (above t s2) s.n < Temporal.ordered 5 (above t s) s.n := by
      refine Temporal.ordered_falls (i := i) ?_ (fun u hu => ab u (by omega)) (above_small t s2) hi
      unfold above; rw [if_pos l, if_pos l, zt, zi, pi, pi2]; unfold dig
      cases s.z i <;> cases s.z t <;> simp
    simp only [down, rank]; rw [n]; exact .inl b

theorem close_down {s s2 : State} {t i : Nat} (hi : i < s.n) (ht : t < s.n) (yt : s.y t = true) (it : i ≠ t)
    (n : s2.n = s.n) (z : s2.z = s.z) (f : s2.f = s.f) (yn : ∀ u, s2.y u = if u = i then false else s.y u)
    (pi : s.pc i = .closing) (pi2 : s2.pc i = .idle) (pn : ∀ u, u ≠ i → s2.pc u = s.pc u) :
    down (rank t s2) (rank t s) := by
  have yt2 : s2.y t = true := by rw [yn, if_neg (Ne.symm it)]; exact yt
  have cl : ∀ u, (within (s.f u) u i → within (s.f u) u t) → clear s2 u → clear s u := fun u far h j hj w => by
    by_cases e : j = i
    · subst e
      have := h t (by rw [n]; exact ht) (by rw [f]; exact far w)
      rw [yt2] at this; cases this
    · have := h j (by rw [n]; exact hj) (by rw [f]; exact w)
      rw [yn, if_neg e] at this; exact this
  rcases Nat.lt_or_gt_of_ne it with l | l
  · have a : Temporal.ordered 5 (above t s2) s.n ≤ Temporal.ordered 5 (above t s) s.n :=
      Temporal.ordered_le fun u _ => by
        unfold above; rw [z]; split
        · rename_i tu
          rw [pn u (by omega)]
          exact dig_mono _ Iff.rfl (cl u (by unfold within; split <;> omega))
        · exact Nat.le_refl _
    obtain ⟨l1, l2, l3, l4⟩ := last_spec s.y t yt s.n ht
    obtain ⟨m1, m2, m3, m4⟩ := last_spec s2.y t yt2 s2.n (by rw [n]; exact ht)
    change last s < s.n at l1; change s.y (last s) = true at l2; change last s2 < s2.n at m1
    change s2.y (last s2) = true at m2; change t ≤ last s at l3; change t ≤ last s2 at m3
    change ∀ q, q < s2.n → last s2 < q → s2.y q = false at m4
    change ∀ q, q < s.n → last s < q → s.y q = false at l4
    have la : last s2 = last s := by
      rcases Nat.lt_trichotomy (last s2) (last s) with q | q | q
      · have li : ¬ last s = i := by omega
        have := m4 (last s) (by rw [n]; exact l1) q
        rw [yn, if_neg li, l2] at this; cases this
      · exact q
      · have li : ¬ last s2 = i := by omega
        have := l4 (last s2) (by rw [← n]; exact m1) q
        rw [yn, if_neg li, this] at m2; cases m2
    have b : Temporal.ordered 5 (under t s2) s.n < Temporal.ordered 5 (under t s) s.n := by
      refine Temporal.ordered_falls (i := i) ?_ (fun u hu => ?_) (under_small t s2) hi
      · unfold under; rw [if_pos l, if_pos l, la, z, pi, pi2]; unfold dig; dsimp only; split <;> omega
      · unfold under; rw [z, la, pn u (by omega)]; split
        · exact dig_mono _ Iff.rfl (cl u (by unfold within; split <;> omega))
        · exact Nat.le_refl _
    simp only [down, rank]; rw [n, la]; omega
  · have b : Temporal.ordered 5 (above t s2) s.n < Temporal.ordered 5 (above t s) s.n := by
      refine Temporal.ordered_falls (i := i) ?_ (fun u hu => ?_) (above_small t s2) hi
      · unfold above; rw [if_pos l, if_pos l, z, pi, pi2]; unfold dig; dsimp only; split <;> omega
      · unfold above; rw [z]; split
        · rw [pn u (by omega)]
          exact dig_mono _ Iff.rfl (cl u (by unfold within; split <;> omega))
        · exact Nat.le_refl _
    simp only [down, rank]; rw [n]; exact .inl b

def inv (n : Nat) (s : State) : Prop := s.n = n ∧ below s ∧ parts s ∧ bits s

theorem ask_below (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : below s2 := by
  have g : i < s.n ∧ s.pc i = .idle := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem ask_parts (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : parts s2 := by
  have g : i < s.n ∧ s.pc i = .idle := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem ask_bits (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : bits s2 := by
  have g : i < s.n ∧ s.pc i = .idle := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem raise_below (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.raise i)) (ne : s2 ≠ s) : below s2 := by
  have g : i < s.n ∧ s.pc i = .raising := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem raise_parts (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.raise i)) (ne : s2 ≠ s) : parts s2 := by
  have g : i < s.n ∧ s.pc i = .raising := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem raise_bits (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.raise i)) (ne : s2 ≠ s) : bits s2 := by
  have g : i < s.n ∧ s.pc i = .raising := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem read_below (s s2 : State) (i f : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.read i f)) (ne : s2 ≠ s) : below s2 := by
  have g : i < s.n ∧ s.pc i = .reading ∧ first s f := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem read_parts (s s2 : State) (i f : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.read i f)) (ne : s2 ≠ s) : parts s2 := by
  have g : i < s.n ∧ s.pc i = .reading ∧ first s f := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem read_bits (s s2 : State) (i f : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.read i f)) (ne : s2 ≠ s) : bits s2 := by
  have g : i < s.n ∧ s.pc i = .reading ∧ first s f := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem hide_below (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.hide i)) (ne : s2 ≠ s) : below s2 := by
  have g : i < s.n ∧ s.pc i = .scanning ∧ (∃ j, j < s.n ∧ within (s.f i) i j ∧ s.y j = true) := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem hide_parts (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.hide i)) (ne : s2 ≠ s) : parts s2 := by
  have g : i < s.n ∧ s.pc i = .scanning ∧ (∃ j, j < s.n ∧ within (s.f i) i j ∧ s.y j = true) := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem hide_bits (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.hide i)) (ne : s2 ≠ s) : bits s2 := by
  have g : i < s.n ∧ s.pc i = .scanning ∧ (∃ j, j < s.n ∧ within (s.f i) i j ∧ s.y j = true) := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem low_below (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.low i)) (ne : s2 ≠ s) : below s2 := by
  have g : i < s.n ∧ s.pc i = .scanning ∧ (∀ j, j < s.n → within (s.f i) i j → s.y j = false) ∧ s.x i = false := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  have g3 := g.2.2.2
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem low_parts (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.low i)) (ne : s2 ≠ s) : parts s2 := by
  have g : i < s.n ∧ s.pc i = .scanning ∧ (∀ j, j < s.n → within (s.f i) i j → s.y j = false) ∧ s.x i = false := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  have g3 := g.2.2.2
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem low_bits (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.low i)) (ne : s2 ≠ s) : bits s2 := by
  have g : i < s.n ∧ s.pc i = .scanning ∧ (∀ j, j < s.n → within (s.f i) i j → s.y j = false) ∧ s.x i = false := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  have g3 := g.2.2.2
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem high_below (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.high i)) (ne : s2 ≠ s) : below s2 := by
  have g : i < s.n ∧ s.pc i = .scanning ∧ (∀ j, j < s.n → within (s.f i) i j → s.y j = false) ∧ s.x i = true := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  have g3 := g.2.2.2
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem high_parts (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.high i)) (ne : s2 ≠ s) : parts s2 := by
  have g : i < s.n ∧ s.pc i = .scanning ∧ (∀ j, j < s.n → within (s.f i) i j → s.y j = false) ∧ s.x i = true := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  have g3 := g.2.2.2
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem high_bits (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.high i)) (ne : s2 ≠ s) : bits s2 := by
  have g : i < s.n ∧ s.pc i = .scanning ∧ (∀ j, j < s.n → within (s.f i) i j → s.y j = false) ∧ s.x i = true := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  have g3 := g.2.2.2
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem retry_below (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.retry i)) (ne : s2 ≠ s) : below s2 := by
  have g : i < s.n ∧ s.pc i = .checking ∧ (∃ j, j < s.n ∧ j ≠ i ∧ ¬ within (s.f i) i j ∧ s.x j = true) := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem retry_parts (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.retry i)) (ne : s2 ≠ s) : parts s2 := by
  have g : i < s.n ∧ s.pc i = .checking ∧ (∃ j, j < s.n ∧ j ≠ i ∧ ¬ within (s.f i) i j ∧ s.x j = true) := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem retry_bits (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.retry i)) (ne : s2 ≠ s) : bits s2 := by
  have g : i < s.n ∧ s.pc i = .checking ∧ (∃ j, j < s.n ∧ j ≠ i ∧ ¬ within (s.f i) i j ∧ s.x j = true) := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem enter_below (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : below s2 := by
  have g : i < s.n ∧ s.pc i = .checking ∧ (∀ j, j < s.n → j ≠ i → ¬ within (s.f i) i j → s.x j = false) := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem enter_parts (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : parts s2 := by
  have g : i < s.n ∧ s.pc i = .checking ∧ (∀ j, j < s.n → j ≠ i → ¬ within (s.f i) i j → s.x j = false) := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem enter_bits (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : bits s2 := by
  have g : i < s.n ∧ s.pc i = .checking ∧ (∀ j, j < s.n → j ≠ i → ¬ within (s.f i) i j → s.x j = false) := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2.1
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem leave_below (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : below s2 := by
  have g : i < s.n ∧ s.pc i = .critical := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem leave_parts (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : parts s2 := by
  have g : i < s.n ∧ s.pc i = .critical := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem leave_bits (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : bits s2 := by
  have g : i < s.n ∧ s.pc i = .critical := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem lower_below (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.lower i)) (ne : s2 ≠ s) : below s2 := by
  have g : i < s.n ∧ s.pc i = .hiding := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem lower_parts (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.lower i)) (ne : s2 ≠ s) : parts s2 := by
  have g : i < s.n ∧ s.pc i = .hiding := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem lower_bits (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.lower i)) (ne : s2 ≠ s) : bits s2 := by
  have g : i < s.n ∧ s.pc i = .hiding := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem close_below (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.close i)) (ne : s2 ≠ s) : below s2 := by
  have g : i < s.n ∧ s.pc i = .closing := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem close_parts (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.close i)) (ne : s2 ≠ s) : parts s2 := by
  have g : i < s.n ∧ s.pc i = .closing := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem close_bits (s s2 : State) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.close i)) (ne : s2 ≠ s) : bits s2 := by
  have g : i < s.n ∧ s.pc i = .closing := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have f0 := fun u => congrFun (congrArg State.pc hs) u
  have f1 := fun u => congrFun (congrArg State.x hs) u
  have f2 := fun u => congrFun (congrArg State.y hs) u
  have n0 := congrArg State.n hs
  have g1 := g.1
  have g2 := g.2
  skip
  clear g hs ne
  dsimp only at *
  simp only [below, parts, bits] at *
  grind (splits := 20)

theorem ask_moved (s s2 : State) (t : Nat) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.ask i)) (ht : t < s.n)
    (hp : (s.pc t = .raising ∨ s.pc t = .reading ∨ s.pc t = .scanning ∨ s.pc t = .checking)) (ne : s2 ≠ s) : down (rank t s2) (rank t s) := by
  have g : i < s.n ∧ s.pc i = .idle := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have yt : s.y t = true := by
    cases e : s.y t with
    | true => rfl
    | false => have := (h1 t).1 e; rw [this] at hp; simp at hp
  have p1 := g.2
  have p2 : s2.pc i = .raising := by rw [hs]; simp
  have pn : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have n : s2.n = s.n := by rw [hs]
  exact ask_down g.1 ht yt ((h1 i).2 p1) n (by rw [hs]) (by rw [hs]) (fun u => by rw [hs]) p1 p2 pn

theorem raise_moved (s s2 : State) (t : Nat) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.raise i)) (ht : t < s.n)
    (hp : (s.pc t = .raising ∨ s.pc t = .reading ∨ s.pc t = .scanning ∨ s.pc t = .checking)) (ne : s2 ≠ s) : down (rank t s2) (rank t s) ∨
      rank t s2 = rank t s ∧ (∀ u, helper s u → helper s2 u) ∧ ¬ helper s i := by
  have g : i < s.n ∧ s.pc i = .raising := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have yt : s.y t = true := by
    cases e : s.y t with
    | true => rfl
    | false => have := (h1 t).1 e; rw [this] at hp; simp at hp
  have p1 := g.2
  have p2 : s2.pc i = .reading := by rw [hs]; simp
  have pn : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have n : s2.n = s.n := by rw [hs]
  have y : s2.y = s.y := by rw [hs]
  have z : s2.z = s.z := by rw [hs]
  have x2 : s2.x i = true := by rw [hs]; simp
  have f2 : s2.f i = s.f i := by rw [hs]
  have la : last s2 = last s := by unfold last; rw [n, y]
  have cs : clear s2 i ↔ ∀ j, j < s.n → within (s.f i) i j → s.y j = false := by unfold clear; rw [n, y, f2]
  have d : ∀ a : Prop, dig a (clear s2 i) (s2.pc i) ≤ dig a (clear s i) (s.pc i) := fun a => by
    rw [p1, p2]; by_cases k : a <;> simp [dig, k]
  have d1 : above t s2 i ≤ above t s i := by
    unfold above; rw [z]; split
    · exact d _
    · exact Nat.le_refl _
  have d3 : under t s2 i ≤ under t s i := by
    unfold under; rw [z, la]; split
    · exact d _
    · exact Nat.le_refl _
  exact quiet g.1 ht n y z (fun u hu => ⟨pn u hu, by rw [hs]; simp [hu], by rw [hs]⟩) d1 d3
    (fun _ => .inl (by simp [val, p1, p2, x2]))
    (fun _ _ => by simp [own, p1, p2, x2])

theorem read_moved (s s2 : State) (t : Nat) (i f : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.read i f)) (ht : t < s.n)
    (hp : (s.pc t = .raising ∨ s.pc t = .reading ∨ s.pc t = .scanning ∨ s.pc t = .checking)) (ne : s2 ≠ s) : down (rank t s2) (rank t s) ∨
      rank t s2 = rank t s ∧ (∀ u, helper s u → helper s2 u) ∧ ¬ helper s i := by
  have g : i < s.n ∧ s.pc i = .reading ∧ first s f := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have yt : s.y t = true := by
    cases e : s.y t with
    | true => rfl
    | false => have := (h1 t).1 e; rw [this] at hp; simp at hp
  have p1 := g.2.1
  have p2 : s2.pc i = .scanning := by rw [hs]; simp
  have pn : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have n : s2.n = s.n := by rw [hs]
  have y : s2.y = s.y := by rw [hs]
  have z : s2.z = s.z := by rw [hs]
  have x2 : s2.x i = s.x i := by rw [hs]
  have f2 : s2.f i = f := by rw [hs]; simp
  have la : last s2 = last s := by unfold last; rw [n, y]
  have cs : clear s2 i ↔ ∀ j, j < s.n → within (f) i j → s.y j = false := by unfold clear; rw [n, y, f2]
  have sf := star_of_first s f g.2.2
  have shut : f ≠ i → ¬ clear s2 i := fun ne h => by
    have := cs.1 h f sf.1 (by unfold within; split <;> omega)
    rw [sf.2.1] at this; cases this
  have d1 : above t s2 i ≤ above t s i := by
    unfold above; rw [z, p1, p2]
    by_cases l : t < i
    · rw [if_pos l, if_pos l]
      by_cases a : s.z i ≠ s.z t
      · simp [dig, a]
      · have a : s.z i = s.z t := by simpa using a
        have := shut fun e => sf.2.2.2 t (by omega) yt (by rw [← a, ← e]; exact sf.2.2.1)
        simp [dig, a, this]
    · rw [if_neg l, if_neg l]; exact Nat.le_refl _
  have d3 : under t s2 i ≤ under t s i := by
    unfold under; rw [z, la, p1, p2]
    by_cases l : i < t
    · rw [if_pos l, if_pos l]
      by_cases a : s.z i = s.z (last s)
      · simp [dig, a]
      · have := shut fun e => a (by rw [← e]; exact sf.2.2.1)
        simp [dig, a, this]
    · rw [if_neg l, if_neg l]; exact Nat.le_refl _
  exact quiet g.1 ht n y z (fun u hu => ⟨pn u hu, by rw [hs], by rw [hs]; simp [hu]⟩) d1 d3
    (fun q => by
      have := shut fun e => q (e ▸ sf)
      simp only [val, p1, p2, x2, this, if_false]
      split <;> omega)
    (fun q _ => by
      have e : f = i := star_one sf q
      simp only [own, p1, p2, x2, f2, e, if_true]
      cases s.x i <;> simp)

theorem hide_moved (s s2 : State) (t : Nat) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.hide i)) (ht : t < s.n)
    (hp : (s.pc t = .raising ∨ s.pc t = .reading ∨ s.pc t = .scanning ∨ s.pc t = .checking)) (ne : s2 ≠ s) : down (rank t s2) (rank t s) ∨
      rank t s2 = rank t s ∧ (∀ u, helper s u → helper s2 u) ∧ ¬ helper s i := by
  have g : i < s.n ∧ s.pc i = .scanning ∧ (∃ j, j < s.n ∧ within (s.f i) i j ∧ s.y j = true) := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have yt : s.y t = true := by
    cases e : s.y t with
    | true => rfl
    | false => have := (h1 t).1 e; rw [this] at hp; simp at hp
  have p1 := g.2.1
  have p2 : s2.pc i = .reading := by rw [hs]; simp
  have pn : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have n : s2.n = s.n := by rw [hs]
  have y : s2.y = s.y := by rw [hs]
  have z : s2.z = s.z := by rw [hs]
  have x2 : s2.x i = false := by rw [hs]; simp
  have f2 : s2.f i = s.f i := by rw [hs]
  have la : last s2 = last s := by unfold last; rw [n, y]
  have cs : clear s2 i ↔ ∀ j, j < s.n → within (s.f i) i j → s.y j = false := by unfold clear; rw [n, y, f2]
  have d : ∀ a : Prop, dig a (clear s2 i) (s2.pc i) ≤ dig a (clear s i) (s.pc i) := fun a => by
    rw [p1, p2]; by_cases k : a <;> simp [dig, k]
  have d1 : above t s2 i ≤ above t s i := by
    unfold above; rw [z]; split
    · exact d _
    · exact Nat.le_refl _
  have d3 : under t s2 i ≤ under t s i := by
    unfold under; rw [z, la]; split
    · exact d _
    · exact Nat.le_refl _
  exact quiet g.1 ht n y z (fun u hu => ⟨pn u hu, by rw [hs]; simp [hu], by rw [hs]⟩) d1 d3
    (fun q => by
      have k : ¬ clear s i := fun h => by
        obtain ⟨j, hj, w, yj⟩ := g.2.2
        have := h j hj w; rw [yj] at this; cases this
      simp only [val, p1, p2, x2, k, if_false]
      cases s.x i <;> simp)
    (fun q _ => by
      have e : s.f i ≠ i := fun e => by
        obtain ⟨j, hj, w, yj⟩ := g.2.2
        rw [e] at w; unfold within at w; rw [if_pos (Nat.le_refl _)] at w; omega
      simp [own, p1, p2, x2, e])

theorem low_moved (s s2 : State) (t : Nat) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.low i)) (ht : t < s.n)
    (hp : (s.pc t = .raising ∨ s.pc t = .reading ∨ s.pc t = .scanning ∨ s.pc t = .checking)) (ne : s2 ≠ s) : down (rank t s2) (rank t s) ∨
      rank t s2 = rank t s ∧ (∀ u, helper s u → helper s2 u) ∧ ¬ helper s i := by
  have g : i < s.n ∧ s.pc i = .scanning ∧ (∀ j, j < s.n → within (s.f i) i j → s.y j = false) ∧ s.x i = false := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have yt : s.y t = true := by
    cases e : s.y t with
    | true => rfl
    | false => have := (h1 t).1 e; rw [this] at hp; simp at hp
  have p1 := g.2.1
  have p2 : s2.pc i = .raising := by rw [hs]; simp
  have pn : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have n : s2.n = s.n := by rw [hs]
  have y : s2.y = s.y := by rw [hs]
  have z : s2.z = s.z := by rw [hs]
  have x2 : s2.x i = s.x i := by rw [hs]
  have f2 : s2.f i = s.f i := by rw [hs]
  have la : last s2 = last s := by unfold last; rw [n, y]
  have cs : clear s2 i ↔ ∀ j, j < s.n → within (s.f i) i j → s.y j = false := by unfold clear; rw [n, y, f2]
  have free : clear s i := g.2.2.1
  have d : ∀ a : Prop, dig a (clear s2 i) (s2.pc i) ≤ dig a (clear s i) (s.pc i) := fun a => by
    rw [p1, p2]; by_cases k : a <;> simp [dig, k, free]
  have d1 : above t s2 i ≤ above t s i := by
    unfold above; rw [z]; split
    · exact d _
    · exact Nat.le_refl _
  have d3 : under t s2 i ≤ under t s i := by
    unfold under; rw [z, la]; split
    · exact d _
    · exact Nat.le_refl _
  exact quiet g.1 ht n y z (fun u hu => ⟨pn u hu, by rw [hs], by rw [hs]⟩) d1 d3
    (fun _ => .inl (by simp [val, p1, p2, free]))
    (fun _ _ => by simp only [own, p1, p2]; (repeat' split) <;> first | omega | simp_all)

theorem high_moved (s s2 : State) (t : Nat) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.high i)) (ht : t < s.n)
    (hp : (s.pc t = .raising ∨ s.pc t = .reading ∨ s.pc t = .scanning ∨ s.pc t = .checking)) (ne : s2 ≠ s) : down (rank t s2) (rank t s) ∨
      rank t s2 = rank t s ∧ (∀ u, helper s u → helper s2 u) ∧ ¬ helper s i := by
  have g : i < s.n ∧ s.pc i = .scanning ∧ (∀ j, j < s.n → within (s.f i) i j → s.y j = false) ∧ s.x i = true := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have yt : s.y t = true := by
    cases e : s.y t with
    | true => rfl
    | false => have := (h1 t).1 e; rw [this] at hp; simp at hp
  have p1 := g.2.1
  have p2 : s2.pc i = .checking := by rw [hs]; simp
  have pn : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have n : s2.n = s.n := by rw [hs]
  have y : s2.y = s.y := by rw [hs]
  have z : s2.z = s.z := by rw [hs]
  have x2 : s2.x i = s.x i := by rw [hs]
  have f2 : s2.f i = s.f i := by rw [hs]
  have la : last s2 = last s := by unfold last; rw [n, y]
  have cs : clear s2 i ↔ ∀ j, j < s.n → within (s.f i) i j → s.y j = false := by unfold clear; rw [n, y, f2]
  have free : clear s i := g.2.2.1
  have d : ∀ a : Prop, dig a (clear s2 i) (s2.pc i) ≤ dig a (clear s i) (s.pc i) := fun a => by
    rw [p1, p2]; by_cases k : a <;> simp [dig, k, free]
  have d1 : above t s2 i ≤ above t s i := by
    unfold above; rw [z]; split
    · exact d _
    · exact Nat.le_refl _
  have d3 : under t s2 i ≤ under t s i := by
    unfold under; rw [z, la]; split
    · exact d _
    · exact Nat.le_refl _
  exact quiet g.1 ht n y z (fun u hu => ⟨pn u hu, by rw [hs], by rw [hs]⟩) d1 d3
    (fun _ => .inl (by simp [val, p1, p2, free]))
    (fun _ _ => by simp only [own, p1, p2]; (repeat' split) <;> omega)

theorem retry_moved (s s2 : State) (t : Nat) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.retry i)) (ht : t < s.n)
    (hp : (s.pc t = .raising ∨ s.pc t = .reading ∨ s.pc t = .scanning ∨ s.pc t = .checking)) (ne : s2 ≠ s) : down (rank t s2) (rank t s) ∨
      rank t s2 = rank t s ∧ (∀ u, helper s u → helper s2 u) ∧ ¬ helper s i := by
  have g : i < s.n ∧ s.pc i = .checking ∧ (∃ j, j < s.n ∧ j ≠ i ∧ ¬ within (s.f i) i j ∧ s.x j = true) := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have yt : s.y t = true := by
    cases e : s.y t with
    | true => rfl
    | false => have := (h1 t).1 e; rw [this] at hp; simp at hp
  have p1 := g.2.1
  have p2 : s2.pc i = .reading := by rw [hs]; simp
  have pn : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have n : s2.n = s.n := by rw [hs]
  have y : s2.y = s.y := by rw [hs]
  have z : s2.z = s.z := by rw [hs]
  have x2 : s2.x i = s.x i := by rw [hs]
  have f2 : s2.f i = s.f i := by rw [hs]
  have la : last s2 = last s := by unfold last; rw [n, y]
  have cs : clear s2 i ↔ ∀ j, j < s.n → within (s.f i) i j → s.y j = false := by unfold clear; rw [n, y, f2]
  have d : ∀ a : Prop, dig a (clear s2 i) (s2.pc i) ≤ dig a (clear s i) (s.pc i) := fun a => by
    rw [p1, p2]; by_cases k : a <;> simp [dig, k]
  have d1 : above t s2 i ≤ above t s i := by
    unfold above; rw [z]; split
    · exact d _
    · exact Nat.le_refl _
  have d3 : under t s2 i ≤ under t s i := by
    unfold under; rw [z, la]; split
    · exact d _
    · exact Nat.le_refl _
  exact quiet g.1 ht n y z (fun u hu => ⟨pn u hu, by rw [hs], by rw [hs]⟩) d1 d3
    (fun _ => .inl (by simp only [val, p1, p2]; split <;> omega))
    (fun q k => by
      exfalso
      obtain ⟨j, hj, ji, _, xj⟩ := g.2.2
      have zero : others s j = 0 := Classical.byContradiction fun x => k ⟨j, hj, Nat.pos_of_ne_zero x⟩
      unfold others at zero; rw [if_neg fun x => ji (star_one x q)] at zero
      have b1 := h2.1 j
      unfold val at zero
      cases c : s.pc j <;> simp only [c] at zero b1 <;> simp [xj] at zero b1
      split at zero <;> omega)

theorem enter_moved (s s2 : State) (t : Nat) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.enter i)) (ht : t < s.n)
    (hp : (s.pc t = .raising ∨ s.pc t = .reading ∨ s.pc t = .scanning ∨ s.pc t = .checking)) (ne : s2 ≠ s) : down (rank t s2) (rank t s) ∨
      rank t s2 = rank t s ∧ (∀ u, helper s u → helper s2 u) ∧ ¬ helper s i := by
  have g : i < s.n ∧ s.pc i = .checking ∧ (∀ j, j < s.n → j ≠ i → ¬ within (s.f i) i j → s.x j = false) := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have yt : s.y t = true := by
    cases e : s.y t with
    | true => rfl
    | false => have := (h1 t).1 e; rw [this] at hp; simp at hp
  have p1 := g.2.1
  have p2 : s2.pc i = .critical := by rw [hs]; simp
  have pn : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have n : s2.n = s.n := by rw [hs]
  have y : s2.y = s.y := by rw [hs]
  have z : s2.z = s.z := by rw [hs]
  have x2 : s2.x i = s.x i := by rw [hs]
  have f2 : s2.f i = s.f i := by rw [hs]
  have la : last s2 = last s := by unfold last; rw [n, y]
  have cs : clear s2 i ↔ ∀ j, j < s.n → within (s.f i) i j → s.y j = false := by unfold clear; rw [n, y, f2]
  have d : ∀ a : Prop, dig a (clear s2 i) (s2.pc i) ≤ dig a (clear s i) (s.pc i) := fun a => by
    rw [p1, p2]; by_cases k : a <;> simp [dig, k]
  have d1 : above t s2 i ≤ above t s i := by
    unfold above; rw [z]; split
    · exact d _
    · exact Nat.le_refl _
  have d3 : under t s2 i ≤ under t s i := by
    unfold under; rw [z, la]; split
    · exact d _
    · exact Nat.le_refl _
  exact quiet g.1 ht n y z (fun u hu => ⟨pn u hu, by rw [hs], by rw [hs]⟩) d1 d3
    (fun _ => .inl (by simp [val, p1, p2]))
    (fun _ _ => by simp [own, p1, p2])

theorem leave_moved (s s2 : State) (t : Nat) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.leave i)) (ht : t < s.n)
    (hp : (s.pc t = .raising ∨ s.pc t = .reading ∨ s.pc t = .scanning ∨ s.pc t = .checking)) (ne : s2 ≠ s) : down (rank t s2) (rank t s) := by
  have g : i < s.n ∧ s.pc i = .critical := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have yt : s.y t = true := by
    cases e : s.y t with
    | true => rfl
    | false => have := (h1 t).1 e; rw [this] at hp; simp at hp
  have p1 := g.2
  have p2 : s2.pc i = .hiding := by rw [hs]; simp
  have pn : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have n : s2.n = s.n := by rw [hs]
  have it : i ≠ t := fun e => by rw [← e, p1] at hp; simp at hp
  exact leave_down g.1 ht yt it n (by rw [hs]) (by rw [hs]) (fun u => by rw [hs]) p1 p2 pn

theorem lower_moved (s s2 : State) (t : Nat) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.lower i)) (ht : t < s.n)
    (hp : (s.pc t = .raising ∨ s.pc t = .reading ∨ s.pc t = .scanning ∨ s.pc t = .checking)) (ne : s2 ≠ s) : down (rank t s2) (rank t s) ∨
      rank t s2 = rank t s ∧ (∀ u, helper s u → helper s2 u) ∧ ¬ helper s i := by
  have g : i < s.n ∧ s.pc i = .hiding := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have yt : s.y t = true := by
    cases e : s.y t with
    | true => rfl
    | false => have := (h1 t).1 e; rw [this] at hp; simp at hp
  have p1 := g.2
  have p2 : s2.pc i = .closing := by rw [hs]; simp
  have pn : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have n : s2.n = s.n := by rw [hs]
  have y : s2.y = s.y := by rw [hs]
  have z : s2.z = s.z := by rw [hs]
  have x2 : s2.x i = false := by rw [hs]; simp
  have f2 : s2.f i = s.f i := by rw [hs]
  have la : last s2 = last s := by unfold last; rw [n, y]
  have cs : clear s2 i ↔ ∀ j, j < s.n → within (s.f i) i j → s.y j = false := by unfold clear; rw [n, y, f2]
  have d : ∀ a : Prop, dig a (clear s2 i) (s2.pc i) ≤ dig a (clear s i) (s.pc i) := fun a => by
    rw [p1, p2]; by_cases k : a <;> simp [dig, k]
  have d1 : above t s2 i ≤ above t s i := by
    unfold above; rw [z]; split
    · exact d _
    · exact Nat.le_refl _
  have d3 : under t s2 i ≤ under t s i := by
    unfold under; rw [z, la]; split
    · exact d _
    · exact Nat.le_refl _
  exact quiet g.1 ht n y z (fun u hu => ⟨pn u hu, by rw [hs]; simp [hu], by rw [hs]⟩) d1 d3
    (fun _ => .inl (by simp [val, p1, p2]))
    (fun _ _ => by simp [own, p1, p2])

theorem close_moved (s s2 : State) (t : Nat) (i : Nat) (h0 : below s) (h1 : parts s) (h2 : bits s) (hs : s2 = step s (.close i)) (ht : t < s.n)
    (hp : (s.pc t = .raising ∨ s.pc t = .reading ∨ s.pc t = .scanning ∨ s.pc t = .checking)) (ne : s2 ≠ s) : down (rank t s2) (rank t s) := by
  have g : i < s.n ∧ s.pc i = .closing := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have yt : s.y t = true := by
    cases e : s.y t with
    | true => rfl
    | false => have := (h1 t).1 e; rw [this] at hp; simp at hp
  have p1 := g.2
  have p2 : s2.pc i = .idle := by rw [hs]; simp
  have pn : ∀ u, u ≠ i → s2.pc u = s.pc u := fun u hu => by rw [hs]; simp [hu]
  have n : s2.n = s.n := by rw [hs]
  have it : i ≠ t := fun e => by rw [← e, p1] at hp; simp at hp
  exact close_down g.1 ht yt it n (by rw [hs]) (by rw [hs]) (fun u => by rw [hs]) p1 p2 pn

theorem inv_all {n : Nat} (hn : 0 < n) : Temporal.always (begun n) step (inv n) :=
  Temporal.always_of_inductive (by simp [inv, begun, below, parts, bits])
    (fun s a h => by
      by_cases ne : step s a = s
      · rw [ne]; exact h
      obtain ⟨hz, h0, h1, h2⟩ := h
      cases a with
      | start m => exact (ne (by simp only [step]; rw [if_neg (by omega)])).elim
      | ask i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, ask_below s _ i h0 h1 h2 rfl ne, ask_parts s _ i h0 h1 h2 rfl ne, ask_bits s _ i h0 h1 h2 rfl ne⟩
      | raise i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, raise_below s _ i h0 h1 h2 rfl ne, raise_parts s _ i h0 h1 h2 rfl ne, raise_bits s _ i h0 h1 h2 rfl ne⟩
      | read i f =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, read_below s _ i f h0 h1 h2 rfl ne, read_parts s _ i f h0 h1 h2 rfl ne, read_bits s _ i f h0 h1 h2 rfl ne⟩
      | hide i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, hide_below s _ i h0 h1 h2 rfl ne, hide_parts s _ i h0 h1 h2 rfl ne, hide_bits s _ i h0 h1 h2 rfl ne⟩
      | low i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, low_below s _ i h0 h1 h2 rfl ne, low_parts s _ i h0 h1 h2 rfl ne, low_bits s _ i h0 h1 h2 rfl ne⟩
      | high i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, high_below s _ i h0 h1 h2 rfl ne, high_parts s _ i h0 h1 h2 rfl ne, high_bits s _ i h0 h1 h2 rfl ne⟩
      | retry i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, retry_below s _ i h0 h1 h2 rfl ne, retry_parts s _ i h0 h1 h2 rfl ne, retry_bits s _ i h0 h1 h2 rfl ne⟩
      | enter i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, enter_below s _ i h0 h1 h2 rfl ne, enter_parts s _ i h0 h1 h2 rfl ne, enter_bits s _ i h0 h1 h2 rfl ne⟩
      | leave i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, leave_below s _ i h0 h1 h2 rfl ne, leave_parts s _ i h0 h1 h2 rfl ne, leave_bits s _ i h0 h1 h2 rfl ne⟩
      | lower i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, lower_below s _ i h0 h1 h2 rfl ne, lower_parts s _ i h0 h1 h2 rfl ne, lower_bits s _ i h0 h1 h2 rfl ne⟩
      | close i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, close_below s _ i h0 h1 h2 rfl ne, close_parts s _ i h0 h1 h2 rfl ne, close_bits s _ i h0 h1 h2 rfl ne⟩)

theorem idle_no (s : State) (u : Nat) (h1 : parts s) (c : s.pc u = .idle) : ¬ helper s u := by
  have y := (h1 u).2 c
  have no : ¬ star s u := fun h => by rw [h.2.1] at y; cases y
  rintro (⟨_, p⟩ | ⟨_, p⟩)
  · unfold others at p; rw [if_neg no] at p; simp [val, c] at p
  · exact no p

theorem lowered {n t : Nat} (ht : t < n) (s : State) (a : Action) (h : inv n s) (hp : (s.pc t = .raising ∨ s.pc t = .reading ∨ s.pc t = .scanning ∨ s.pc t = .checking))
    (ne : step s a ≠ s) : down (rank t (step s a)) (rank t s) ∨ rank t (step s a) = rank t s ∧
      (∀ u, helper s u → helper (step s a) u) ∧ ∀ u, moves u a → ¬ helper s u := by
  obtain ⟨hz, h0, h1, h2⟩ := h
  subst hz
  cases a with
  | start m => exact absurd (by simp only [step]; rw [if_neg (by omega)]) ne
  | ask i => exact .inl (ask_moved s _ t i h0 h1 h2 rfl ht hp ne)
  | raise i =>
    exact (raise_moved s _ t i h0 h1 h2 rfl ht hp ne).imp id fun ⟨x, y, z⟩ => ⟨x, y, fun u m => by
      have e : u = i := by simp [moves] at m; first | exact m.symm | exact m.1.symm
      rw [e]; exact z⟩
  | read i f =>
    exact (read_moved s _ t i f h0 h1 h2 rfl ht hp ne).imp id fun ⟨x, y, z⟩ => ⟨x, y, fun u m => by
      have e : u = i := by simp [moves] at m; first | exact m.symm | exact m.1.symm
      rw [e]; exact z⟩
  | hide i =>
    exact (hide_moved s _ t i h0 h1 h2 rfl ht hp ne).imp id fun ⟨x, y, z⟩ => ⟨x, y, fun u m => by
      have e : u = i := by simp [moves] at m; first | exact m.symm | exact m.1.symm
      rw [e]; exact z⟩
  | low i =>
    exact (low_moved s _ t i h0 h1 h2 rfl ht hp ne).imp id fun ⟨x, y, z⟩ => ⟨x, y, fun u m => by
      have e : u = i := by simp [moves] at m; first | exact m.symm | exact m.1.symm
      rw [e]; exact z⟩
  | high i =>
    exact (high_moved s _ t i h0 h1 h2 rfl ht hp ne).imp id fun ⟨x, y, z⟩ => ⟨x, y, fun u m => by
      have e : u = i := by simp [moves] at m; first | exact m.symm | exact m.1.symm
      rw [e]; exact z⟩
  | retry i =>
    exact (retry_moved s _ t i h0 h1 h2 rfl ht hp ne).imp id fun ⟨x, y, z⟩ => ⟨x, y, fun u m => by
      have e : u = i := by simp [moves] at m; first | exact m.symm | exact m.1.symm
      rw [e]; exact z⟩
  | enter i =>
    exact (enter_moved s _ t i h0 h1 h2 rfl ht hp ne).imp id fun ⟨x, y, z⟩ => ⟨x, y, fun u m => by
      have e : u = i := by simp [moves] at m; first | exact m.symm | exact m.1.symm
      rw [e]; exact z⟩
  | leave i => exact .inl (leave_moved s _ t i h0 h1 h2 rfl ht hp ne)
  | lower i =>
    exact (lower_moved s _ t i h0 h1 h2 rfl ht hp ne).imp id fun ⟨x, y, z⟩ => ⟨x, y, fun u m => by
      have e : u = i := by simp [moves] at m; first | exact m.symm | exact m.1.symm
      rw [e]; exact z⟩
  | close i => exact .inl (close_moved s _ t i h0 h1 h2 rfl ht hp ne)

theorem waits (s : State) (a : Action) (t : Nat) (hp : (s.pc t = .raising ∨ s.pc t = .reading ∨ s.pc t = .scanning ∨ s.pc t = .checking)) (hq : (step s a).pc t ≠ .critical) (hn : t < s.n) :
    ((step s a).pc t = .raising ∨ (step s a).pc t = .reading ∨ (step s a).pc t = .scanning ∨ (step s a).pc t = .checking) := by
  obtain ⟨s2, hs⟩ : ∃ s2, s2 = step s a := ⟨_, rfl⟩
  rw [← hs] at hq ⊢
  cases a
  case start m => simp only [step] at hs; rw [if_neg (by omega)] at hs; rw [hs]; exact hp
  all_goals
    simp only [step] at hs
    split at hs <;> (try rename_i g) <;> have f0 := congrFun (congrArg State.pc hs) t <;>
      (try have g2 := g.2) <;> clear hs <;> (try clear g) <;> (try dsimp only at f0) <;> grind

theorem helper_moves (s : State) (t u : Nat) (h0 : below s) (h1 : parts s) (ht : t < s.n) (yt : s.y t = true)
    (hu : helper s u) : Temporal.enabled step (moves u) s := by
  have wake : ∀ a, moves u a → (step s a).pc u ≠ s.pc u → Temporal.enabled step (moves u) s :=
    fun a m x => ⟨a, m, fun e => x (by rw [e])⟩
  have act : s.pc u ≠ .idle := fun c => idle_no s u h1 c hu
  have lt := h0 u act
  cases c : s.pc u with
  | idle => exact (act c).elim
  | raising => exact wake (.raise u) (by simp [moves]) (by simp [step, lt, c])
  | reading =>
    obtain ⟨f, hf⟩ := star_exists s t ht yt
    exact wake (.read u f) (by simp [moves]) (by simp only [step]; rw [if_pos ⟨lt, c, first_of_star s f hf⟩]; simp [c])
  | scanning =>
    by_cases k : clear s u
    · cases x : s.x u with
      | true => exact wake (.high u) (by simp [moves]) (by simp only [step]; rw [if_pos ⟨lt, c, k, x⟩]; simp [c])
      | false => exact wake (.low u) (by simp [moves]) (by simp only [step]; rw [if_pos ⟨lt, c, k, x⟩]; simp [c])
    · have k2 : ∃ j, j < s.n ∧ within (s.f u) u j ∧ s.y j = true := Classical.byContradiction fun no =>
        k fun j hj w => by
          cases y : s.y j with
          | false => rfl
          | true => exact (no ⟨j, hj, w, y⟩).elim
      exact wake (.hide u) (by simp [moves]) (by simp only [step]; rw [if_pos ⟨lt, c, k2⟩]; simp [c])
  | checking =>
    by_cases k : ∃ j, j < s.n ∧ j ≠ u ∧ ¬ within (s.f u) u j ∧ s.x j = true
    · exact wake (.retry u) (by simp [moves]) (by simp only [step]; rw [if_pos ⟨lt, c, k⟩]; simp [c])
    · have k2 : ∀ j, j < s.n → j ≠ u → ¬ within (s.f u) u j → s.x j = false := fun j hj ne w => by
        cases y : s.x j with
        | false => rfl
        | true => exact (k ⟨j, hj, ne, w, y⟩).elim
      exact wake (.enter u) (by simp [moves]) (by simp only [step]; rw [if_pos ⟨lt, c, k2⟩]; simp [c])
  | critical => exact wake (.leave u) (by simp [moves]) (by simp [step, lt, c])
  | «hiding» => exact wake (.lower u) (by simp [moves]) (by simp [step, lt, c])
  | closing => exact wake (.close u) (by simp [moves]) (by simp [step, lt, c])

theorem taking (s : State) (t : Nat) (h1 : parts s) (hp : (s.pc t = .raising ∨ s.pc t = .reading ∨ s.pc t = .scanning ∨ s.pc t = .checking)) : s.y t = true := by
  cases e : s.y t with
  | true => rfl
  | false => have := (h1 t).1 e; rw [this] at hp; simp at hp

theorem some_helper (s : State) (t : Nat) (h1 : parts s) (ht : t < s.n) (hp : (s.pc t = .raising ∨ s.pc t = .reading ∨ s.pc t = .scanning ∨ s.pc t = .checking)) : ∃ u, u < s.n ∧ helper s u := by
  by_cases k : crowd s
  · obtain ⟨w, hw, p⟩ := k; exact ⟨w, hw, .inl ⟨⟨w, hw, p⟩, p⟩⟩
  · obtain ⟨f, hf⟩ := star_exists s t ht (taking s t h1 hp); exact ⟨f, hf.1, .inr ⟨k, hf⟩⟩

theorem served.holds : served := by
  intro n t ht
  have facts := inv_all (Nat.zero_lt_of_lt ht)
  refine Temporal.leadsTo_of_wider (wider := fun s => (s.pc t = .raising ∨ s.pc t = .reading ∨ s.pc t = .scanning ∨ s.pc t = .checking)) (fun s _ hp => .inl hp) ?_
  exact Temporal.leadsTo_of_helper (inv := Temporal.Reachable (begun n) step) founded (fun u => moves u) (· < n)
    (fun run hr => hr)
    (by obtain ⟨run, h⟩ := @Temporal.strong_possible State Action ⟨.start 0⟩ (begun n) step (fun u => moves u)
        exact ⟨run, fun u _ => Temporal.weak_of_strong (h u)⟩)
    (fun _ r => r) (rank t) (fun s u => helper s u)
    (fun s h hp _ => by
      obtain ⟨hz, h0, h1, h2⟩ := facts _ h
      subst hz
      exact some_helper s t h1 ht hp)
    (fun s a h hp _ hq => ⟨waits s a t hp hq (by have := (facts _ h).1; omega),
      (Classical.em (step s a = s)).elim (fun e => .inr (by rw [e])) fun ne =>
        (lowered ht s a (facts _ h) hp ne).imp id fun x => x.1⟩)
    (fun s a u h hp _ hu hq => (Classical.em (step s a = s)).elim (fun e => .inr (by rw [e]; exact hu))
      fun ne => (lowered ht s a (facts _ h) hp ne).imp id fun x => x.2.1 u hu)
    (fun s u h hp _ hu => helper_moves s t u (facts _ h).2.1 (facts _ h).2.2.1
      (by have := (facts _ h).1; omega) (taking s t (facts _ h).2.2.1 hp) hu)
    (fun s a u h hp _ hu ha ne hq => (lowered ht s a (facts _ h) hp ne).elim id fun x => (x.2.2 u ha hu).elim)

end LamportThreeBit
