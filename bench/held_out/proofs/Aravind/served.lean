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

theorem least_by (P : Nat → Prop) (f : Nat → Nat) (n : Nat) :
    (∀ i, i < n → ¬ P i) ∨ ∃ i, i < n ∧ P i ∧ ∀ j, j < n → P j → f i ≤ f j := by
  induction n with
  | zero => grind
  | succ n ih =>
    by_cases p : P n
    · rcases ih with no | ⟨i, hi, pi, low⟩
      · right; refine ⟨n, ?_⟩; grind
      · by_cases le : f i ≤ f n
        · right; refine ⟨i, ?_⟩; grind
        · right; refine ⟨n, ?_⟩; grind
    · grind

theorem largest_of (f : Nat → Nat) {n : Nat} (hn : 0 < n) :
    ∃ i, i < n ∧ ∀ j, j < n → f j ≤ f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n = 0
    · refine ⟨0, ?_⟩; grind
    · obtain ⟨i, hi, high⟩ := ih (by omega)
      by_cases le : f n ≤ f i
      · refine ⟨i, ?_⟩; grind
      · refine ⟨n, ?_⟩; grind
theorem sum_few {f : Nat → Nat} {t : Nat} : ∀ {n : Nat}, t < n → (∀ u, u ≤ n → f u ≤ 1) → f t = 0 →
    f n = 0 → total f n < n := by
  intro n ht most ft fn
  have at_most : ∀ m, m ≤ n → total f m ≤ m + 1 := by
    intro m
    induction m with
    | zero => intro _; exact most 0 (by omega)
    | succ m ih => intro le; have := ih (by omega); have := most (m + 1) le; simp only [total]; omega
  have fewer : ∀ m, m ≤ n → t ≤ m → total f m ≤ m := by
    intro m
    induction m with
    | zero =>
      intro _ le
      have e : t = 0 := by omega
      subst e
      exact Nat.le_of_eq ft
    | succ m ih =>
      intro le low
      simp only [total]
      by_cases e : t = m + 1
      · have := at_most m (by omega); rw [← e, ft]; omega
      · have := ih (by omega) (by omega); have := most (m + 1) le; omega
  cases n with
  | zero => omega
  | succ n => have := fewer n (by omega) (by omega); simp only [total]; rw [fn]; omega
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

namespace Aravind

def below (s : State) : Prop := ∀ u, s.pc u ≠ .idle → u < s.n

def flags (s : State) : Prop := ∀ u, s.flag u = false ↔ s.pc u = .idle

def stages (s : State) : Prop :=
  ∀ u, ((s.pc u = .checking ∨ s.pc u = .critical ∨ s.pc u = .resetting ∨ s.pc u = .lowering) →
      s.stage u = true) ∧
    ((s.pc u = .idle ∨ s.pc u = .waiting ∨ s.pc u = .staging ∨ s.pc u = .closing) →
      s.stage u = false)

def alone_inside (s : State) : Prop :=
  ∀ u w, (s.pc u = .critical ∨ s.pc u = .resetting ∨ s.pc u = .lowering) →
    (s.pc w = .critical ∨ s.pc w = .resetting ∨ s.pc w = .lowering) → u = w

def distinct (s : State) : Prop := ∀ u w, u < s.n → w < s.n → s.date u = s.date w → u = w

def bounded (s : State) : Prop :=
  ∀ u, u < s.n → s.date u < 2 * s.n ∧ (2 * s.n ≤ s.date u + 1 → s.pc u = .resetting)

def rival (t : Thread) (s : State) (u : Thread) : Prop :=
  u < s.n ∧ u ≠ t ∧ (s.date u < s.date t ∨ s.pc u = .staging ∨ s.pc u = .checking ∨ s.pc u = .critical)

instance : Decidable (rival t s u) := by unfold rival; infer_instance

def rivals (t : Thread) (s : State) : Nat :=
  Temporal.total (fun u => if rival t s u then 1 else 0) s.n

def rest : Phase → Nat
  | .critical => 5
  | .resetting => 4
  | .lowering => 3
  | .closing => 2
  | .idle => 1
  | _ => 0

def asks (p : Phase) : Prop := rest p = 0

instance : Decidable (asks p) := by unfold asks; infer_instance

def first (s : State) (u : Thread) : Prop := ∀ j, j < s.n → asks (s.pc j) → s.date u ≤ s.date j

instance : Decidable (first s u) := by unfold first; infer_instance

def later : Phase → Nat
  | .staging => 4
  | .checking => 3
  | .entering => 2
  | .waiting => 1
  | _ => 0

def alone : Phase → Nat
  | .entering => 6
  | .waiting => 5
  | .staging => 4
  | .checking => 3
  | _ => 0

def late (s : State) (u : Thread) : Prop := asks (s.pc u) ∧ s.pc u ≠ .waiting ∧ ¬ first s u

instance : Decidable (late s u) := by unfold late; infer_instance

def crowded (s : State) : Prop := ∃ u, u < s.n ∧ (1 < rest (s.pc u) ∨ late s u)

instance : Decidable (crowded s) := by unfold crowded; infer_instance

def served.helper (_ : Thread) (s : State) (u : Thread) : Prop :=
  if crowded s then 1 < rest (s.pc u) ∨ late s u else asks (s.pc u) ∧ first s u

instance : Decidable (served.helper t s u) := by unfold served.helper; infer_instance

theorem few (s : State) (t : Nat) (ht : t < s.n) : rivals t s < s.n :=
  Temporal.sum_few ht (fun u _ => by (try dsimp only); split <;> omega) (by simp [rival]) (by simp [rival])

theorem reset_r (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.reset i)) (wrap : 2 * s.n ≤ s.date i + 1) (g : i < s.n ∧ s.pc i = .resetting) :
    (∀ u, u < s2.n → s2.date u + rivals t s2 + 1 < 2 * s2.n) ∧ ¬ (∀ u, u < s.n → s.date u + rivals t s + 1 < 2 * s.n) := by
  have few2 := few s2 t
  simp only [step, if_pos g, if_pos wrap] at hs
  have n0 : s2.n = s.n := by rw [hs]
  have f3 : ∀ u, s2.date u = u := by rw [hs]; intro u; rfl
  generalize rivals t s2 = r2 at *
  generalize rivals t s = r at *
  clear hs
  grind

def ahead (t : Nat) (s : State) : Nat := if ∀ u, u < s.n → s.date u + rivals t s + 1 < 2 * s.n then 0 else 1
def sum_c (t : Nat) (s : State) : Nat := Temporal.total (fun u => if rival t s u then (if s.pc u = .critical then 1 else 2) else 0) s.n
def sum_e (s : State) : Nat := Temporal.total (fun u => rest (s.pc u)) s.n
def sum_l (s : State) : Nat := Temporal.total (fun u => if first s u then 0 else later (s.pc u)) s.n
def sum_a (s : State) : Nat := Temporal.total (fun u => if ¬ crowded s ∧ first s u then alone (s.pc u) else 0) s.n

theorem sum_a_quiet {s : State} (k : ¬ crowded s) :
    sum_a s = Temporal.total (fun u => if first s u then alone (s.pc u) else 0) s.n := by
  unfold sum_a; congr 1; funext u; by_cases f : first s u <;> simp [k, f]

def down (x y : Nat × Nat × Nat × Nat × Nat) : Prop :=
  x.1 < y.1 ∨ x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ x.2.1 = y.2.1 ∧ (x.2.2.1 < y.2.2.1 ∨ x.2.2.1 = y.2.2.1 ∧
    (x.2.2.2.1 < y.2.2.2.1 ∨ x.2.2.2.1 = y.2.2.2.1 ∧ x.2.2.2.2 < y.2.2.2.2)))

def rank (t : Nat) (s : State) := (ahead t s, sum_c t s, sum_e s, sum_l s, sum_a s)

theorem ahead_le {t : Nat} {s s2 : State} (n : s2.n = s.n) (d : ∀ u, s2.date u = s.date u) (r : rivals t s2 ≤ rivals t s) :
    ahead t s2 ≤ ahead t s := by
  unfold ahead; rw [n]
  by_cases k : ∀ u, u < s.n → s.date u + rivals t s + 1 < 2 * s.n
  · rw [if_pos fun u hu => by have := k u hu; have := d u; omega]; exact Nat.zero_le _
  · rw [if_neg k]; split <;> omega

theorem ask_r_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.ask i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then 1 else 0) u ≤ (fun u => if rival t s u then 1 else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem ask_c_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.ask i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then (if s2.pc u = .critical then 1 else 2) else 0) u ≤ (fun u => if rival t s u then (if s.pc u = .critical then 1 else 2) else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem ask_e_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.ask i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => rest (s2.pc u)) u ≤ (fun u => rest (s.pc u)) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem ask_e_lt (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.ask i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : (fun u => rest (s2.pc u)) i < (fun u => rest (s.pc u)) i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem ask_down (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.ask i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) :
    down (rank t s2) (rank t s) := by
  have n : s2.n = s.n := by rw [hs]; simp only [step]; split <;> rfl
  have hi : i < s.n := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
  have d : ∀ u, s2.date u = s.date u := by intro u; rw [hs]; simp only [step]; split <;> rfl
  have l_r : rivals t s2 ≤ rivals t s := by
    unfold rivals; rw [n]; exact Temporal.sum_le _ (ask_r_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have l_h := ahead_le n d l_r
  have l_c : sum_c t s2 ≤ sum_c t s := by
    unfold sum_c; rw [n]; exact Temporal.sum_le _ (ask_c_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have g_e : sum_e s2 < sum_e s := by
    unfold sum_e; rw [n]; exact Temporal.sum_falls (Nat.le_of_lt hi) (ask_e_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne) (ask_e_lt s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  simp only [down, rank]; omega

theorem lower_r_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.lower i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then 1 else 0) u ≤ (fun u => if rival t s u then 1 else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem lower_c_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.lower i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then (if s2.pc u = .critical then 1 else 2) else 0) u ≤ (fun u => if rival t s u then (if s.pc u = .critical then 1 else 2) else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem lower_e_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.lower i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => rest (s2.pc u)) u ≤ (fun u => rest (s.pc u)) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem lower_e_lt (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.lower i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : (fun u => rest (s2.pc u)) i < (fun u => rest (s.pc u)) i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem lower_down (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.lower i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) :
    down (rank t s2) (rank t s) := by
  have n : s2.n = s.n := by rw [hs]; simp only [step]; split <;> rfl
  have hi : i < s.n := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
  have d : ∀ u, s2.date u = s.date u := by intro u; rw [hs]; simp only [step]; split <;> rfl
  have l_r : rivals t s2 ≤ rivals t s := by
    unfold rivals; rw [n]; exact Temporal.sum_le _ (lower_r_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have l_h := ahead_le n d l_r
  have l_c : sum_c t s2 ≤ sum_c t s := by
    unfold sum_c; rw [n]; exact Temporal.sum_le _ (lower_c_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have g_e : sum_e s2 < sum_e s := by
    unfold sum_e; rw [n]; exact Temporal.sum_falls (Nat.le_of_lt hi) (lower_e_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne) (lower_e_lt s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  simp only [down, rank]; omega

theorem close_r_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.close i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then 1 else 0) u ≤ (fun u => if rival t s u then 1 else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem close_c_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.close i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then (if s2.pc u = .critical then 1 else 2) else 0) u ≤ (fun u => if rival t s u then (if s.pc u = .critical then 1 else 2) else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem close_e_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.close i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => rest (s2.pc u)) u ≤ (fun u => rest (s.pc u)) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem close_e_lt (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.close i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : (fun u => rest (s2.pc u)) i < (fun u => rest (s.pc u)) i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem close_down (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.close i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) :
    down (rank t s2) (rank t s) := by
  have n : s2.n = s.n := by rw [hs]; simp only [step]; split <;> rfl
  have hi : i < s.n := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
  have d : ∀ u, s2.date u = s.date u := by intro u; rw [hs]; simp only [step]; split <;> rfl
  have l_r : rivals t s2 ≤ rivals t s := by
    unfold rivals; rw [n]; exact Temporal.sum_le _ (close_r_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have l_h := ahead_le n d l_r
  have l_c : sum_c t s2 ≤ sum_c t s := by
    unfold sum_c; rw [n]; exact Temporal.sum_le _ (close_c_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have g_e : sum_e s2 < sum_e s := by
    unfold sum_e; rw [n]; exact Temporal.sum_falls (Nat.le_of_lt hi) (close_e_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne) (close_e_lt s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  simp only [down, rank]; omega

theorem enter_r_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.enter i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then 1 else 0) u ≤ (fun u => if rival t s u then 1 else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem enter_c_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.enter i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then (if s2.pc u = .critical then 1 else 2) else 0) u ≤ (fun u => if rival t s u then (if s.pc u = .critical then 1 else 2) else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem enter_c_lt (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.enter i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : (fun u => if rival t s2 u then (if s2.pc u = .critical then 1 else 2) else 0) i < (fun u => if rival t s u then (if s.pc u = .critical then 1 else 2) else 0) i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem enter_down (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.enter i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) :
    down (rank t s2) (rank t s) := by
  have n : s2.n = s.n := by rw [hs]; simp only [step]; split <;> rfl
  have hi : i < s.n := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
  have d : ∀ u, s2.date u = s.date u := by intro u; rw [hs]; simp only [step]; split <;> rfl
  have l_r : rivals t s2 ≤ rivals t s := by
    unfold rivals; rw [n]; exact Temporal.sum_le _ (enter_r_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have l_h := ahead_le n d l_r
  have g_c : sum_c t s2 < sum_c t s := by
    unfold sum_c; rw [n]; exact Temporal.sum_falls (Nat.le_of_lt hi) (enter_c_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne) (enter_c_lt s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  simp only [down, rank]; omega

theorem leave_r_le (s s2 : State) (t i : Nat) (d : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.leave i d))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then 1 else 0) u ≤ (fun u => if rival t s u then 1 else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem leave_r_lt (s s2 : State) (t i : Nat) (d : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.leave i d))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : (fun u => if rival t s2 u then 1 else 0) i < (fun u => if rival t s u then 1 else 0) i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem leave_c_le (s s2 : State) (t i : Nat) (d : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.leave i d))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then (if s2.pc u = .critical then 1 else 2) else 0) u ≤ (fun u => if rival t s u then (if s.pc u = .critical then 1 else 2) else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem leave_c_lt (s s2 : State) (t i : Nat) (d : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.leave i d))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : (fun u => if rival t s2 u then (if s2.pc u = .critical then 1 else 2) else 0) i < (fun u => if rival t s u then (if s.pc u = .critical then 1 else 2) else 0) i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem leave_down (s s2 : State) (t i : Nat) (d : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.leave i d))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) :
    down (rank t s2) (rank t s) := by
  have n : s2.n = s.n := by rw [hs]; simp only [step]; split <;> rfl
  have hi : i < s.n := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
  have g_r : rivals t s2 < rivals t s := by
    unfold rivals; rw [n]; exact Temporal.sum_falls (Nat.le_of_lt hi) (leave_r_le s s2 t i d h0 h1 h2 h3 h4 h5 ht hs hp hq ne) (leave_r_lt s s2 t i d h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have g_c : sum_c t s2 < sum_c t s := by
    unfold sum_c; rw [n]; exact Temporal.sum_falls (Nat.le_of_lt hi) (leave_c_le s s2 t i d h0 h1 h2 h3 h4 h5 ht hs hp hq ne) (leave_c_lt s s2 t i d h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have l_h : ahead t s2 ≤ ahead t s := by
    unfold ahead; rw [n]
    by_cases k : ∀ u, u < s.n → s.date u + rivals t s + 1 < 2 * s.n
    · rw [if_pos fun u hu => by
        have o : s2.date u = s.date u ∨ ∃ j, j < s.n ∧ s2.date u = s.date j + 1 := by
          rw [hs]; simp only [step]; split
          · rename_i x; obtain ⟨j, hj, e⟩ := x.2.2.2
            by_cases q : u = i
            · right; refine ⟨j, hj, ?_⟩; simp [q, e]
            · left; simp [q]
          · left; rfl
        rcases o with o | ⟨j, hj, o⟩
        · have := k u hu; omega
        · have := k j hj; omega]
      exact Nat.zero_le _
    · rw [if_neg k]; split <;> omega
  simp only [down, rank]; omega

theorem reset_r_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.reset i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (nw : ¬ 2 * s.n ≤ s.date i + 1) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then 1 else 0) u ≤ (fun u => if rival t s u then 1 else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem reset_c_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.reset i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (nw : ¬ 2 * s.n ≤ s.date i + 1) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then (if s2.pc u = .critical then 1 else 2) else 0) u ≤ (fun u => if rival t s u then (if s.pc u = .critical then 1 else 2) else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem reset_e_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.reset i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (nw : ¬ 2 * s.n ≤ s.date i + 1) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => rest (s2.pc u)) u ≤ (fun u => rest (s.pc u)) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem reset_e_lt (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.reset i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (nw : ¬ 2 * s.n ≤ s.date i + 1) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : (fun u => rest (s2.pc u)) i < (fun u => rest (s.pc u)) i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem reset_down (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.reset i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) :
    down (rank t s2) (rank t s) := by
  have n : s2.n = s.n := by rw [hs]; simp only [step]; split <;> rfl
  have hi : i < s.n := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
  by_cases nw : 2 * s.n ≤ s.date i + 1
  · have gi : i < s.n ∧ s.pc i = .resetting := by
      apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
    have ⟨yes, no⟩ := reset_r s s2 t i h0 h1 h2 h3 h4 h5 ht hs nw gi
    have a2 : ahead t s2 = 0 := by unfold ahead; exact if_pos yes
    have a1 : ahead t s = 1 := by unfold ahead; exact if_neg no
    simp only [down, rank]; omega
  have d : ∀ u, s2.date u = s.date u := by intro u; rw [hs]; simp only [step]; split <;> simp [nw]
  have l_r : rivals t s2 ≤ rivals t s := by
    unfold rivals; rw [n]; exact Temporal.sum_le _ (reset_r_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp nw hq ne)
  have l_h := ahead_le n d l_r
  have l_c : sum_c t s2 ≤ sum_c t s := by
    unfold sum_c; rw [n]; exact Temporal.sum_le _ (reset_c_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp nw hq ne)
  have g_e : sum_e s2 < sum_e s := by
    unfold sum_e; rw [n]; exact Temporal.sum_falls (Nat.le_of_lt hi) (reset_e_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp nw hq ne) (reset_e_lt s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp nw hq ne)
  simp only [down, rank]; omega

theorem unstage_r_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.unstage i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then 1 else 0) u ≤ (fun u => if rival t s u then 1 else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem unstage_c_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.unstage i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then (if s2.pc u = .critical then 1 else 2) else 0) u ≤ (fun u => if rival t s u then (if s.pc u = .critical then 1 else 2) else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem unstage_e_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.unstage i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => rest (s2.pc u)) u ≤ (fun u => rest (s.pc u)) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem unstage_l_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.unstage i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if first s2 u then 0 else later (s2.pc u)) u ≤ (fun u => if first s u then 0 else later (s.pc u)) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem unstage_l_lt (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.unstage i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : ¬ first s i) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : (fun u => if first s2 u then 0 else later (s2.pc u)) i < (fun u => if first s u then 0 else later (s.pc u)) i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem unstage_crowd (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.unstage i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : crowded s2 ↔ crowded s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, crowded, late] at *
    constructor <;> (rintro ⟨u, hu, w⟩; refine ⟨u, by omega, ?_⟩; by_cases e : u = i <;> grind (splits := 20) [rest])
  · exact absurd hs ne

theorem unstage_same (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.unstage i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (kc : crowded s2 ↔ crowded s) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, served.helper t s u → served.helper t s2 u ∨ ¬ crowded s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, served.helper, late] at *
    intro u; by_cases e : u = i <;> grind (splits := 20) [rest]
  · exact absurd hs ne

theorem unstage_out (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.unstage i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : crowded s → ¬ served.helper t s i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, served.helper, late] at *
    grind (splits := 20) [rest]
  · exact absurd hs ne

theorem unstage_a_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.unstage i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (nc : ¬ crowded s) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if first s2 u then alone (s2.pc u) else 0) u ≤ (fun u => if first s u then alone (s.pc u) else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, crowded, late] at *
    intro u hu
    by_cases e : u = i
    · subst e; (repeat' split) <;> grind (splits := 12) [rest, later, alone]
    · cases c : s.pc u <;> (repeat' split) <;> grind (splits := 20) [rest, later, alone]
  · exact absurd hs ne

theorem unstage_a_lt (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.unstage i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (nc : ¬ crowded s) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : (fun u => if first s2 u then alone (s2.pc u) else 0) i < (fun u => if first s u then alone (s.pc u) else 0) i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, crowded, late] at *
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem unstage_down (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.unstage i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) :
    down (rank t s2) (rank t s) ∨ rank t s2 = rank t s ∧ (∀ u, served.helper t s u → served.helper t s2 u) ∧ ¬ served.helper t s i := by
  have n : s2.n = s.n := by rw [hs]; simp only [step]; split <;> rfl
  have hi : i < s.n := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
  have d : ∀ u, s2.date u = s.date u := by intro u; rw [hs]; simp only [step]; split <;> rfl
  have l_r : rivals t s2 ≤ rivals t s := by
    unfold rivals; rw [n]; exact Temporal.sum_le _ (unstage_r_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have l_h := ahead_le n d l_r
  have l_c : sum_c t s2 ≤ sum_c t s := by
    unfold sum_c; rw [n]; exact Temporal.sum_le _ (unstage_c_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have l_e : sum_e s2 ≤ sum_e s := by
    unfold sum_e; rw [n]; exact Temporal.sum_le _ (unstage_e_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have l_l : sum_l s2 ≤ sum_l s := by
    unfold sum_l; rw [n]; exact Temporal.sum_le _ (unstage_l_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  by_cases hf : first s i
  case neg =>
    left
    have g_l : sum_l s2 < sum_l s := by
      unfold sum_l; rw [n]; exact Temporal.sum_falls (Nat.le_of_lt hi) (unstage_l_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne) (unstage_l_lt s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf hq ne)
    simp only [down, rank]; omega
  have cr := unstage_crowd s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf hq ne
  by_cases k : crowded s
  · have k2 := cr.2 k
    have e_a : sum_a s2 = sum_a s := by simp only [sum_a, k, k2, n, not_true_eq_false, false_and, if_false]
    by_cases z : ahead t s2 = ahead t s ∧ sum_c t s2 = sum_c t s ∧ sum_e s2 = sum_e s ∧ sum_l s2 = sum_l s
    · right
      refine ⟨by simp only [rank, z.1, z.2.1, z.2.2.1, z.2.2.2, e_a], fun u hu => ?_, unstage_out s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf hq ne k⟩
      exact (unstage_same s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf cr hq ne u hu).resolve_right (fun no => no k)
    · left; simp only [down, rank]; omega
  · have k2 := fun x => k (cr.1 x)
    left
    have g_a : sum_a s2 < sum_a s := by
      rw [sum_a_quiet k, sum_a_quiet k2, n]
      exact Temporal.sum_falls (Nat.le_of_lt hi) (unstage_a_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf k hq ne) (unstage_a_lt s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf k hq ne)
    simp only [down, rank]; omega

theorem pass_r_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.pass i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then 1 else 0) u ≤ (fun u => if rival t s u then 1 else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem pass_c_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.pass i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then (if s2.pc u = .critical then 1 else 2) else 0) u ≤ (fun u => if rival t s u then (if s.pc u = .critical then 1 else 2) else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem pass_e_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.pass i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => rest (s2.pc u)) u ≤ (fun u => rest (s.pc u)) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem pass_l_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.pass i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if first s2 u then 0 else later (s2.pc u)) u ≤ (fun u => if first s u then 0 else later (s.pc u)) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem pass_first (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.pass i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : first s i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro j hj aj
    by_cases e : j = i
    · subst e; exact Nat.le_refl _
    · cases c : s.pc j <;> simp only [c, rest] at aj <;> grind
  · exact absurd hs ne

theorem pass_crowd (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.pass i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : crowded s2 ↔ crowded s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, crowded, late] at *
    constructor <;> (rintro ⟨u, hu, w⟩; refine ⟨u, by omega, ?_⟩; by_cases e : u = i <;> grind (splits := 20) [rest])
  · exact absurd hs ne

theorem pass_same (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.pass i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (kc : crowded s2 ↔ crowded s) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, served.helper t s u → served.helper t s2 u ∨ ¬ crowded s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, served.helper, late] at *
    intro u; by_cases e : u = i <;> grind (splits := 20) [rest]
  · exact absurd hs ne

theorem pass_out (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.pass i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : crowded s → ¬ served.helper t s i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, served.helper, late] at *
    grind (splits := 20) [rest]
  · exact absurd hs ne

theorem pass_a_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.pass i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (nc : ¬ crowded s) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if first s2 u then alone (s2.pc u) else 0) u ≤ (fun u => if first s u then alone (s.pc u) else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, crowded, late] at *
    intro u hu
    by_cases e : u = i
    · subst e; (repeat' split) <;> grind (splits := 12) [rest, later, alone]
    · cases c : s.pc u <;> (repeat' split) <;> grind (splits := 20) [rest, later, alone]
  · exact absurd hs ne

theorem pass_a_lt (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.pass i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (nc : ¬ crowded s) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : (fun u => if first s2 u then alone (s2.pc u) else 0) i < (fun u => if first s u then alone (s.pc u) else 0) i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, crowded, late] at *
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem pass_down (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.pass i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) :
    down (rank t s2) (rank t s) ∨ rank t s2 = rank t s ∧ (∀ u, served.helper t s u → served.helper t s2 u) ∧ ¬ served.helper t s i := by
  have n : s2.n = s.n := by rw [hs]; simp only [step]; split <;> rfl
  have hi : i < s.n := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
  have d : ∀ u, s2.date u = s.date u := by intro u; rw [hs]; simp only [step]; split <;> rfl
  have l_r : rivals t s2 ≤ rivals t s := by
    unfold rivals; rw [n]; exact Temporal.sum_le _ (pass_r_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have l_h := ahead_le n d l_r
  have l_c : sum_c t s2 ≤ sum_c t s := by
    unfold sum_c; rw [n]; exact Temporal.sum_le _ (pass_c_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have l_e : sum_e s2 ≤ sum_e s := by
    unfold sum_e; rw [n]; exact Temporal.sum_le _ (pass_e_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have l_l : sum_l s2 ≤ sum_l s := by
    unfold sum_l; rw [n]; exact Temporal.sum_le _ (pass_l_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have hf := pass_first s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne
  have cr := pass_crowd s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf hq ne
  by_cases k : crowded s
  · have k2 := cr.2 k
    have e_a : sum_a s2 = sum_a s := by simp only [sum_a, k, k2, n, not_true_eq_false, false_and, if_false]
    by_cases z : ahead t s2 = ahead t s ∧ sum_c t s2 = sum_c t s ∧ sum_e s2 = sum_e s ∧ sum_l s2 = sum_l s
    · right
      refine ⟨by simp only [rank, z.1, z.2.1, z.2.2.1, z.2.2.2, e_a], fun u hu => ?_, pass_out s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf hq ne k⟩
      exact (pass_same s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf cr hq ne u hu).resolve_right (fun no => no k)
    · left; simp only [down, rank]; omega
  · have k2 := fun x => k (cr.1 x)
    left
    have g_a : sum_a s2 < sum_a s := by
      rw [sum_a_quiet k, sum_a_quiet k2, n]
      exact Temporal.sum_falls (Nat.le_of_lt hi) (pass_a_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf k hq ne) (pass_a_lt s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf k hq ne)
    simp only [down, rank]; omega

theorem raise_r_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.raise i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then 1 else 0) u ≤ (fun u => if rival t s u then 1 else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem raise_c_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.raise i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then (if s2.pc u = .critical then 1 else 2) else 0) u ≤ (fun u => if rival t s u then (if s.pc u = .critical then 1 else 2) else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem raise_e_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.raise i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => rest (s2.pc u)) u ≤ (fun u => rest (s.pc u)) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem raise_l_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.raise i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if first s2 u then 0 else later (s2.pc u)) u ≤ (fun u => if first s u then 0 else later (s.pc u)) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem raise_l_lt (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.raise i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : ¬ first s i) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : (fun u => if first s2 u then 0 else later (s2.pc u)) i < (fun u => if first s u then 0 else later (s.pc u)) i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem raise_crowd (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.raise i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : crowded s2 ↔ crowded s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, crowded, late] at *
    constructor <;> (rintro ⟨u, hu, w⟩; refine ⟨u, by omega, ?_⟩; by_cases e : u = i <;> grind (splits := 20) [rest])
  · exact absurd hs ne

theorem raise_same (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.raise i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (kc : crowded s2 ↔ crowded s) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, served.helper t s u → served.helper t s2 u ∨ ¬ crowded s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, served.helper, late] at *
    intro u; by_cases e : u = i <;> grind (splits := 20) [rest]
  · exact absurd hs ne

theorem raise_out (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.raise i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : crowded s → ¬ served.helper t s i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, served.helper, late] at *
    grind (splits := 20) [rest]
  · exact absurd hs ne

theorem raise_a_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.raise i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (nc : ¬ crowded s) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if first s2 u then alone (s2.pc u) else 0) u ≤ (fun u => if first s u then alone (s.pc u) else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, crowded, late] at *
    intro u hu
    by_cases e : u = i
    · subst e; (repeat' split) <;> grind (splits := 12) [rest, later, alone]
    · cases c : s.pc u <;> (repeat' split) <;> grind (splits := 20) [rest, later, alone]
  · exact absurd hs ne

theorem raise_a_lt (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.raise i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (nc : ¬ crowded s) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : (fun u => if first s2 u then alone (s2.pc u) else 0) i < (fun u => if first s u then alone (s.pc u) else 0) i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, crowded, late] at *
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem raise_down (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.raise i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) :
    down (rank t s2) (rank t s) ∨ rank t s2 = rank t s ∧ (∀ u, served.helper t s u → served.helper t s2 u) ∧ ¬ served.helper t s i := by
  have n : s2.n = s.n := by rw [hs]; simp only [step]; split <;> rfl
  have hi : i < s.n := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
  have d : ∀ u, s2.date u = s.date u := by intro u; rw [hs]; simp only [step]; split <;> rfl
  have l_r : rivals t s2 ≤ rivals t s := by
    unfold rivals; rw [n]; exact Temporal.sum_le _ (raise_r_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have l_h := ahead_le n d l_r
  have l_c : sum_c t s2 ≤ sum_c t s := by
    unfold sum_c; rw [n]; exact Temporal.sum_le _ (raise_c_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have l_e : sum_e s2 ≤ sum_e s := by
    unfold sum_e; rw [n]; exact Temporal.sum_le _ (raise_e_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have l_l : sum_l s2 ≤ sum_l s := by
    unfold sum_l; rw [n]; exact Temporal.sum_le _ (raise_l_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  by_cases hf : first s i
  case neg =>
    left
    have g_l : sum_l s2 < sum_l s := by
      unfold sum_l; rw [n]; exact Temporal.sum_falls (Nat.le_of_lt hi) (raise_l_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne) (raise_l_lt s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf hq ne)
    simp only [down, rank]; omega
  have cr := raise_crowd s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf hq ne
  by_cases k : crowded s
  · have k2 := cr.2 k
    have e_a : sum_a s2 = sum_a s := by simp only [sum_a, k, k2, n, not_true_eq_false, false_and, if_false]
    by_cases z : ahead t s2 = ahead t s ∧ sum_c t s2 = sum_c t s ∧ sum_e s2 = sum_e s ∧ sum_l s2 = sum_l s
    · right
      refine ⟨by simp only [rank, z.1, z.2.1, z.2.2.1, z.2.2.2, e_a], fun u hu => ?_, raise_out s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf hq ne k⟩
      exact (raise_same s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf cr hq ne u hu).resolve_right (fun no => no k)
    · left; simp only [down, rank]; omega
  · have k2 := fun x => k (cr.1 x)
    left
    have g_a : sum_a s2 < sum_a s := by
      rw [sum_a_quiet k, sum_a_quiet k2, n]
      exact Temporal.sum_falls (Nat.le_of_lt hi) (raise_a_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf k hq ne) (raise_a_lt s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf k hq ne)
    simp only [down, rank]; omega

theorem retry_r_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.retry i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then 1 else 0) u ≤ (fun u => if rival t s u then 1 else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem retry_c_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.retry i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if rival t s2 u then (if s2.pc u = .critical then 1 else 2) else 0) u ≤ (fun u => if rival t s u then (if s.pc u = .critical then 1 else 2) else 0) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem retry_e_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.retry i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => rest (s2.pc u)) u ≤ (fun u => rest (s.pc u)) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem retry_l_le (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.retry i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, u ≤ s.n → (fun u => if first s2 u then 0 else later (s2.pc u)) u ≤ (fun u => if first s u then 0 else later (s.pc u)) u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    intro u hu
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem retry_l_lt (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.retry i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : ¬ first s i) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : (fun u => if first s2 u then 0 else later (s2.pc u)) i < (fun u => if first s u then 0 else later (s.pc u)) i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks] at *
    (repeat' split at f3) <;> (repeat' split) <;> grind (splits := 12) [rest, later, alone]
  · exact absurd hs ne

theorem retry_crowd (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.retry i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : crowded s2 ↔ crowded s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, crowded, late] at *
    constructor <;> (rintro ⟨u, hu, w⟩; refine ⟨u, by omega, ?_⟩; by_cases e : u = i <;> grind (splits := 20) [rest])
  · exact absurd hs ne

theorem retry_same (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.retry i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (kc : crowded s2 ↔ crowded s) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : ∀ u, served.helper t s u → served.helper t s2 u ∨ ¬ crowded s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, served.helper, late] at *
    intro u; by_cases e : u = i <;> grind (splits := 20) [rest]
  · exact absurd hs ne

theorem retry_out (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.retry i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : crowded s → ¬ served.helper t s i := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, served.helper, late] at *
    grind (splits := 20) [rest]
  · exact absurd hs ne

theorem retry_never (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.retry i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hf : first s i) (nc : ¬ crowded s) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) : False := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.stage hs) u
    have f3 := fun u => congrFun (congrArg State.date hs) u
    have n0 := congrArg (fun s : State => s.n) hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, stages, alone_inside, distinct, bounded, rival, first, asks, crowded, late] at *
    obtain ⟨hi, ci, j, hj, ne, sj⟩ := g
    have lj := fun x => nc ⟨j, hj, x⟩
    clear nc f0 f1 f2 f3 n0
    cases c : s.pc j <;> simp only [c, rest] at lj <;> grind (splits := 20) [rest]
  · exact absurd hs ne

theorem retry_down (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : stages s) (h3 : alone_inside s) (h4 : distinct s) (h5 : bounded s) (ht : t < s.n) (hs : s2 = step s (.retry i))
    (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (hq : s2.pc t ≠ .critical) (ne : s2 ≠ s) :
    down (rank t s2) (rank t s) ∨ rank t s2 = rank t s ∧ (∀ u, served.helper t s u → served.helper t s2 u) ∧ ¬ served.helper t s i := by
  have n : s2.n = s.n := by rw [hs]; simp only [step]; split <;> rfl
  have hi : i < s.n := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
  have d : ∀ u, s2.date u = s.date u := by intro u; rw [hs]; simp only [step]; split <;> rfl
  have l_r : rivals t s2 ≤ rivals t s := by
    unfold rivals; rw [n]; exact Temporal.sum_le _ (retry_r_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have l_h := ahead_le n d l_r
  have l_c : sum_c t s2 ≤ sum_c t s := by
    unfold sum_c; rw [n]; exact Temporal.sum_le _ (retry_c_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have l_e : sum_e s2 ≤ sum_e s := by
    unfold sum_e; rw [n]; exact Temporal.sum_le _ (retry_e_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  have l_l : sum_l s2 ≤ sum_l s := by
    unfold sum_l; rw [n]; exact Temporal.sum_le _ (retry_l_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne)
  by_cases hf : first s i
  case neg =>
    left
    have g_l : sum_l s2 < sum_l s := by
      unfold sum_l; rw [n]; exact Temporal.sum_falls (Nat.le_of_lt hi) (retry_l_le s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hq ne) (retry_l_lt s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf hq ne)
    simp only [down, rank]; omega
  have cr := retry_crowd s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf hq ne
  by_cases k : crowded s
  · have k2 := cr.2 k
    have e_a : sum_a s2 = sum_a s := by simp only [sum_a, k, k2, n, not_true_eq_false, false_and, if_false]
    by_cases z : ahead t s2 = ahead t s ∧ sum_c t s2 = sum_c t s ∧ sum_e s2 = sum_e s ∧ sum_l s2 = sum_l s
    · right
      refine ⟨by simp only [rank, z.1, z.2.1, z.2.2.1, z.2.2.2, e_a], fun u hu => ?_, retry_out s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf hq ne k⟩
      exact (retry_same s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf cr hq ne u hu).resolve_right (fun no => no k)
    · left; simp only [down, rank]; omega
  · exact (retry_never s s2 t i h0 h1 h2 h3 h4 h5 ht hs hp hf k hq ne).elim

theorem ask_mutual_exclusion (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : mutual_exclusion (step s (.ask i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h0

theorem ask_below (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : below (step s (.ask i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h1

theorem ask_flags (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : flags (step s (.ask i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h2

theorem ask_stages (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : stages (step s (.ask i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h3

theorem ask_alone_inside (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : alone_inside (step s (.ask i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h4

theorem ask_distinct (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : distinct (step s (.ask i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h5

theorem ask_bounded (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : bounded (step s (.ask i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h6

theorem unstage_mutual_exclusion (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : mutual_exclusion (step s (.unstage i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h0

theorem unstage_below (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : below (step s (.unstage i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h1

theorem unstage_flags (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : flags (step s (.unstage i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h2

theorem unstage_stages (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : stages (step s (.unstage i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h3

theorem unstage_alone_inside (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : alone_inside (step s (.unstage i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h4

theorem unstage_distinct (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : distinct (step s (.unstage i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h5

theorem unstage_bounded (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : bounded (step s (.unstage i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h6

theorem pass_mutual_exclusion (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : mutual_exclusion (step s (.pass i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h0

theorem pass_below (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : below (step s (.pass i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h1

theorem pass_flags (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : flags (step s (.pass i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h2

theorem pass_stages (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : stages (step s (.pass i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h3

theorem pass_alone_inside (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : alone_inside (step s (.pass i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h4

theorem pass_distinct (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : distinct (step s (.pass i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h5

theorem pass_bounded (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : bounded (step s (.pass i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h6

theorem raise_mutual_exclusion (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : mutual_exclusion (step s (.raise i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h0

theorem raise_below (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : below (step s (.raise i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h1

theorem raise_flags (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : flags (step s (.raise i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h2

theorem raise_stages (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : stages (step s (.raise i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h3

theorem raise_alone_inside (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : alone_inside (step s (.raise i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h4

theorem raise_distinct (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : distinct (step s (.raise i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h5

theorem raise_bounded (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : bounded (step s (.raise i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h6

theorem retry_mutual_exclusion (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : mutual_exclusion (step s (.retry i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h0

theorem retry_below (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : below (step s (.retry i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h1

theorem retry_flags (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : flags (step s (.retry i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h2

theorem retry_stages (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : stages (step s (.retry i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h3

theorem retry_alone_inside (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : alone_inside (step s (.retry i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h4

theorem retry_distinct (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : distinct (step s (.retry i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h5

theorem retry_bounded (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : bounded (step s (.retry i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h6

theorem enter_mutual_exclusion (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : mutual_exclusion (step s (.enter i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h0

theorem enter_below (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : below (step s (.enter i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h1

theorem enter_flags (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : flags (step s (.enter i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h2

theorem enter_stages (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : stages (step s (.enter i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h3

theorem enter_alone_inside (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : alone_inside (step s (.enter i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h4

theorem enter_distinct (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : distinct (step s (.enter i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h5

theorem enter_bounded (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : bounded (step s (.enter i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h6

theorem leave_mutual_exclusion (s : State) (i : Thread) (d : Nat) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : mutual_exclusion (step s (.leave i d)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h0

theorem leave_below (s : State) (i : Thread) (d : Nat) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : below (step s (.leave i d)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h1

theorem leave_flags (s : State) (i : Thread) (d : Nat) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : flags (step s (.leave i d)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h2

theorem leave_stages (s : State) (i : Thread) (d : Nat) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : stages (step s (.leave i d)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h3

theorem leave_alone_inside (s : State) (i : Thread) (d : Nat) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : alone_inside (step s (.leave i d)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h4

theorem leave_distinct (s : State) (i : Thread) (d : Nat) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : distinct (step s (.leave i d)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h5

theorem leave_bounded (s : State) (i : Thread) (d : Nat) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : bounded (step s (.leave i d)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h6

theorem reset_mutual_exclusion (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : mutual_exclusion (step s (.reset i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    (repeat' split) <;> grind (splits := 20)
  · exact h0

theorem reset_below (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : below (step s (.reset i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    (repeat' split) <;> grind (splits := 20)
  · exact h1

theorem reset_flags (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : flags (step s (.reset i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    (repeat' split) <;> grind (splits := 20)
  · exact h2

theorem reset_stages (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : stages (step s (.reset i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    (repeat' split) <;> grind (splits := 20)
  · exact h3

theorem reset_alone_inside (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : alone_inside (step s (.reset i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    (repeat' split) <;> grind (splits := 20)
  · exact h4

theorem reset_distinct (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : distinct (step s (.reset i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    (repeat' split) <;> grind (splits := 20)
  · exact h5

theorem reset_bounded (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : bounded (step s (.reset i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    (repeat' split) <;> grind (splits := 20)
  · exact h6

theorem lower_mutual_exclusion (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : mutual_exclusion (step s (.lower i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h0

theorem lower_below (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : below (step s (.lower i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h1

theorem lower_flags (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : flags (step s (.lower i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h2

theorem lower_stages (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : stages (step s (.lower i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h3

theorem lower_alone_inside (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : alone_inside (step s (.lower i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h4

theorem lower_distinct (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : distinct (step s (.lower i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h5

theorem lower_bounded (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : bounded (step s (.lower i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h6

theorem close_mutual_exclusion (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : mutual_exclusion (step s (.close i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h0

theorem close_below (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : below (step s (.close i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h1

theorem close_flags (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : flags (step s (.close i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h2

theorem close_stages (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : stages (step s (.close i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h3

theorem close_alone_inside (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : alone_inside (step s (.close i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h4

theorem close_distinct (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : distinct (step s (.close i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h5

theorem close_bounded (s : State) (i : Thread) (h0 : mutual_exclusion s) (h1 : below s) (h2 : flags s) (h3 : stages s) (h4 : alone_inside s) (h5 : distinct s) (h6 : bounded s) : bounded (step s (.close i)) := by
  simp only [step]
  split
  · rename_i g
    simp only [mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded] at *
    grind (splits := 20)
  · exact h6

def inv (n : Nat) (s : State) : Prop := s.n = n ∧ mutual_exclusion s ∧ below s ∧ flags s ∧ stages s ∧ alone_inside s ∧ distinct s ∧ bounded s

theorem inv_all {n : Nat} (hn : 0 < n) : Temporal.always (begun n) step (inv n) :=
  Temporal.always_of_inductive
    (by simp only [inv, begun, mutual_exclusion, below, flags, stages, alone_inside, distinct, bounded]; grind)
    (fun s a h => by
      obtain ⟨hz, h0, h1, h2, h3, h4, h5, h6⟩ := h
      cases a with
      | start m =>
        have e : step s (.start m) = s := by simp only [step]; rw [if_neg (by omega)]
        rw [e]; exact ⟨hz, h0, h1, h2, h3, h4, h5, h6⟩
      | ask i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, ask_mutual_exclusion s i h0 h1 h2 h3 h4 h5 h6, ask_below s i h0 h1 h2 h3 h4 h5 h6, ask_flags s i h0 h1 h2 h3 h4 h5 h6, ask_stages s i h0 h1 h2 h3 h4 h5 h6, ask_alone_inside s i h0 h1 h2 h3 h4 h5 h6, ask_distinct s i h0 h1 h2 h3 h4 h5 h6, ask_bounded s i h0 h1 h2 h3 h4 h5 h6⟩
      | unstage i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, unstage_mutual_exclusion s i h0 h1 h2 h3 h4 h5 h6, unstage_below s i h0 h1 h2 h3 h4 h5 h6, unstage_flags s i h0 h1 h2 h3 h4 h5 h6, unstage_stages s i h0 h1 h2 h3 h4 h5 h6, unstage_alone_inside s i h0 h1 h2 h3 h4 h5 h6, unstage_distinct s i h0 h1 h2 h3 h4 h5 h6, unstage_bounded s i h0 h1 h2 h3 h4 h5 h6⟩
      | pass i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, pass_mutual_exclusion s i h0 h1 h2 h3 h4 h5 h6, pass_below s i h0 h1 h2 h3 h4 h5 h6, pass_flags s i h0 h1 h2 h3 h4 h5 h6, pass_stages s i h0 h1 h2 h3 h4 h5 h6, pass_alone_inside s i h0 h1 h2 h3 h4 h5 h6, pass_distinct s i h0 h1 h2 h3 h4 h5 h6, pass_bounded s i h0 h1 h2 h3 h4 h5 h6⟩
      | raise i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, raise_mutual_exclusion s i h0 h1 h2 h3 h4 h5 h6, raise_below s i h0 h1 h2 h3 h4 h5 h6, raise_flags s i h0 h1 h2 h3 h4 h5 h6, raise_stages s i h0 h1 h2 h3 h4 h5 h6, raise_alone_inside s i h0 h1 h2 h3 h4 h5 h6, raise_distinct s i h0 h1 h2 h3 h4 h5 h6, raise_bounded s i h0 h1 h2 h3 h4 h5 h6⟩
      | retry i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, retry_mutual_exclusion s i h0 h1 h2 h3 h4 h5 h6, retry_below s i h0 h1 h2 h3 h4 h5 h6, retry_flags s i h0 h1 h2 h3 h4 h5 h6, retry_stages s i h0 h1 h2 h3 h4 h5 h6, retry_alone_inside s i h0 h1 h2 h3 h4 h5 h6, retry_distinct s i h0 h1 h2 h3 h4 h5 h6, retry_bounded s i h0 h1 h2 h3 h4 h5 h6⟩
      | enter i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, enter_mutual_exclusion s i h0 h1 h2 h3 h4 h5 h6, enter_below s i h0 h1 h2 h3 h4 h5 h6, enter_flags s i h0 h1 h2 h3 h4 h5 h6, enter_stages s i h0 h1 h2 h3 h4 h5 h6, enter_alone_inside s i h0 h1 h2 h3 h4 h5 h6, enter_distinct s i h0 h1 h2 h3 h4 h5 h6, enter_bounded s i h0 h1 h2 h3 h4 h5 h6⟩
      | leave i d =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, leave_mutual_exclusion s i d h0 h1 h2 h3 h4 h5 h6, leave_below s i d h0 h1 h2 h3 h4 h5 h6, leave_flags s i d h0 h1 h2 h3 h4 h5 h6, leave_stages s i d h0 h1 h2 h3 h4 h5 h6, leave_alone_inside s i d h0 h1 h2 h3 h4 h5 h6, leave_distinct s i d h0 h1 h2 h3 h4 h5 h6, leave_bounded s i d h0 h1 h2 h3 h4 h5 h6⟩
      | reset i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, reset_mutual_exclusion s i h0 h1 h2 h3 h4 h5 h6, reset_below s i h0 h1 h2 h3 h4 h5 h6, reset_flags s i h0 h1 h2 h3 h4 h5 h6, reset_stages s i h0 h1 h2 h3 h4 h5 h6, reset_alone_inside s i h0 h1 h2 h3 h4 h5 h6, reset_distinct s i h0 h1 h2 h3 h4 h5 h6, reset_bounded s i h0 h1 h2 h3 h4 h5 h6⟩
      | lower i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, lower_mutual_exclusion s i h0 h1 h2 h3 h4 h5 h6, lower_below s i h0 h1 h2 h3 h4 h5 h6, lower_flags s i h0 h1 h2 h3 h4 h5 h6, lower_stages s i h0 h1 h2 h3 h4 h5 h6, lower_alone_inside s i h0 h1 h2 h3 h4 h5 h6, lower_distinct s i h0 h1 h2 h3 h4 h5 h6, lower_bounded s i h0 h1 h2 h3 h4 h5 h6⟩
      | close i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, close_mutual_exclusion s i h0 h1 h2 h3 h4 h5 h6, close_below s i h0 h1 h2 h3 h4 h5 h6, close_flags s i h0 h1 h2 h3 h4 h5 h6, close_stages s i h0 h1 h2 h3 h4 h5 h6, close_alone_inside s i h0 h1 h2 h3 h4 h5 h6, close_distinct s i h0 h1 h2 h3 h4 h5 h6, close_bounded s i h0 h1 h2 h3 h4 h5 h6⟩)

theorem founded : WellFounded (fun x y : Nat × Nat × Nat × Nat × Nat => down x y) := by
  refine Subrelation.wf (r := (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)))).rel) ?_
    (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)))).wf
  rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h
  simp only [down] at h
  simp only [Prod.lex, WellFoundedRelation.rel, Prod.lex_def]
  exact h

def same_help (t : Nat) (s s2 : State) : Prop := rank t s2 = rank t s ∧ ∀ u, served.helper t s u → served.helper t s2 u

theorem steps {n t : Nat} (ht : t < n) (s : State) (a : Action) (h : inv n s) (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking))
    (hq : (step s a).pc t ≠ .critical) (ne : step s a ≠ s) :
    down (rank t (step s a)) (rank t s) ∨
      same_help t s (step s a) ∧ ∀ u, served.helper t s u → ¬ moves u a := by
  obtain ⟨hz, _, h0, h1, h2, h3, h4, h5⟩ := h
  subst hz
  cases a with
  | start m => exact absurd (by simp only [step]; rw [if_neg (by omega)]) ne
  | ask i => exact .inl (ask_down s _ t i h0 h1 h2 h3 h4 h5 ht rfl hp hq ne)
  | unstage i =>
    rcases unstage_down s _ t i h0 h1 h2 h3 h4 h5 ht rfl hp hq ne with d | ⟨r, k, no⟩
    · exact .inl d
    · exact .inr ⟨⟨r, k⟩, fun u hu m => by
        have : u = i := by simp [moves] at m; exact m.symm
        subst this; exact no hu⟩
  | pass i =>
    rcases pass_down s _ t i h0 h1 h2 h3 h4 h5 ht rfl hp hq ne with d | ⟨r, k, no⟩
    · exact .inl d
    · exact .inr ⟨⟨r, k⟩, fun u hu m => by
        have : u = i := by simp [moves] at m; exact m.symm
        subst this; exact no hu⟩
  | raise i =>
    rcases raise_down s _ t i h0 h1 h2 h3 h4 h5 ht rfl hp hq ne with d | ⟨r, k, no⟩
    · exact .inl d
    · exact .inr ⟨⟨r, k⟩, fun u hu m => by
        have : u = i := by simp [moves] at m; exact m.symm
        subst this; exact no hu⟩
  | retry i =>
    rcases retry_down s _ t i h0 h1 h2 h3 h4 h5 ht rfl hp hq ne with d | ⟨r, k, no⟩
    · exact .inl d
    · exact .inr ⟨⟨r, k⟩, fun u hu m => by
        have : u = i := by simp [moves] at m; exact m.symm
        subst this; exact no hu⟩
  | enter i => exact .inl (enter_down s _ t i h0 h1 h2 h3 h4 h5 ht rfl hp hq ne)
  | leave i d => exact .inl (leave_down s _ t i d h0 h1 h2 h3 h4 h5 ht rfl hp hq ne)
  | reset i => exact .inl (reset_down s _ t i h0 h1 h2 h3 h4 h5 ht rfl hp hq ne)
  | lower i => exact .inl (lower_down s _ t i h0 h1 h2 h3 h4 h5 ht rfl hp hq ne)
  | close i => exact .inl (close_down s _ t i h0 h1 h2 h3 h4 h5 ht rfl hp hq ne)

theorem waits (s : State) (a : Action) (t : Nat) (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking))
    (hq : (step s a).pc t ≠ .critical) (hn : t < s.n) :
    (step s a).pc t = .entering ∨ (step s a).pc t = .waiting ∨ (step s a).pc t = .staging ∨ (step s a).pc t = .checking := by
  obtain ⟨s2, hs⟩ : ∃ s2, s2 = step s a := ⟨_, rfl⟩
  rw [← hs] at hq ⊢
  cases a <;> simp only [step] at hs <;> split at hs <;> have f0 := congrFun (congrArg State.pc hs) t <;>
    clear hs <;> (try dsimp only at f0) <;> grind

theorem some_helper (s : State) (t : Nat) (ht : t < s.n) (hp : (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) :
    ∃ u, u < s.n ∧ served.helper t s u := by
  by_cases k : crowded s
  · obtain ⟨u, hu, w⟩ := k
    exact ⟨u, hu, by unfold served.helper; rw [if_pos ⟨u, hu, w⟩]; exact w⟩
  · rcases Temporal.least_by (fun u => asks (s.pc u)) s.date s.n with no | ⟨i, hi, ai, low⟩
    · exact (no t ht (by unfold asks; rcases hp with e | e | e | e <;> rw [e] <;> rfl)).elim
    · exact ⟨i, hi, by unfold served.helper; rw [if_neg k]; exact ⟨ai, fun j hj aj => low j hj aj⟩⟩

theorem ready (s : State) (t u : Nat) (h0 : below s) (h1 : flags s) (h4 : distinct s) (hu : served.helper t s u) :
    Temporal.enabled step (moves u) s := by
  have pcs : ∀ a, moves u a → (step s a).pc u ≠ s.pc u → Temporal.enabled step (moves u) s :=
    fun a m d => ⟨a, m, fun e => d (by rw [e])⟩
  have small : s.pc u ≠ .idle → u < s.n := h0 u
  cases c : s.pc u with
  | idle => exfalso; simp only [served.helper, late, asks, c, rest] at hu; split at hu <;> grind
  | entering => exact pcs (.unstage u) (by simp [moves]) (by simp [step, c, small])
  | staging => exact pcs (.raise u) (by simp [moves]) (by simp [step, c, small])
  | resetting => exact pcs (.reset u) (by simp [moves]) (by simp [step, c, small])
  | lowering => exact pcs (.lower u) (by simp [moves]) (by simp [step, c, small])
  | closing => exact pcs (.close u) (by simp [moves]) (by simp [step, c, small])
  | critical =>
    have hn := small (by simp [c])
    obtain ⟨m, hm, high⟩ := Temporal.largest_of s.date (Nat.zero_lt_of_lt hn)
    have big : largest s (s.date m) := ⟨high, m, hm, rfl⟩
    exact pcs (.leave u (s.date m)) (by simp [moves]) (by simp only [step]; rw [if_pos ⟨hn, c, big⟩]; simp [c])
  | checking =>
    have hn := small (by simp [c])
    by_cases x : ∃ j, j < s.n ∧ j ≠ u ∧ s.stage j = true
    · exact pcs (.retry u) (by simp [moves]) (by simp only [step]; rw [if_pos ⟨hn, c, x⟩]; simp [c])
    · exact pcs (.enter u) (by simp [moves]) (by
        simp only [step]; rw [if_pos ⟨hn, c, fun j hj ne => by
          cases y : s.stage j
          · rfl
          · exact (x ⟨j, hj, ne, y⟩).elim⟩]; simp [c])
  | waiting =>
    have hn := small (by simp [c])
    have k : ¬ crowded s := by
      intro k; unfold served.helper at hu; rw [if_pos k] at hu
      rcases hu with r | l
      · simp [c, rest] at r
      · exact l.2.1 c
    have fu : first s u := by unfold served.helper at hu; rw [if_neg k] at hu; exact hu.2
    have g : ∀ j, j < s.n → j ≠ u → (s.flag j = false ∨ s.date u < s.date j) := by
      intro j hj ne
      cases y : s.flag j with
      | false => exact .inl rfl
      | true =>
        right
        have ni : s.pc j ≠ .idle := fun e => by have := (h1 j).2 e; simp [this] at y
        have aj : asks (s.pc j) := by
          have := fun x => k ⟨j, hj, .inl x⟩
          cases z : s.pc j <;> simp_all [asks, rest]
        have le := fu j hj aj
        exact Nat.lt_of_le_of_ne le fun e => ne (h4 u j hn hj e).symm
    exact pcs (.pass u) (by simp [moves]) (by simp only [step]; rw [if_pos ⟨hn, c, g⟩]; simp [c])

theorem served.holds : served := by
  intro n t ht
  have facts := inv_all (Nat.zero_lt_of_lt ht)
  refine Temporal.leadsTo_of_wider (wider := fun s => (s.pc t = .entering ∨ s.pc t = .waiting ∨ s.pc t = .staging ∨ s.pc t = .checking)) (fun s _ hp => .inl hp) ?_
  exact Temporal.leadsTo_of_helper (inv := Temporal.Reachable (begun n) step) founded (fun u => moves u) (· < n)
    (fun run hr => hr)
    (by obtain ⟨run, h⟩ := @Temporal.strong_possible State Action ⟨.start 0⟩ (begun n) step (fun u => moves u)
        exact ⟨run, fun u _ => Temporal.weak_of_strong (h u)⟩)
    (fun _ r => r) (rank t) (fun s u => served.helper t s u)
    (fun s h hp _ => by
      have hz : s.n = n := (facts _ h).1
      obtain ⟨u, hu, w⟩ := some_helper s t (hz ▸ ht) hp
      exact ⟨u, hz ▸ hu, w⟩)
    (fun s a h hp _ hq => ⟨waits s a t hp hq (by have := (facts _ h).1; omega),
      (Classical.em (step s a = s)).elim (fun e => .inr (by rw [e])) fun ne =>
        (steps ht s a (facts _ h) hp hq ne).imp id (·.1.1)⟩)
    (fun s a u h hp _ hu hq => (Classical.em (step s a = s)).elim (fun e => .inr (by rw [e]; exact hu))
      fun ne => (steps ht s a (facts _ h) hp hq ne).imp id (·.1.2 u hu))
    (fun s u h hp _ hu => by
      obtain ⟨_, _, h0, h1, _, _, h4, _⟩ := facts _ h
      exact ready s t u h0 h1 h4 hu)
    (fun s a u h hp _ hu ha ne hq =>
      (steps ht s a (facts _ h) hp hq ne).resolve_right (fun x => x.2 u hu ha))

end Aravind
