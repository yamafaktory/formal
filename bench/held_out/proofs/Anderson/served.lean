namespace Temporal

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

theorem bit_lt {a b : Prop} : bit a < bit b ↔ ¬ a ∧ b := by
  unfold bit; by_cases a <;> by_cases b <;> simp_all

theorem bit_eq {a b : Prop} : bit a = bit b ↔ (a ↔ b) := by
  unfold bit; by_cases a <;> by_cases b <;> simp_all

theorem lex_lt {β γ : Type} {l : β → β → Prop} {m : γ → γ → Prop} {a c : β} {b d : γ} :
    Prod.Lex l m (a, b) (c, d) ↔ l a c ∨ a = c ∧ m b d := by
  simp [Prod.lex_def]

open Classical in
noncomputable def atHelper (c : Nat → Prop) (f : Nat → Nat) : Nat :=
  if h : ∃ u, c u then f (Classical.choose h) else 0

theorem atHelper_eq {c : Nat → Prop} {f : Nat → Nat} {u : Nat} (h : c u)
    (one : ∀ v, c v → v = u) : atHelper c f = f u := by
  have some : ∃ u, c u := ⟨u, h⟩
  unfold atHelper
  rw [dif_pos some, one _ (Classical.choose_spec some)]

end Temporal

namespace Anderson.Proof

/-- Threads below `n` that fill `n` places leave no thread below `n` without one. -/
theorem all_of_filled {n : Nat} {P : Nat → Prop} {place : Nat → Nat}
    (filled : ∀ k, k < n → ∃ u, u < n ∧ P u ∧ place u = k) : ∀ i, i < n → P i := by
  intro i hi
  apply Classical.byContradiction
  intro no
  have sub : ∀ k ∈ List.range n, k ∈ ((List.range n).erase i).map place := by
    intro k hk
    obtain ⟨u, hu, pu, e⟩ := filled k (List.mem_range.mp hk)
    refine List.mem_map.mpr ⟨u, ?_, e⟩
    refine (List.mem_erase_of_ne ?_).mpr (List.mem_range.mpr hu)
    intro same; exact no (same ▸ pu)
  have := List.nodup_range.length_le_of_subset sub
  rw [List.length_map, List.length_erase_of_mem (List.mem_range.mpr hi), List.length_range] at this
  omega

def busy (s : State) (u : Nat) : Prop := s.pc u ≠ .idle
def at_ (n k i : Nat) : Nat := if k + i < n then k + i else k + i - n

structure Inv (s : State) (k m : Nat) : Prop where
  size : 0 < s.n
  front : k < s.n
  most : m ≤ s.n
  next : s.next = at_ s.n k m
  below : ∀ u, busy s u → u < s.n
  held : ∀ i, i < m → ∃ u, busy s u ∧ s.slot u = at_ s.n k i
  only : ∀ u, busy s u → ∃ i, i < m ∧ s.slot u = at_ s.n k i
  apart : ∀ u v, busy s u → busy s v → s.slot u = s.slot v → u = v
  first : (s.may k = 1 ∧ ∀ u, s.pc u ≠ .critical) ∨
    (s.may k ≠ 1 ∧ ∃ c, s.pc c = .critical ∧ s.slot c = k ∧ ∀ u, s.pc u = .critical → u = c)
  others : ∀ j, j ≠ k → s.may j ≠ 1

theorem at_inj {n k i j : Nat} (_ : k < n) (hi : i < n) (hj : j < n) (e : at_ n k i = at_ n k j) :
    i = j := by unfold at_ at e; split at e <;> split at e <;> omega

theorem room {s : State} {k m i : Nat} (h : Inv s k m) (hi : i < s.n) (idle : s.pc i = .idle) :
    m < s.n := by
  apply Classical.byContradiction
  intro no
  have full : m = s.n := by have := h.most; omega
  have := all_of_filled (n := s.n) (P := busy s) (place := s.slot) (by
    intro j hj
    have hk := h.front
    obtain ⟨u, b, e⟩ := h.held (if k ≤ j then j - k else j + s.n - k) (by split <;> omega)
    refine ⟨u, h.below u b, b, ?_⟩
    rw [e]; unfold at_; split <;> split <;> omega) i hi
  exact this idle

theorem asks {s : State} {k m i : Nat} (h : Inv s k m) (hi : i < s.n) (idle : s.pc i = .idle) :
    Inv (step s (.ask i)) k (m + 1) := by
  have hm := room h hi idle
  have hk := h.front
  have fresh : ∀ u, busy s u → s.slot u ≠ s.next := by
    intro u b e
    obtain ⟨j, hj, ej⟩ := h.only u b
    rw [e, h.next] at ej
    have := at_inj hk hm (by omega) ej
    omega
  have hn := h.next
  simp only [step, hi, idle, and_self, ite_true]
  constructor <;> simp only [busy] at *
  · exact h.size
  · exact hk
  · omega
  · rw [hn]; unfold at_; split <;> split <;> (try split) <;> omega
  · intro u b; by_cases e : u = i
    · omega
    · exact h.below u (by simpa [e, busy] using b)
  · intro j hj
    by_cases last : j = m
    · exact ⟨i, by simp, by simp [hn, last]⟩
    · obtain ⟨u, b, e⟩ := h.held j (by omega)
      have ne : u ≠ i := fun same => b (same ▸ idle)
      exact ⟨u, by simpa [ne, busy] using b, by simpa [ne] using e⟩
  · intro u b; by_cases e : u = i
    · exact ⟨m, by omega, by simp [e, hn]⟩
    · obtain ⟨j, hj, ej⟩ := h.only u (by simpa [e, busy] using b)
      exact ⟨j, by omega, by simpa [e] using ej⟩
  · intro u v bu bv; have := h.apart u v; have := fresh u; have := fresh v; grind [busy]
  · have := h.first; grind
  · exact h.others

theorem enters {s : State} {k m i : Nat} (h : Inv s k m) (hi : i < s.n) (w : s.pc i = .waiting)
    (o : s.may (s.slot i) = 1) : Inv (step s (.enter i)) k m := by
  have at_k : s.slot i = k := Classical.byContradiction fun ne => h.others _ ne o
  obtain ⟨a, b, c, d, e, f, g, x, y, z⟩ := h
  simp only [step, hi, w, o, and_self, ite_true]
  constructor <;> simp only [busy] at * <;> try assumption
  all_goals grind

theorem leaves {s : State} {k m i : Nat} (h : Inv s k m) (hi : i < s.n) (w : s.pc i = .critical) :
    Inv (step s (.leave i)) (if k + 1 = s.n then 0 else k + 1) (m - 1) ∧ 0 < m := by
  have hk := h.front
  have at_k : s.slot i = k := by have := h.first; grind
  have pos : 0 < m := by obtain ⟨j, hj, _⟩ := h.only i (by simp [busy, w]); omega
  refine ⟨?_, pos⟩
  have hm := h.most
  have shift : ∀ j, at_ s.n (if k + 1 = s.n then 0 else k + 1) j = at_ s.n k (j + 1) ∨ s.n ≤ j := by
    intro j; unfold at_; split <;> split <;> (try split) <;> omega
  have zero : at_ s.n k 0 = k := by unfold at_; simp [hk]
  simp only [step, hi, w, and_self, ite_true, at_k]
  constructor <;> simp only [busy] at *
  · exact h.size
  · split <;> omega
  · omega
  · have t := shift (m - 1)
    rw [show m - 1 + 1 = m by omega] at t
    exact h.next.trans (t.resolve_right (by omega)).symm
  · intro u b
    have ne : u ≠ i := by intro same; simp [same] at b
    exact h.below u (by simpa [ne, busy] using b)
  · intro j hj
    obtain ⟨u, b, e⟩ := h.held (j + 1) (by omega)
    have := shift j
    have ne : u ≠ i := by
      intro same; subst same
      have := at_inj hk (by omega) (by omega) (zero.trans (at_k.symm.trans e)); omega
    exact ⟨u, by simpa [ne, busy] using b, by grind⟩
  · intro u b
    have ne : u ≠ i := by intro same; simp [same] at b
    obtain ⟨j, hj, e⟩ := h.only u (by simpa [ne, busy] using b)
    have nz : j ≠ 0 := by
      intro z; subst z
      exact ne (h.apart u i (by simpa [ne, busy] using b) (by simp [busy, w])
        (by rw [e, zero, at_k]))
    have := shift (j - 1)
    exact ⟨j - 1, by omega, by rw [e]; rcases this with t | t; · rw [t]; congr 1; omega
                               · omega⟩
  · have := h.apart; grind [busy]
  · left; have := h.first; grind
  · have := h.others; have := h.first; grind

/-- How far the place of `t` is from the front. -/
def far (n k p : Nat) : Nat := if k ≤ p then p - k else p + n - k

theorem starts {n : Nat} (hn : 0 < n) : Inv (begun n) 0 0 := by
  constructor <;> simp [begun, busy, at_, hn]

theorem reached {n : Nat} (hn : 0 < n) : ∀ s, Temporal.Reachable (begun n) step s →
    s.n = n ∧ ∃ k m, Inv s k m := by
  intro s r
  induction r with
  | start => exact ⟨rfl, 0, 0, starts hn⟩
  | @next s a _ ih =>
    obtain ⟨size, k, m, h⟩ := ih
    cases a with
    | start j => simp only [step]; split
                 · omega
                 · exact ⟨size, k, m, h⟩
    | ask i =>
      by_cases g : i < s.n ∧ s.pc i = .idle
      · exact ⟨by simp only [step]; split <;> exact size, k, m + 1, asks h g.1 g.2⟩
      · simp only [step, if_neg g]; exact ⟨size, k, m, h⟩
    | enter i =>
      by_cases g : i < s.n ∧ s.pc i = .waiting ∧ s.may (s.slot i) = 1
      · exact ⟨by simp only [step]; split <;> exact size, k, m, enters h g.1 g.2.1 g.2.2⟩
      · simp only [step, if_neg g]; exact ⟨size, k, m, h⟩
    | leave i =>
      by_cases g : i < s.n ∧ s.pc i = .critical
      · exact ⟨by simp only [step]; split <;> exact size, _, _, (leaves h g.1 g.2).1⟩
      · simp only [step, if_neg g]; exact ⟨size, k, m, h⟩

/-- The front place: the open one, or the one of the thread inside. -/
def front (s : State) (k : Nat) : Prop := s.may k = 1 ∨ ∃ u, s.pc u = .critical ∧ s.slot u = k

theorem front_eq {s : State} {k m j : Nat} (h : Inv s k m) (f : front s j) : j = k := by
  have := h.first; have := h.others; unfold front at f; grind

open Classical in
noncomputable def rank (t : Nat) (s : State) : Nat × Nat :=
  (Temporal.atHelper (front s) (fun k => far s.n k (s.slot t)),
    Temporal.bit (¬ ∃ u, s.pc u = .critical))

theorem rank_eq {s : State} {k m : Nat} (h : Inv s k m) (t : Nat) :
    rank t s = (far s.n k (s.slot t), Temporal.bit (¬ ∃ u, s.pc u = .critical)) := by
  have f : front s k := by have := h.first; unfold front; grind
  unfold rank
  rw [Temporal.atHelper_eq f (fun j hj => front_eq h hj)]

def less := Prod.Lex (· < · : Nat → Nat → Prop) (· < · : Nat → Nat → Prop)

theorem far_drops {n k p : Nat} (hk : k < n) (hp : p < n) (ne : p ≠ k) :
    far n (if k + 1 = n then 0 else k + 1) p < far n k p := by
  unfold far; split <;> split <;> split <;> omega

/-- A step keeps the wait of `t`. It lowers the rank, or it is one of a thread that asks. -/
theorem goes {s : State} {k m t : Nat} (h : Inv s k m) (a : Action) (hp : s.pc t = .waiting)
    (hq : (step s a).pc t ≠ .critical) :
    (step s a).pc t = .waiting ∧ (less (rank t (step s a)) (rank t s) ∨
      (rank t (step s a) = rank t s ∧ (step s a = s ∨ ∃ i, a = .ask i) ∧
        ∀ u, busy s u ∧ front s (s.slot u) →
          busy (step s a) u ∧ front (step s a) ((step s a).slot u))) := by
  have bt : busy s t := by simp [busy, hp]
  cases a with
  | start j =>
    have : s.n ≠ 0 := by have := h.size; omega
    simp only [step, if_neg this]; exact ⟨hp, .inr (by simp)⟩
  | ask i =>
    by_cases g : i < s.n ∧ s.pc i = .idle
    · have next := asks h g.1 g.2
      have ne : t ≠ i := by intro e; simp [e, g.2] at hp
      have pt : (step s (.ask i)).pc t = .waiting := by simp [step, g, ne, hp]
      refine ⟨pt, .inr ⟨?_, .inr ⟨i, rfl⟩, ?_⟩⟩
      · rw [rank_eq next, rank_eq h]
        have : (∃ u, (step s (.ask i)).pc u = .critical) ↔ ∃ u, s.pc u = .critical := by
          simp only [step, if_pos g]; grind
        simp only [this]
        simp [step, g, ne]
      · intro u ⟨b, f⟩
        have ne : u ≠ i := by intro e; exact b (e ▸ g.2)
        simp only [step, if_pos g, busy, front, ne, if_false] at *
        grind
    · simp only [step, if_neg g]; exact ⟨hp, .inr (by simp)⟩
  | enter i =>
    by_cases g : i < s.n ∧ s.pc i = .waiting ∧ s.may (s.slot i) = 1
    · have next := enters h g.1 g.2.1 g.2.2
      have ne : t ≠ i := by intro e; subst e; simp [step, g] at hq
      refine ⟨by simp [step, g, ne, hp], .inl ?_⟩
      rw [rank_eq next, rank_eq h]
      have none : ∀ u, s.pc u ≠ .critical := by
        have := h.first; have := h.others; grind
      have some_ : ∃ u, (step s (.enter i)).pc u = .critical := ⟨i, by simp [step, g]⟩
      have same : (step s (.enter i)).slot t = s.slot t ∧ (step s (.enter i)).n = s.n := by
        simp [step, g]
      rw [same.1, same.2]
      exact .right _ (by rw [Temporal.bit_lt]; simp [none, some_])
    · simp only [step, if_neg g]; exact ⟨hp, .inr (by simp)⟩
  | leave i =>
    by_cases g : i < s.n ∧ s.pc i = .critical
    · have next := (leaves h g.1 g.2).1
      have ne : t ≠ i := by intro e; simp [e, g.2] at hp
      refine ⟨by simp [step, g, ne, hp], .inl ?_⟩
      have at_k : s.slot i = k := by have := h.first; grind
      have off : s.slot t ≠ k := fun e =>
        ne (h.apart t i bt (by simp [busy, g.2]) (e.trans at_k.symm))
      have low : s.slot t < s.n := by
        obtain ⟨j, hj, e⟩ := h.only t bt
        have := h.front; have := h.most; rw [e]; unfold at_; split <;> omega
      rw [rank_eq next, rank_eq h]
      have same : (step s (.leave i)).slot t = s.slot t ∧ (step s (.leave i)).n = s.n := by
        simp [step, g]
      rw [same.1, same.2]
      exact .left _ _ (far_drops h.front low off)
    · simp only [step, if_neg g]; exact ⟨hp, .inr (by simp)⟩

theorem _root_.Anderson.served.holds : Anderson.served := by
  intro n t ht
  have hn : 0 < n := Nat.zero_lt_of_lt ht
  refine Temporal.leadsTo_of_helper (inv := Temporal.Reachable (begun n) step) (less := less)
    (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, Nat.lt_wfRel.wf⟩).wf (fun u => moves u) (· < n)
    (fun run hr => hr)
    (by obtain ⟨run, h⟩ := @Temporal.strong_possible State Action ⟨.ask 0⟩ (begun n) step
          (fun u => moves u)
        exact ⟨run, fun u _ => Temporal.weak_of_strong (h u)⟩)
    (fun _ r => r) (rank t) (fun s u => busy s u ∧ front s (s.slot u)) ?_ ?_ ?_ ?_ ?_
  · intro s r hp _
    obtain ⟨size, k, m, h⟩ := reached hn s r
    have pos : 0 < m := by obtain ⟨j, hj, _⟩ := h.only t (by simp [busy, hp]); omega
    obtain ⟨u, b, e⟩ := h.held 0 pos
    have zero : at_ s.n k 0 = k := by unfold at_; simp [h.front]
    refine ⟨u, size ▸ h.below u b, b, ?_⟩
    have := h.first; unfold front; rw [e, zero]; grind
  · intro s a r hp _ hq
    obtain ⟨_, k, m, h⟩ := reached hn s r
    obtain ⟨w, c⟩ := goes h a hp hq
    exact ⟨w, c.imp id (·.1)⟩
  · intro s a u r hp _ hu hq
    obtain ⟨_, k, m, h⟩ := reached hn s r
    exact (goes h a hp hq).2.imp id (·.2.2 u hu)
  · intro s u r hp _ ⟨b, f⟩
    obtain ⟨_, k, m, h⟩ := reached hn s r
    have at_k := front_eq h f
    have low := h.below u b
    cases c : s.pc u with
    | idle => exact absurd c b
    | critical =>
      exact ⟨.leave u, .inr (.inr rfl), fun e => by
        have := congrArg (·.pc u) e; simp [step, low, c] at this⟩
    | waiting =>
      have o : s.may (s.slot u) = 1 := by
        rcases h.first with ⟨o, _⟩ | ⟨_, d, dc, ds, _⟩
        · rw [at_k]; exact o
        · have := h.apart u d b (by simp [busy, dc]) (at_k.trans ds.symm)
          rw [this, dc] at c; simp at c
      exact ⟨.enter u, .inr (.inl rfl), fun e => by
        have := congrArg (·.pc u) e; simp [step, low, c, o] at this⟩
  · intro s a u r hp _ ⟨b, _⟩ ha hne hq
    obtain ⟨_, k, m, h⟩ := reached hn s r
    rcases (goes h a hp hq).2 with l | ⟨_, e | ⟨i, e⟩, _⟩
    · exact l
    · exact absurd e hne
    · subst e
      have : i = u := by simpa [moves] using ha
      subst this
      exact absurd (by simp only [step]; rw [if_neg (fun g => b g.2)]) hne

end Anderson.Proof
