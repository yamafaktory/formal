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

theorem leadsTo_of_wider {σ α : Type} {init : σ} {step : σ → α → σ}
    {p wider q : σ → Prop} {assumed : (Nat → α) → Prop}
    (within : ∀ s, Reachable init step s → p s → wider s)
    (h : leadsTo init step assumed wider q) : leadsTo init step assumed p q :=
  ⟨h.1, fun run fair n start => h.2 run fair n (within _ (reachable_states run n) start)⟩

open Classical in
noncomputable def bit (p : Prop) : Nat := if p then 1 else 0

end Temporal
namespace Temporal
theorem leadsTo_of_falling {σ α β ι : Type} {init : σ} {step : σ → α → σ}
    {p q : σ → Prop} {assumed : (Nat → α) → Prop} {less : β → β → Prop}
    (founded : WellFounded less) (groups : ι → α → Prop) (member : ι → Prop)
    (fairness : ∀ run, assumed run → ∀ i, member i → weak init step (groups i) run)
    (possible : ∃ run, assumed run) (μ : σ → β)
    (falls : ∀ s a, Reachable init step s → p s → ¬ q s → ¬ q (step s a) → step s a ≠ s →
      p (step s a) ∧ less (μ (step s a)) (μ s))
    (some_moves : ∀ s, Reachable init step s → p s → ¬ q s →
      ∃ i, member i ∧ enabled step (groups i) s) :
    leadsTo init step assumed p q := by
  refine leadsTo_of_helper (inv := Reachable init step) founded groups member fairness possible
    (fun _ r => r) μ (fun s i => enabled step (groups i) s) some_moves ?_ ?_
        (fun _ _ _ _ _ h => h) ?_
  · intro s a r hp hq hq'
    by_cases e : step s a = s
    · rw [e]; exact ⟨hp, .inr rfl⟩
    · exact ⟨(falls s a r hp hq hq' e).1, .inl (falls s a r hp hq hq' e).2⟩
  · intro s a i r hp hq hi hq'
    by_cases e : step s a = s
    · rw [e]; exact .inr hi
    · exact .inl (falls s a r hp hq hq' e).2
  · intro s a i r hp hq _ _ e hq'
    exact (falls s a r hp hq hq' e).2
end Temporal

set_option linter.all false
namespace SzymanskiFlag.Proof

def flags (s : State) : Prop :=
  ∀ u, (s.pc u = .idle → s.flag u = 0) ∧ (s.pc u = .door → s.flag u = 1) ∧
    (s.pc u = .stepping → s.flag u = 1) ∧ (s.pc u = .looking → s.flag u = 3) ∧
    (s.pc u = .backing → s.flag u = 3) ∧ (s.pc u = .waiting → s.flag u = 2) ∧
    (s.pc u = .raising → s.flag u = 2 ∨ s.flag u = 3) ∧ (s.pc u = .ordering → s.flag u = 4) ∧
    (s.pc u = .critical → s.flag u = 4) ∧ (s.pc u = .leaving → s.flag u = 4)

def below (s : State) : Prop :=
  ∀ u, s.pc u ≠ .idle → u < s.n

def noStep (s : State) : Prop :=
  ∀ u w, s.flag w = 4 ∨ s.pc w = .raising → s.pc u ≠ .stepping

def after (s : State) : Prop :=
  ∀ u w, u < w → (s.pc w = .critical ∨ s.pc w = .leaving) → s.flag u < 2

def follows (s : State) : Prop :=
  ∀ u w, s.flag u = 2 ∨ s.flag u = 3 → s.pc w ≠ .leaving

def held (s : State) : Prop :=
  ∀ u, s.pc u = .raising → s.flag u = 2 → ∃ w, s.pc w = .ordering ∨ s.pc w = .critical

def moving (s : State) : Prop :=
  ∀ u, (s.pc u = .waiting ∨ s.pc u = .backing) →
    ∃ w, s.pc w ≠ .idle ∧ s.pc w ≠ .waiting ∧ s.pc w ≠ .backing

def inv (s : State) : Prop :=
  flags s ∧ below s ∧ noStep s ∧ after s ∧ follows s ∧ held s ∧ moving s

set_option maxHeartbeats 1000000
theorem flags_step (s : State) (a : Action) (h_flags : flags s) : flags (step s a) := by
  unfold flags at *
  cases a <;> simp only [step, begun] <;> split <;> grind

theorem below_step (s : State) (a : Action) (h_below : below s) : below (step s a) := by
  unfold below at *
  cases a <;> simp only [step, begun] <;> split <;> grind

theorem noStep_step (s : State) (a : Action) (h_flags : flags s) (h_below : below s)
    (h_noStep : noStep s) (h_held : held s) : noStep (step s a) := by
  unfold flags below noStep held at *
  cases a <;> simp only [step, begun] <;> split <;> grind

theorem after_step (s : State) (a : Action) (h_flags : flags s) (h_below : below s)
    (h_noStep : noStep s) (h_after : after s) : after (step s a) := by
  unfold flags below noStep after at *
  cases a <;> simp only [step, begun] <;> split <;> grind

theorem follows_step (s : State) (a : Action) (h_flags : flags s) (h_below : below s)
    (h_noStep : noStep s) (h_after : after s) (h_follows : follows s) : follows (step s a) := by
  unfold flags below noStep after follows at *
  intro u w
  have a1 := h_after u w
  have f1 := h_flags u
  have f2 := h_flags w
  have n1 := h_noStep u w
  have o1 := h_follows u w
  clear h_after h_flags h_noStep h_follows
  have b1 := h_below u
  cases a
  case leave i =>
    simp only [step]; split
    · rename_i g; have g' := g.2.2 u; have g1 := g.2.1; clear g; grind
    · grind
  all_goals (simp only [step, begun]; split <;> grind)

theorem four_of (s : State) (h : flags s) (w : Nat) (e : s.flag w = 4) :
    s.pc w = .ordering ∨ s.pc w = .critical ∨ s.pc w = .leaving := by
  have := h w
  cases hw : s.pc w <;> simp_all

theorem held_step (s : State) (a : Action) (h_flags : flags s) (h_below : below s)
    (h_after : after s) (h_follows : follows s) (h_held : held s) : held (step s a) := by
  have h4 := four_of s h_flags
  unfold flags below after follows held at *
  cases a
  case leave i =>
    simp only [step]; split
    · rename_i g
      intro u hu hf
      by_cases e : u = i
      · subst e; simp at hu
      · simp only [e, if_false] at hu hf
        have a1 := h_after u i
        have g' := g.2.2 u (h_below u (by simp [hu]))
        have := g.2.1
        rcases Nat.lt_or_gt_of_ne e with lt | gt
        · have := a1 lt (.inl g.2.1); omega
        · have := g' gt; omega
    · exact h_held
  all_goals (simp only [step, begun]; split <;> grind)

theorem moving_step (s : State) (a : Action) (h_flags : flags s) (h_below : below s)
    (h_follows : follows s) (h_moving : moving s) : moving (step s a) := by
  unfold flags below follows moving at *
  cases a <;> simp only [step, begun] <;> split <;> grind

theorem inv_step (s : State) (a : Action) (h : inv s) : inv (step s a) := by
  obtain ⟨h_flags, h_below, h_noStep, h_after, h_follows, h_held, h_moving⟩ := h
  exact ⟨flags_step s a h_flags, below_step s a h_below, noStep_step s a h_flags h_below
      h_noStep h_held, after_step s a h_flags h_below h_noStep h_after, follows_step s a
          h_flags h_below h_noStep h_after h_follows, held_step s a h_flags h_below h_after
              h_follows h_held, moving_step s a h_flags h_below h_follows h_moving⟩

theorem inv_all (n : Nat) : Temporal.always (begun n) step inv :=
  Temporal.always_of_inductive (by simp
      [inv, flags, below, noStep, after, follows, held, moving, begun])
          (fun s a h => inv_step s a h)

open Temporal (bit total)

def own : Phase → Nat
  | .door => 7 | .stepping => 6 | .looking => 5 | .backing => 4 | .waiting => 3 | .raising => 2
  | .ordering => 1 | _ => 0

def closing : Phase → Nat
  | .stepping => 9 | .looking => 8 | .backing => 7 | .waiting => 6 | .raising => 5
  | .ordering => 4 | .critical => 3 | .leaving => 2 | .idle => 1 | .door => 0

def opening : Phase → Nat
  | .idle => 9 | .door => 8 | .stepping => 7 | .looking => 6 | .backing => 5 | .waiting => 4
  | .raising => 3 | .ordering => 2 | .critical => 1 | .leaving => 0

def late (s : State) : Prop :=
  ∃ u, s.pc u = .raising ∨ s.pc u = .ordering ∨ s.pc u = .critical ∨ s.pc u = .leaving

def four (s : State) : Prop := ∃ u, s.flag u = 4

def open_ (s : State) (t : Nat) : Prop :=
  ((s.pc t = .door ∨ s.pc t = .stepping) ∧ ¬ late s) ∨ (s.pc t = .waiting ∧ ¬ four s)

def stage (s : State) (t : Nat) : Prop :=
  ((s.pc t = .door ∨ s.pc t = .stepping) ∧ late s) ∨ (s.pc t = .waiting ∧ ¬ four s)

open Classical in
noncomputable def order (s : State) (t : Nat) (p : Phase) : Nat :=
  if open_ s t then opening p else closing p

noncomputable def rank (t : Nat) (s : State) : Nat × Nat × Nat :=
  (own (s.pc t), bit (stage s t), total (fun u => order s t (s.pc u)) s.n)

def waits (t : Nat) (s : State) : Prop := s.pc t ≠ .idle ∧ s.pc t ≠ .critical ∧ s.pc t ≠ .leaving

abbrev less : Nat × Nat × Nat → Nat × Nat × Nat → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))

theorem less_total {s s' : State} {t i : Nat} (hn : s'.n = s.n) (hi : i < s.n)
    (hp : s'.pc t = s.pc t)
    (hs : (stage s t ∧ ¬ stage s' t) ∨ ((stage s' t ↔ stage s t) ∧ (open_ s' t ↔ open_ s t) ∧
      (∀ u, u ≠ i → s'.pc u = s.pc u) ∧ order s t (s'.pc i) < order s t (s.pc i))) :
    less (rank t s') (rank t s) := by
  unfold rank less
  rw [hp, hn]
  refine Prod.Lex.right _ ?_
  rcases hs with ⟨h, h'⟩ | ⟨h, ho, same, lt⟩
  · refine Prod.Lex.left _ _ ?_
    simp [bit, h, h']
  · rw [show stage s' t = stage s t from propext h]
    refine Prod.Lex.right _ ?_
    have e : ∀ p, order s' t p = order s t p := fun p => by
      unfold order; rw [show open_ s' t = open_ s t from propext ho]
    simp only [e]
    refine Temporal.total_lt (i := i) (fun u => ?_) lt (Nat.le_of_lt hi)
    by_cases hu : u = i
    · subst hu; exact Nat.le_of_lt lt
    · rw [same u hu]; exact Nat.le_refl _

theorem shut (s : State) (h : inv s) (hc : late s ∨ four s ∨ ∃ u, 3 ≤ s.flag u) :
    ∃ j, j < s.n ∧ 3 ≤ s.flag j := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have key : ∃ u, 3 ≤ s.flag u := by
    rcases hc with ⟨u, hu⟩ | ⟨u, hu⟩ | hu
    · have f := h1 u
      rcases hu with hu | hu | hu | hu
      · rcases f.2.2.2.2.2.2.1 hu with e | e
        · obtain ⟨w, hw⟩ := h6 u hu e
          have g := h1 w
          rcases hw with hw | hw
          · exact ⟨w, by have := g.2.2.2.2.2.2.2.1 hw; omega⟩
          · exact ⟨w, by have := g.2.2.2.2.2.2.2.2.1 hw; omega⟩
        · exact ⟨u, by omega⟩
      · exact ⟨u, by have := f.2.2.2.2.2.2.2.1 hu; omega⟩
      · exact ⟨u, by have := f.2.2.2.2.2.2.2.2.1 hu; omega⟩
      · exact ⟨u, by have := f.2.2.2.2.2.2.2.2.2 hu; omega⟩
    · exact ⟨u, by omega⟩
    · exact hu
  obtain ⟨u, hu⟩ := key
  exact ⟨u, h2 u (fun e => by have := (h1 u).1 e; omega), hu⟩

theorem falls (t : Nat) (s s' : State) (a : Action) (h : inv s) (hw : waits t s)
    (hq : s'.pc t ≠ .critical) (hs' : s' = step s a) (ne : step s a ≠ s) :
    waits t s' ∧ less (rank t s') (rank t s) := by
  have hshut := shut s h
  have h4of := four_of s h.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have ht := h2 t hw.1
  cases a with
  | start n => 
    have : s.n ≠ 0 := fun e => by rw [e] at ht; exact Nat.not_lt_zero _ ht
    exact absurd (by simp [step, this]) ne
  | _ i =>
    simp only [step] at hs' ne
    split at hs'
    case isFalse g => exact absurd (ite_eq_right g) ne
    case isTrue g =>
      by_cases e : i = t
      · subst e
        refine ⟨by subst hs'; simp_all [waits], ?_⟩
        refine Prod.Lex.left _ _ ?_
        subst hs'
        simp_all [own, waits]
      · have hp : s'.pc t = s.pc t := by subst hs'; simp [Ne.symm e]
        have hn : s'.n = s.n := by subst hs'; rfl
        refine ⟨by simpa [waits, hp] using hw, less_total hn g.1 hp ?_⟩
        have same : ∀ u, u ≠ i → s'.pc u = s.pc u := by subst hs'; intro u hu; simp [hu]
        have hf : ∀ u, u ≠ i → s'.flag u = s.flag u := by
          subst hs'; intro u hu; simp [hu]
        have ft := h1 t
        have fi := h1 i
        have o5 := h5 t i
        clear h1 h3 h4 h5 h6 h7
        rcases Classical.em (s.pc t = .door ∨ s.pc t = .stepping) with c | c
        · by_cases l : late s
          · by_cases l' : late s'
            · right
              have o : ¬ open_ s t := by simp only [open_]; grind
              have o' : ¬ open_ s' t := by simp only [open_, hp]; grind
              refine ⟨by simp only [stage, hp]; grind, by simp [o, o'], same, ?_⟩
              simp only [order, o, if_false]
              have := hshut (.inl l)
              subst hs'
              simp [g.2, closing]
              try grind
            · left; exact ⟨.inl ⟨c, l⟩, by simp only [stage, hp]; grind⟩
          · have l' : ¬ late s' := by
              rintro ⟨u, hu⟩
              apply l
              by_cases e' : u = i
              · subst e'
                subst hs'
                simp at hu
                try exact ⟨u, by grind⟩
                try (obtain ⟨j, hj, e4⟩ := g.2.2; exact ⟨j, by have := h4of j e4; grind⟩)
                try (exfalso; have := g.2.2 t ht; grind)
              · exact ⟨u, by rw [← same u e']; exact hu⟩
            right
            have o : open_ s t := .inl ⟨c, l⟩
            have o' : open_ s' t := .inl ⟨by rw [hp]; exact c, l'⟩
            refine ⟨by simp only [stage, hp]; grind, by simp [o, o'], same, ?_⟩
            simp only [order, o, if_true]
            have nl : ¬ (s.pc i = .raising ∨ s.pc i = .ordering ∨ s.pc i = .critical ∨
                s.pc i = .leaving) :=
              fun x => l ⟨i, x⟩
            subst hs'
            simp [g.2, opening] at nl ⊢
        · by_cases w : s.pc t = .waiting
          · by_cases l : four s
            · have l' : four s' := by
                obtain ⟨x, hx⟩ := l
                have := h4of x hx
                by_cases e' : x = i
                · subst e'
                  subst hs'
                  refine ⟨x, ?_⟩
                  grind
                · exact ⟨x, by rw [hf x e']; exact hx⟩
              right
              have o : ¬ open_ s t := by simp only [open_]; grind
              have o' : ¬ open_ s' t := by simp only [open_, hp]; grind
              refine ⟨by simp only [stage, hp]; grind, by simp [o, o'], same, ?_⟩
              simp only [order, o, if_false]
              have := hshut (.inr (.inl l))
              subst hs'
              simp [g.2, closing]
              try grind
            · by_cases l' : four s'
              · left; exact ⟨.inr ⟨w, l⟩, by simp only [stage, hp]; grind⟩
              · right
                have o : open_ s t := .inr ⟨w, l⟩
                have o' : open_ s' t := .inr ⟨by rw [hp]; exact w, l'⟩
                refine ⟨by simp only [stage, hp]; grind, by simp [o, o'], same, ?_⟩
                simp only [order, o, if_true]
                have nl : s.flag i ≠ 4 := fun x => l ⟨i, x⟩
                have ng : ¬ ∃ j, j < s.n ∧ s.flag j = 4 := fun ⟨j, _, x⟩ => l ⟨j, x⟩
                subst hs'
                simp [g.2, opening]
                try grind
          · right
            have o : ¬ open_ s t := by simp only [open_]; grind
            have o' : ¬ open_ s' t := by simp only [open_, hp]; grind
            refine ⟨by simp only [stage, hp]; grind, by simp [o, o'], same, ?_⟩
            simp only [order, o, if_false]
            have := hshut (by
              by_cases r : s.pc t = .raising
              · exact .inl ⟨t, .inl r⟩
              · refine .inr (.inr ⟨t, ?_⟩)
                have := hw.1; have := hw.2.1; have := hw.2.2
                cases hc : s.pc t <;> simp_all)
            subst hs'
            simp [g.2, closing]
            try grind

theorem able {s : State} {i : Nat} (a : Action) (hi : i < s.n) (hm : moves i a)
    (ne : (step s a).pc i ≠ s.pc i) : ∃ i, i < s.n ∧ Temporal.enabled step (moves i) s :=
  ⟨i, hi, a, hm, fun e => ne (by rw [e])⟩

theorem some_moves (t : Nat) (s : State) (h : inv s) (hw : waits t s) :
    ∃ i, i < s.n ∧ Temporal.enabled step (moves i) s := by
  have h4of := four_of s h.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  apply Classical.byContradiction
  intro none
  have below : ∀ {u}, s.pc u ≠ .idle → u < s.n := fun {u} => h2 u
  have a1 : ∀ u, s.pc u ≠ .stepping := fun u e => by
    have hu : u < s.n := below (by simp [e])
    exact none (able (i := u) (.stand u) hu (by simp [moves]) (by simp [step, e, hu]))
  have a2 : ∀ u, s.pc u ≠ .looking := fun u e => by
    have hu : u < s.n := below (by simp [e])
    by_cases x : ∃ j, j < s.n ∧ s.flag j = 1
    · exact none (able (i := u) (.some u) hu (by simp [moves]) (by simp [step, e, hu, x]))
    · refine none (able (i := u) (.none u) (below (by simp [e])) (by simp [moves]) ?_)
      have y : ∀ j, j < s.n → s.flag j ≠ 1 := fun j hj z => x ⟨j, hj, z⟩
      simp only [step]; rw [ite_eq_left ⟨below (by simp [e]), e, y⟩]; simp [e]
  have a3 : ∀ u, s.pc u ≠ .backing := fun u e => by
    have hu : u < s.n := below (by simp [e])
    exact none (able (i := u) (.back u) hu (by simp [moves]) (by simp [step, e, hu]))
  have a4 : ∀ u, s.pc u ≠ .raising := fun u e => by
    have hu : u < s.n := below (by simp [e])
    exact none (able (i := u) (.raise u) hu (by simp [moves]) (by simp [step, e, hu]))
  have a5 : ∀ u, s.pc u ≠ .leaving := fun u e => by
    have hu : u < s.n := below (by simp [e])
    exact none (able (i := u) (.finish u) hu (by simp [moves]) (by simp [step, e, hu]))
  have inside : ∀ {j}, 1 ≤ s.flag j → j < s.n := fun {j} hj =>
    below (fun e => by have := (h1 j).1 e; omega)
  by_cases f : four s
  · obtain ⟨w, hf⟩ := f
    have a6 : ∀ u, s.pc u ≠ .waiting := fun u e =>
      none (able (i := u) (.follow u) (below (by simp [e])) (by simp [moves]) (by
        simp only [step]; rw [ite_eq_left ⟨below (by simp [e]), e, w, inside
            (by omega), hf⟩]; simp [e]))
    obtain ⟨i, hi, least⟩ := Temporal.least (p := fun u => s.flag u = 4) id ⟨w, hf⟩
    have low : ∀ j, s.flag j < 2 ∨ s.flag j = 4 := fun j => by
      have f := h1 j; have := a1 j; have := a2 j; have := a3 j; have := a4 j; have := a6 j
      cases hc : s.pc j <;> simp_all
    have hn : i < s.n := inside (by omega)
    rcases h4of i hi with c | c | c
    · refine none (able (i := i) (.enter i) hn (by simp [moves]) ?_)
      have y : ∀ j, j < i → s.flag j < 2 := fun j hj => (low j).resolve_right fun x => by
        have := least j x; simp at this; omega
      simp only [step]; rw [ite_eq_left ⟨hn, c, y⟩]; simp [c]
    · refine none (able (i := i) (.leave i) hn (by simp [moves]) ?_)
      have y : ∀ j, j < s.n → i < j → s.flag j < 2 ∨ 3 < s.flag j := fun j _ _ => by
        have := low j; omega
      simp only [step]; rw [ite_eq_left ⟨hn, c, y⟩]; simp [c]
    · exact a5 i c
  · have a7 : ∀ u, s.pc u ≠ .door := fun u e => by
      refine none (able (i := u) (.pass u) (below (by simp [e])) (by simp [moves]) ?_)
      have y : ∀ j, j < s.n → s.flag j < 3 := fun j _ => by
        have f' := h1 j; have := a2 j; have := a3 j; have := a4 j
        have n4 : s.flag j ≠ 4 := fun x => f ⟨j, x⟩
        cases hc : s.pc j <;> simp_all
      simp only [step]; rw [ite_eq_left ⟨below (by simp [e]), e, y⟩]; simp [e]
    have only : ∀ u, s.pc u = .idle ∨ s.pc u = .waiting := fun u => by
      have f' := h1 u; have := a1 u; have := a2 u; have := a3 u; have := a4 u; have := a5 u
      have := a7 u
      have n4 : s.flag u ≠ 4 := fun x => f ⟨u, x⟩
      cases hc : s.pc u <;> simp_all
    have wt : s.pc t = .waiting := (only t).resolve_left hw.1
    obtain ⟨w, w1, w2, _⟩ := h7 t (.inl wt)
    exact (only w).elim w1 w2

theorem _root_.SzymanskiFlag.served.holds : served := by
  intro n t ht
  have all := inv_all n
  have low : ∀ s, Temporal.Reachable (begun n) step s → s.n = n := by
    have hn : 0 < n := by omega
    refine Temporal.always_of_inductive rfl (fun s a h => ?_)
    cases a <;> simp only [step, begun] <;> split <;> first | exact h | omega
  suffices k : Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (waits t) (fun s => s.pc t = .critical) from
    Temporal.leadsTo_of_wider (fun s _ hp => by simp [waits, show s.pc t = .door from hp]) k
  refine Temporal.leadsTo_of_falling (less := less)
    (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, Nat.lt_wfRel.wf⟩)).wf
    moves (· < n) (fun run h i hi => h i hi) ?_ (rank t) ?_ ?_
  · obtain ⟨run, h⟩ := @Temporal.strong_possible State Action ⟨.start 0⟩ (begun n) step moves
    exact ⟨run, fun u _ => Temporal.weak_of_strong (h u)⟩
  · intro s a r hp _ hq ne
    exact falls t s _ a (all s r) hp hq rfl ne
  · intro s r hp _
    obtain ⟨i, hi, e⟩ := some_moves t s (all s r) hp
    exact ⟨i, by rw [low s r] at hi; exact hi, e⟩


end SzymanskiFlag.Proof
