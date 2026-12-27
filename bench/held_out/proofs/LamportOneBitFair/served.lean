namespace Temporal

def ordered (b : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ordered b f n * b + f n

theorem ordered_lt {b : Nat} {f g : Nat → Nat} {i : Nat} (falls : g i < f i)
    (below : ∀ u, u < i → g u = f u) (small : ∀ u, g u < b) :
    ∀ {n : Nat}, i < n → ordered b g n < ordered b f n
  | n + 1, h => by
    simp only [ordered]
    by_cases e : i = n
    · subst e
      have same : ∀ m, m ≤ i → ordered b g m = ordered b f m := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro le
          simp only [ordered]
          rw [ih (by omega), below m (by omega)]
      rw [same i (Nat.le_refl i)]
      omega
    · have less := ordered_lt falls below small (n := n) (by omega)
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

namespace LamportOneBitFair

def below (s : State) : Prop := (∀ u, s.pc u ≠ .idle → u < s.n) ∧ (0 < s.n → s.turn < s.n)

def flags (s : State) : Prop :=
  ∀ u, s.flag u = true ↔ s.pc u ≠ .idle ∧ s.pc u ≠ .gate ∧ s.pc u ≠ .raising ∧ s.pc u ≠ .waiting

def wants (s : State) : Prop :=
  ∀ u, s.want u = false ↔ s.pc u = .idle ∨ s.pc u = .testing ∨ s.pc u = .turning ∨ s.pc u = .lowering

def seens (s : State) : Prop := ∀ u, (s.pc u = .backing ∨ s.pc u = .waiting) → s.seen u < u

def inside (p : Phase) : Prop := p = .critical ∨ p = .testing ∨ p = .turning ∨ p = .lowering

def apart (s : State) : Prop :=
  ∀ u w, u < w → inside (s.pc u) → ¬ (s.pc w = .settled ∨ inside (s.pc w))

def turns (s : State) : Prop := ∃ u, u < s.n ∧ s.pc u = .turning

instance : Decidable (turns s) := by unfold turns; infer_instance

def next (s : State) : Nat := if turns s then (if s.turn + 1 = s.n then 0 else s.turn + 1) else s.turn

def held (s : State) : Nat :=
  if s.pc (next s) = .testing then 0
  else if s.want (next s) = false then 3
  else if s.pc (next s) = .gate then 2 else 1

def value (shut : Bool) (clear : Bool) : Phase → Nat
  | .lowering => if shut then 3 else 14
  | .idle => if shut then 2 else 13
  | .gate => if shut then 1 else 12
  | .backing => if clear then 11 else 7
  | .waiting => if clear then 10 else 6
  | .raising => 9
  | .checking => 8
  | .settled => 5
  | .critical => 4
  | .testing => if shut then 4 else 3
  | .turning => if shut then 0 else 15

def value' (s : State) (u : Thread) : Nat :=
  2 * value (!(decide (turns s)) && s.want s.turn) (!(s.flag (s.seen u))) (s.pc u) +
    (if s.pc u = .critical then 1 else 0)

def dist (t : Nat) (s : State) : Nat := if next s ≤ t then t - next s else t + s.n - next s

theorem next_lt (s : State) (h0 : below s) (hn : 0 < s.n) : next s < s.n := by
  have := h0.2 hn
  unfold next; split
  · split <;> omega
  · exact this

theorem next_turns (s : State) (hn : 0 < s.n) (k : turns s) : next s ≠ s.turn ∨ s.n = 1 := by
  unfold next; rw [if_pos k]; split <;> omega

theorem next_quiet (s : State) (k : ¬ turns s) : next s = s.turn := by unfold next; rw [if_neg k]

theorem next_same (s s2 : State) (tu : turns s2 ↔ turns s) (n : s2.n = s.n) (r : s2.turn = s.turn) :
    next s2 = next s := by
  unfold next; rw [n, r]
  by_cases k : turns s
  · rw [if_pos k, if_pos (tu.2 k)]
  · rw [if_neg k, if_neg fun x => k (tu.1 x)]

theorem alone_in (s : State) (i u : Nat) (h4 : apart s) (a : inside (s.pc i)) (b : inside (s.pc u)) : u = i := by
  rcases Nat.lt_trichotomy i u with e | e | e
  · exact (h4 i u e a (.inr b)).elim
  · exact e.symm
  · exact (h4 u i e b (.inr a)).elim

theorem found_down (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.found i)) (hp : s.want t = true) (hn : t < s.n)
    (ne : s2 ≠ s) : dist t s2 < dist t s := by
  have g : i < s.n ∧ s.pc i = .testing ∧ s.want s.turn = false := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have k : ¬ turns s := by
    rintro ⟨u, hu, w⟩
    have := alone_in s i u h4 (by simp [inside, g.2.1]) (by simp [inside, w])
    subst this; rw [g.2.1] at w; cases w
  have k2 : turns s2 := ⟨i, by rw [hs]; exact g.1, by rw [hs]; simp⟩
  have lt := h0.2 (by omega)
  have far : t ≠ s.turn := by intro e; subst e; rw [hp] at g; simp at g
  have n : s2.n = s.n := by rw [hs]
  have r : s2.turn = s.turn := by rw [hs]
  unfold dist; rw [n]; unfold next; rw [if_neg k, if_pos k2, n, r]
  split <;> split <;> split <;> omega

theorem advance_down (s s2 : State) (t i : Nat) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.advance i)) (hn : t < s.n)
    (ne : s2 ≠ s) : dist t s2 = dist t s ∧ turns s ∧ ¬ turns s2 := by
  have g : i < s.n ∧ s.pc i = .turning := by
    apply Classical.byContradiction; intro no; apply ne; rw [hs]; simp only [step]; rw [if_neg no]
  simp only [step, if_pos g] at hs
  have k : turns s := ⟨i, g⟩
  have k2 : ¬ turns s2 := by
    rintro ⟨u, hu, w⟩
    rw [hs] at w; simp only at w
    split at w
    · cases w
    · rename_i no; exact no (alone_in s i u h4 (by simp [inside, g.2]) (by simp [inside, w]))
  refine ⟨?_, k, k2⟩
  have n : s2.n = s.n := by rw [hs]
  have r : s2.turn = if s.turn + 1 = s.n then 0 else s.turn + 1 := by rw [hs]
  have x : next s2 = next s := by unfold next; rw [if_neg k2, if_pos k, r]
  unfold dist; rw [n, x]

theorem least_by (P : Nat → Prop) (n : Nat) :
    (∀ i, i < n → ¬ P i) ∨ ∃ i, i < n ∧ P i ∧ ∀ j, j < i → ¬ P j := by
  by_cases h : ∃ i, i < n ∧ P i
  · right
    obtain ⟨i, hi, p⟩ := h
    induction i using Nat.strongRecOn with
    | _ i ih =>
      by_cases k : ∃ j, j < i ∧ P j
      · obtain ⟨j, hj, q⟩ := k; exact ih j hj (by omega) q
      · exact ⟨i, hi, p, fun j hj q => k ⟨j, hj, q⟩⟩
  · exact .inl fun i hi p => h ⟨i, hi, p⟩

theorem greatest_by (P : Nat → Prop) (n : Nat) :
    (∀ i, i < n → ¬ P i) ∨ ∃ i, i < n ∧ P i ∧ ∀ j, j < n → i < j → ¬ P j := by
  induction n with
  | zero => exact .inl fun i hi => by omega
  | succ n ih =>
    by_cases p : P n
    · exact .inr ⟨n, by omega, p, fun j hj l => by omega⟩
    · rcases ih with no | ⟨i, hi, q, high⟩
      · exact .inl fun i hi => by
          by_cases e : i = n
          · subst e; exact p
          · exact no i (by omega)
      · exact .inr ⟨i, by omega, q, fun j hj l => by
          by_cases e : j = n
          · subst e; exact p
          · exact high j (by omega) l⟩

theorem some_moves (s : State) (t : Nat) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (ht : t < s.n) (hp : s.want t = true)
    (idle : ∀ u, u < s.n → ∀ a, moves u a → step s a = s) : False := by
  have go : ∀ u, u < s.n → ∀ a, moves u a → (step s a).pc u = s.pc u := fun u hu a m => by rw [idle u hu a m]
  clear idle
  have a1 : ∀ u, u < s.n → s.pc u ≠ .raising := fun u hu c => by
    have := go u hu (.raise u) (by simp [moves]); simp [step, hu, c] at this
  have a2 : ∀ u, u < s.n → s.pc u ≠ .backing := fun u hu c => by
    have := go u hu (.back u) (by simp [moves]); simp [step, hu, c] at this
  have a3 : ∀ u, u < s.n → s.pc u ≠ .critical := fun u hu c => by
    have := go u hu (.leave u) (by simp [moves]); simp [step, hu, c] at this
  have a4 : ∀ u, u < s.n → s.pc u ≠ .turning := fun u hu c => by
    have := go u hu (.advance u) (by simp [moves]); simp [step, hu, c] at this
  have a5 : ∀ u, u < s.n → s.pc u ≠ .lowering := fun u hu c => by
    have := go u hu (.lower u) (by simp [moves]); simp [step, hu, c] at this
  have a6 : ∀ u, u < s.n → s.pc u ≠ .testing := fun u hu c => by
    cases w : s.want s.turn with
    | true => have := go u hu (.keep u) (by simp [moves]); simp [step, hu, c, w] at this
    | false => have := go u hu (.found u) (by simp [moves]); simp [step, hu, c, w] at this
  have a7 : ∀ u, u < s.n → s.pc u ≠ .checking := fun u hu c => by
    rcases least_by (fun j => s.flag j = true) u with no | ⟨j, hj, f, low⟩
    · have := go u hu (.settle u) (by simp [moves])
      have no2 : ∀ j, j < u → s.flag j = false := fun j hj => by have := no j hj; simpa using this
      simp only [step] at this; rw [if_pos ⟨hu, c, no2⟩] at this; simp [c] at this
    · have := go u hu (.see u j) (by simp [moves])
      have low2 : ∀ k, k < j → s.flag k = false := fun k hk => by have := low k hk; simpa using this
      simp only [step] at this; rw [if_pos ⟨hu, c, hj, f, low2⟩] at this; simp [c] at this
  have only : ∀ u, u < s.n → s.flag u = true → s.pc u = .settled := fun u hu f => by
    have := (h1 u).1 f; have := a2 u hu; have := a3 u hu; have := a4 u hu; have := a5 u hu; have := a6 u hu; have := a7 u hu
    cases c : s.pc u <;> simp_all
  have a8 : ∀ u, u < s.n → s.pc u ≠ .settled := by
    rcases greatest_by (fun u => s.pc u = .settled) s.n with no | ⟨u, hu, c, high⟩
    · exact no
    · exfalso
      have := go u hu (.enter u) (by simp [moves])
      have q : ∀ j, j < s.n → u < j → s.flag j = false := fun j hj l => by
        cases f : s.flag j with
        | false => rfl
        | true => exact (high j hj l (only j hj f)).elim
      simp only [step] at this; rw [if_pos ⟨hu, c, q⟩] at this; simp [c] at this
  have low : ∀ u, u < s.n → s.flag u = false := fun u hu => by
    cases f : s.flag u with
    | false => rfl
    | true => exact (a8 u hu (only u hu f)).elim
  have a9 : ∀ u, u < s.n → s.pc u ≠ .waiting := fun u hu c => by
    have := go u hu (.retry u) (by simp [moves])
    have := h3 u (.inr c); have := low (s.seen u) (by omega)
    simp_all [step]
  have gates : ∀ u, u < s.n → s.pc u = .idle ∨ s.pc u = .gate := fun u hu => by
    have := a1 u hu; have := a2 u hu; have := a3 u hu; have := a4 u hu; have := a5 u hu; have := a6 u hu
    have := a7 u hu; have := a8 u hu; have := a9 u hu
    cases c : s.pc u <;> simp_all
  have gate : ∀ u, u < s.n → s.pc u = .gate → ¬ (s.turn = u ∨ s.want s.turn = false) := fun u hu c g => by
    have := go u hu (.admit u) (by simp [moves])
    simp only [step] at this; rw [if_pos ⟨hu, c, g⟩] at this; simp [c] at this
  have tl := h0.2 (Nat.zero_lt_of_lt ht)
  have gt : s.pc t = .gate := by
    rcases gates t ht with c | c
    · have := (h2 t).2 (.inl c); rw [hp] at this; cases this
    · exact c
  rcases gates s.turn tl with c | c
  · exact gate t ht gt (.inr ((h2 s.turn).2 (.inl c)))
  · exact gate s.turn tl c (.inl rfl)

theorem ask_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f2 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h1 h2 h3 h4; grind (splits := 20)
  · exact absurd hs ne

theorem ask_flags (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : flags s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem ask_wants (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : wants s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem ask_seens (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : seens s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h0 h1 h2 h4; intro u; have := f0 u; have := f2 u; have := h3 u; grind (splits := 20)
  · exact absurd hs ne

theorem ask_apart (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.ask i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem ask_turns (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.ask i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) : turns s2 ↔ turns s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, wants, seens, apart, inside, turns] at *
    constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
  · exact absurd hs ne

theorem ask_falls (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.ask i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) (tu : turns s2 ↔ turns s) (nl : next s < s.n) (nx : next s2 = next s) (tn : ¬ turns s → next s = s.turn) (tm : turns s → next s ≠ s.turn ∨ s.n = 1) :
    held s2 < held s ∨ held s2 = held s ∧ value' s2 i < value' s i ∧ ∀ u, u < i → value' s2 u = value' s u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    have k1 : ∀ u, u < i → s2.pc u = s.pc u := by grind
    have k2 : ∀ u, u < i → (s.pc u = .backing ∨ s.pc u = .waiting) → s2.flag (s2.seen u) = s.flag (s.seen u) := by
      intro u hu hw
      have a := h3 u hw
      have b := f2 u
      have c := f1 (s.seen u)
      have d : s.seen u ≠ i := Nat.ne_of_lt (Nat.lt_trans a hu)
      have e : u ≠ i := Nat.ne_of_lt hu
      clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 tu
      have b2 : s2.seen u = s.seen u := by simp_all
      rw [b2, c]; (try simp [d])
    by_cases hh : held s2 < held s
    · exact .inl hh
    right
    have z0 := f0 (next s); have z3 := f3 (next s)
    have y0 := h0.1 (next s); have y1 := h1 (next s); have y2 := h2 (next s)
    have w0 := f0 s.turn; have w3 := f3 s.turn; have w2 := h2 s.turn; have w1 := h1 s.turn
    have i0 := f0 i; have i1 := f1 i; have i2 := f2 i; have i3 := f3 i; have j1 := h1 i; have j2 := h2 i; have j3 := h3 i
    have m1 := f1 (s.seen i); have m2 := f1 (s2.seen i)
    simp only [held, nx] at hh ⊢
    have nt : inside (s.pc i) → s.pc i ≠ .turning → ¬ turns s := by
      rintro a b ⟨u, hu, w⟩
      have c : inside (s.pc u) := by simp [inside, w]
      rcases Nat.lt_trichotomy i u with e | e | e
      · exact h4 i u e a (.inr c)
      · exact b (e ▸ w)
      · exact h4 u i e c (.inr a)
    simp only [inside] at *
    have sh : (!(decide (turns s2)) && s2.want s2.turn) = (!(decide (turns s)) && s.want s.turn) := by
      by_cases v : turns s
      · have v2 := tu.2 v; simp only [v, v2, decide_true, Bool.not_true, Bool.false_and]
      · have v2 := fun y => v (tu.1 y)
        have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu
        simp only [v, v2, decide_false, Bool.not_false, Bool.true_and]
        rw [n1]
        by_cases e : s.turn = i
        · subst e; simp_all
        · simp_all
    refine ⟨?_, ?_, ?_⟩
    · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
      generalize next s = x at *
      grind (splits := 24)
    · unfold value'; rw [sh]
      by_cases v : turns s
      · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_true, Bool.not_true, Bool.false_and] at *
        grind (splits := 24) [value]
      · have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_false, Bool.not_false, Bool.true_and] at *
        grind (splits := 24) [value]
    · intro u hu
      have a := k1 u hu; have b := k2 u hu
      unfold value'; rw [sh, a]
      cases c : s.pc u <;> first | rfl | rw [k2 u hu (.inl c)] | rw [k2 u hu (.inr c)]
  · exact absurd hs ne

theorem admit_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.admit i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f2 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h1 h2 h3 h4; grind (splits := 20)
  · exact absurd hs ne

theorem admit_flags (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.admit i)) (ne : s2 ≠ s) : flags s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem admit_wants (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.admit i)) (ne : s2 ≠ s) : wants s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem admit_seens (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.admit i)) (ne : s2 ≠ s) : seens s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h0 h1 h2 h4; intro u; have := f0 u; have := f2 u; have := h3 u; grind (splits := 20)
  · exact absurd hs ne

theorem admit_apart (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.admit i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem admit_turns (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.admit i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) : turns s2 ↔ turns s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, wants, seens, apart, inside, turns] at *
    constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
  · exact absurd hs ne

theorem admit_falls (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.admit i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) (tu : turns s2 ↔ turns s) (nl : next s < s.n) (nx : next s2 = next s) (tn : ¬ turns s → next s = s.turn) (tm : turns s → next s ≠ s.turn ∨ s.n = 1) :
    held s2 < held s ∨ held s2 = held s ∧ value' s2 i < value' s i ∧ ∀ u, u < i → value' s2 u = value' s u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    have k1 : ∀ u, u < i → s2.pc u = s.pc u := by grind
    have k2 : ∀ u, u < i → (s.pc u = .backing ∨ s.pc u = .waiting) → s2.flag (s2.seen u) = s.flag (s.seen u) := by
      intro u hu hw
      have a := h3 u hw
      have b := f2 u
      have c := f1 (s.seen u)
      have d : s.seen u ≠ i := Nat.ne_of_lt (Nat.lt_trans a hu)
      have e : u ≠ i := Nat.ne_of_lt hu
      clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 tu
      have b2 : s2.seen u = s.seen u := by simp_all
      rw [b2, c]; (try simp [d])
    by_cases hh : held s2 < held s
    · exact .inl hh
    right
    have z0 := f0 (next s); have z3 := f3 (next s)
    have y0 := h0.1 (next s); have y1 := h1 (next s); have y2 := h2 (next s)
    have w0 := f0 s.turn; have w3 := f3 s.turn; have w2 := h2 s.turn; have w1 := h1 s.turn
    have i0 := f0 i; have i1 := f1 i; have i2 := f2 i; have i3 := f3 i; have j1 := h1 i; have j2 := h2 i; have j3 := h3 i
    have m1 := f1 (s.seen i); have m2 := f1 (s2.seen i)
    simp only [held, nx] at hh ⊢
    have nt : inside (s.pc i) → s.pc i ≠ .turning → ¬ turns s := by
      rintro a b ⟨u, hu, w⟩
      have c : inside (s.pc u) := by simp [inside, w]
      rcases Nat.lt_trichotomy i u with e | e | e
      · exact h4 i u e a (.inr c)
      · exact b (e ▸ w)
      · exact h4 u i e c (.inr a)
    simp only [inside] at *
    have sh : (!(decide (turns s2)) && s2.want s2.turn) = (!(decide (turns s)) && s.want s.turn) := by
      by_cases v : turns s
      · have v2 := tu.2 v; simp only [v, v2, decide_true, Bool.not_true, Bool.false_and]
      · have v2 := fun y => v (tu.1 y)
        have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu
        simp only [v, v2, decide_false, Bool.not_false, Bool.true_and]
        rw [n1]
        by_cases e : s.turn = i
        · subst e; simp_all
        · simp_all
    refine ⟨?_, ?_, ?_⟩
    · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
      generalize next s = x at *
      grind (splits := 24)
    · unfold value'; rw [sh]
      by_cases v : turns s
      · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_true, Bool.not_true, Bool.false_and] at *
        grind (splits := 24) [value]
      · have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_false, Bool.not_false, Bool.true_and] at *
        grind (splits := 24) [value]
    · intro u hu
      have a := k1 u hu; have b := k2 u hu
      unfold value'; rw [sh, a]
      cases c : s.pc u <;> first | rfl | rw [k2 u hu (.inl c)] | rw [k2 u hu (.inr c)]
  · exact absurd hs ne

theorem raise_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.raise i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f2 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h1 h2 h3 h4; grind (splits := 20)
  · exact absurd hs ne

theorem raise_flags (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.raise i)) (ne : s2 ≠ s) : flags s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem raise_wants (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.raise i)) (ne : s2 ≠ s) : wants s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem raise_seens (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.raise i)) (ne : s2 ≠ s) : seens s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h0 h1 h2 h4; intro u; have := f0 u; have := f2 u; have := h3 u; grind (splits := 20)
  · exact absurd hs ne

theorem raise_apart (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.raise i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem raise_turns (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.raise i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) : turns s2 ↔ turns s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, wants, seens, apart, inside, turns] at *
    constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
  · exact absurd hs ne

theorem raise_falls (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.raise i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) (tu : turns s2 ↔ turns s) (nl : next s < s.n) (nx : next s2 = next s) (tn : ¬ turns s → next s = s.turn) (tm : turns s → next s ≠ s.turn ∨ s.n = 1) :
    held s2 < held s ∨ held s2 = held s ∧ value' s2 i < value' s i ∧ ∀ u, u < i → value' s2 u = value' s u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    have k1 : ∀ u, u < i → s2.pc u = s.pc u := by grind
    have k2 : ∀ u, u < i → (s.pc u = .backing ∨ s.pc u = .waiting) → s2.flag (s2.seen u) = s.flag (s.seen u) := by
      intro u hu hw
      have a := h3 u hw
      have b := f2 u
      have c := f1 (s.seen u)
      have d : s.seen u ≠ i := Nat.ne_of_lt (Nat.lt_trans a hu)
      have e : u ≠ i := Nat.ne_of_lt hu
      clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 tu
      have b2 : s2.seen u = s.seen u := by simp_all
      rw [b2, c]; (try simp [d])
    by_cases hh : held s2 < held s
    · exact .inl hh
    right
    have z0 := f0 (next s); have z3 := f3 (next s)
    have y0 := h0.1 (next s); have y1 := h1 (next s); have y2 := h2 (next s)
    have w0 := f0 s.turn; have w3 := f3 s.turn; have w2 := h2 s.turn; have w1 := h1 s.turn
    have i0 := f0 i; have i1 := f1 i; have i2 := f2 i; have i3 := f3 i; have j1 := h1 i; have j2 := h2 i; have j3 := h3 i
    have m1 := f1 (s.seen i); have m2 := f1 (s2.seen i)
    simp only [held, nx] at hh ⊢
    have nt : inside (s.pc i) → s.pc i ≠ .turning → ¬ turns s := by
      rintro a b ⟨u, hu, w⟩
      have c : inside (s.pc u) := by simp [inside, w]
      rcases Nat.lt_trichotomy i u with e | e | e
      · exact h4 i u e a (.inr c)
      · exact b (e ▸ w)
      · exact h4 u i e c (.inr a)
    simp only [inside] at *
    have sh : (!(decide (turns s2)) && s2.want s2.turn) = (!(decide (turns s)) && s.want s.turn) := by
      by_cases v : turns s
      · have v2 := tu.2 v; simp only [v, v2, decide_true, Bool.not_true, Bool.false_and]
      · have v2 := fun y => v (tu.1 y)
        have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu
        simp only [v, v2, decide_false, Bool.not_false, Bool.true_and]
        rw [n1]
        by_cases e : s.turn = i
        · subst e; simp_all
        · simp_all
    refine ⟨?_, ?_, ?_⟩
    · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
      generalize next s = x at *
      grind (splits := 24)
    · unfold value'; rw [sh]
      by_cases v : turns s
      · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_true, Bool.not_true, Bool.false_and] at *
        grind (splits := 24) [value]
      · have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_false, Bool.not_false, Bool.true_and] at *
        grind (splits := 24) [value]
    · intro u hu
      have a := k1 u hu; have b := k2 u hu
      unfold value'; rw [sh, a]
      cases c : s.pc u <;> first | rfl | rw [k2 u hu (.inl c)] | rw [k2 u hu (.inr c)]
  · exact absurd hs ne

theorem see_below (s s2 : State) (i : Thread) (j : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.see i j)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f2 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h1 h2 h3 h4; grind (splits := 20)
  · exact absurd hs ne

theorem see_flags (s s2 : State) (i : Thread) (j : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.see i j)) (ne : s2 ≠ s) : flags s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem see_wants (s s2 : State) (i : Thread) (j : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.see i j)) (ne : s2 ≠ s) : wants s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem see_seens (s s2 : State) (i : Thread) (j : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.see i j)) (ne : s2 ≠ s) : seens s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h0 h1 h2 h4; intro u; have := f0 u; have := f2 u; have := h3 u; grind (splits := 20)
  · exact absurd hs ne

theorem see_apart (s s2 : State) (i : Thread) (j : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.see i j)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem see_turns (s s2 : State) (t : Nat) (i : Thread) (j : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.see i j)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) : turns s2 ↔ turns s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, wants, seens, apart, inside, turns] at *
    constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
  · exact absurd hs ne

theorem see_falls (s s2 : State) (t : Nat) (i : Thread) (j : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.see i j)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) (tu : turns s2 ↔ turns s) (nl : next s < s.n) (nx : next s2 = next s) (tn : ¬ turns s → next s = s.turn) (tm : turns s → next s ≠ s.turn ∨ s.n = 1) :
    held s2 < held s ∨ held s2 = held s ∧ value' s2 i < value' s i ∧ ∀ u, u < i → value' s2 u = value' s u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    have k1 : ∀ u, u < i → s2.pc u = s.pc u := by grind
    have k2 : ∀ u, u < i → (s.pc u = .backing ∨ s.pc u = .waiting) → s2.flag (s2.seen u) = s.flag (s.seen u) := by
      intro u hu hw
      have a := h3 u hw
      have b := f2 u
      have c := f1 (s.seen u)
      have d : s.seen u ≠ i := Nat.ne_of_lt (Nat.lt_trans a hu)
      have e : u ≠ i := Nat.ne_of_lt hu
      clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 tu
      have b2 : s2.seen u = s.seen u := by simp_all
      rw [b2, c]; (try simp [d])
    by_cases hh : held s2 < held s
    · exact .inl hh
    right
    have z0 := f0 (next s); have z3 := f3 (next s)
    have y0 := h0.1 (next s); have y1 := h1 (next s); have y2 := h2 (next s)
    have w0 := f0 s.turn; have w3 := f3 s.turn; have w2 := h2 s.turn; have w1 := h1 s.turn
    have i0 := f0 i; have i1 := f1 i; have i2 := f2 i; have i3 := f3 i; have j1 := h1 i; have j2 := h2 i; have j3 := h3 i
    have m1 := f1 (s.seen i); have m2 := f1 (s2.seen i)
    simp only [held, nx] at hh ⊢
    have nt : inside (s.pc i) → s.pc i ≠ .turning → ¬ turns s := by
      rintro a b ⟨u, hu, w⟩
      have c : inside (s.pc u) := by simp [inside, w]
      rcases Nat.lt_trichotomy i u with e | e | e
      · exact h4 i u e a (.inr c)
      · exact b (e ▸ w)
      · exact h4 u i e c (.inr a)
    simp only [inside] at *
    have sh : (!(decide (turns s2)) && s2.want s2.turn) = (!(decide (turns s)) && s.want s.turn) := by
      by_cases v : turns s
      · have v2 := tu.2 v; simp only [v, v2, decide_true, Bool.not_true, Bool.false_and]
      · have v2 := fun y => v (tu.1 y)
        have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu
        simp only [v, v2, decide_false, Bool.not_false, Bool.true_and]
        rw [n1]
        by_cases e : s.turn = i
        · subst e; simp_all
        · simp_all
    refine ⟨?_, ?_, ?_⟩
    · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
      generalize next s = x at *
      grind (splits := 24)
    · unfold value'; rw [sh]
      by_cases v : turns s
      · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_true, Bool.not_true, Bool.false_and] at *
        grind (splits := 24) [value]
      · have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_false, Bool.not_false, Bool.true_and] at *
        grind (splits := 24) [value]
    · intro u hu
      have a := k1 u hu; have b := k2 u hu
      unfold value'; rw [sh, a]
      cases c : s.pc u <;> first | rfl | rw [k2 u hu (.inl c)] | rw [k2 u hu (.inr c)]
  · exact absurd hs ne

theorem back_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.back i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f2 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h1 h2 h3 h4; grind (splits := 20)
  · exact absurd hs ne

theorem back_flags (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.back i)) (ne : s2 ≠ s) : flags s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem back_wants (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.back i)) (ne : s2 ≠ s) : wants s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem back_seens (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.back i)) (ne : s2 ≠ s) : seens s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h0 h1 h2 h4; intro u; have := f0 u; have := f2 u; have := h3 u; grind (splits := 20)
  · exact absurd hs ne

theorem back_apart (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.back i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem back_turns (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.back i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) : turns s2 ↔ turns s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, wants, seens, apart, inside, turns] at *
    constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
  · exact absurd hs ne

theorem back_falls (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.back i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) (tu : turns s2 ↔ turns s) (nl : next s < s.n) (nx : next s2 = next s) (tn : ¬ turns s → next s = s.turn) (tm : turns s → next s ≠ s.turn ∨ s.n = 1) :
    held s2 < held s ∨ held s2 = held s ∧ value' s2 i < value' s i ∧ ∀ u, u < i → value' s2 u = value' s u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    have k1 : ∀ u, u < i → s2.pc u = s.pc u := by grind
    have k2 : ∀ u, u < i → (s.pc u = .backing ∨ s.pc u = .waiting) → s2.flag (s2.seen u) = s.flag (s.seen u) := by
      intro u hu hw
      have a := h3 u hw
      have b := f2 u
      have c := f1 (s.seen u)
      have d : s.seen u ≠ i := Nat.ne_of_lt (Nat.lt_trans a hu)
      have e : u ≠ i := Nat.ne_of_lt hu
      clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 tu
      have b2 : s2.seen u = s.seen u := by simp_all
      rw [b2, c]; (try simp [d])
    by_cases hh : held s2 < held s
    · exact .inl hh
    right
    have z0 := f0 (next s); have z3 := f3 (next s)
    have y0 := h0.1 (next s); have y1 := h1 (next s); have y2 := h2 (next s)
    have w0 := f0 s.turn; have w3 := f3 s.turn; have w2 := h2 s.turn; have w1 := h1 s.turn
    have i0 := f0 i; have i1 := f1 i; have i2 := f2 i; have i3 := f3 i; have j1 := h1 i; have j2 := h2 i; have j3 := h3 i
    have m1 := f1 (s.seen i); have m2 := f1 (s2.seen i)
    simp only [held, nx] at hh ⊢
    have nt : inside (s.pc i) → s.pc i ≠ .turning → ¬ turns s := by
      rintro a b ⟨u, hu, w⟩
      have c : inside (s.pc u) := by simp [inside, w]
      rcases Nat.lt_trichotomy i u with e | e | e
      · exact h4 i u e a (.inr c)
      · exact b (e ▸ w)
      · exact h4 u i e c (.inr a)
    simp only [inside] at *
    have sh : (!(decide (turns s2)) && s2.want s2.turn) = (!(decide (turns s)) && s.want s.turn) := by
      by_cases v : turns s
      · have v2 := tu.2 v; simp only [v, v2, decide_true, Bool.not_true, Bool.false_and]
      · have v2 := fun y => v (tu.1 y)
        have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu
        simp only [v, v2, decide_false, Bool.not_false, Bool.true_and]
        rw [n1]
        by_cases e : s.turn = i
        · subst e; simp_all
        · simp_all
    refine ⟨?_, ?_, ?_⟩
    · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
      generalize next s = x at *
      grind (splits := 24)
    · unfold value'; rw [sh]
      by_cases v : turns s
      · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_true, Bool.not_true, Bool.false_and] at *
        grind (splits := 24) [value]
      · have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_false, Bool.not_false, Bool.true_and] at *
        grind (splits := 24) [value]
    · intro u hu
      have a := k1 u hu; have b := k2 u hu
      unfold value'; rw [sh, a]
      cases c : s.pc u <;> first | rfl | rw [k2 u hu (.inl c)] | rw [k2 u hu (.inr c)]
  · exact absurd hs ne

theorem retry_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.retry i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f2 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h1 h2 h3 h4; grind (splits := 20)
  · exact absurd hs ne

theorem retry_flags (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.retry i)) (ne : s2 ≠ s) : flags s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem retry_wants (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.retry i)) (ne : s2 ≠ s) : wants s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem retry_seens (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.retry i)) (ne : s2 ≠ s) : seens s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h0 h1 h2 h4; intro u; have := f0 u; have := f2 u; have := h3 u; grind (splits := 20)
  · exact absurd hs ne

theorem retry_apart (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.retry i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem retry_turns (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.retry i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) : turns s2 ↔ turns s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, wants, seens, apart, inside, turns] at *
    constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
  · exact absurd hs ne

theorem retry_falls (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.retry i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) (tu : turns s2 ↔ turns s) (nl : next s < s.n) (nx : next s2 = next s) (tn : ¬ turns s → next s = s.turn) (tm : turns s → next s ≠ s.turn ∨ s.n = 1) :
    held s2 < held s ∨ held s2 = held s ∧ value' s2 i < value' s i ∧ ∀ u, u < i → value' s2 u = value' s u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    have k1 : ∀ u, u < i → s2.pc u = s.pc u := by grind
    have k2 : ∀ u, u < i → (s.pc u = .backing ∨ s.pc u = .waiting) → s2.flag (s2.seen u) = s.flag (s.seen u) := by
      intro u hu hw
      have a := h3 u hw
      have b := f2 u
      have c := f1 (s.seen u)
      have d : s.seen u ≠ i := Nat.ne_of_lt (Nat.lt_trans a hu)
      have e : u ≠ i := Nat.ne_of_lt hu
      clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 tu
      have b2 : s2.seen u = s.seen u := by simp_all
      rw [b2, c]; (try simp [d])
    by_cases hh : held s2 < held s
    · exact .inl hh
    right
    have z0 := f0 (next s); have z3 := f3 (next s)
    have y0 := h0.1 (next s); have y1 := h1 (next s); have y2 := h2 (next s)
    have w0 := f0 s.turn; have w3 := f3 s.turn; have w2 := h2 s.turn; have w1 := h1 s.turn
    have i0 := f0 i; have i1 := f1 i; have i2 := f2 i; have i3 := f3 i; have j1 := h1 i; have j2 := h2 i; have j3 := h3 i
    have m1 := f1 (s.seen i); have m2 := f1 (s2.seen i)
    simp only [held, nx] at hh ⊢
    have nt : inside (s.pc i) → s.pc i ≠ .turning → ¬ turns s := by
      rintro a b ⟨u, hu, w⟩
      have c : inside (s.pc u) := by simp [inside, w]
      rcases Nat.lt_trichotomy i u with e | e | e
      · exact h4 i u e a (.inr c)
      · exact b (e ▸ w)
      · exact h4 u i e c (.inr a)
    simp only [inside] at *
    have sh : (!(decide (turns s2)) && s2.want s2.turn) = (!(decide (turns s)) && s.want s.turn) := by
      by_cases v : turns s
      · have v2 := tu.2 v; simp only [v, v2, decide_true, Bool.not_true, Bool.false_and]
      · have v2 := fun y => v (tu.1 y)
        have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu
        simp only [v, v2, decide_false, Bool.not_false, Bool.true_and]
        rw [n1]
        by_cases e : s.turn = i
        · subst e; simp_all
        · simp_all
    refine ⟨?_, ?_, ?_⟩
    · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
      generalize next s = x at *
      grind (splits := 24)
    · unfold value'; rw [sh]
      by_cases v : turns s
      · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_true, Bool.not_true, Bool.false_and] at *
        grind (splits := 24) [value]
      · have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_false, Bool.not_false, Bool.true_and] at *
        grind (splits := 24) [value]
    · intro u hu
      have a := k1 u hu; have b := k2 u hu
      unfold value'; rw [sh, a]
      cases c : s.pc u <;> first | rfl | rw [k2 u hu (.inl c)] | rw [k2 u hu (.inr c)]
  · exact absurd hs ne

theorem settle_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.settle i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f2 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h1 h2 h3 h4; grind (splits := 20)
  · exact absurd hs ne

theorem settle_flags (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.settle i)) (ne : s2 ≠ s) : flags s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem settle_wants (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.settle i)) (ne : s2 ≠ s) : wants s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem settle_seens (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.settle i)) (ne : s2 ≠ s) : seens s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h0 h1 h2 h4; intro u; have := f0 u; have := f2 u; have := h3 u; grind (splits := 20)
  · exact absurd hs ne

theorem settle_apart (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.settle i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem settle_turns (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.settle i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) : turns s2 ↔ turns s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, wants, seens, apart, inside, turns] at *
    constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
  · exact absurd hs ne

theorem settle_falls (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.settle i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) (tu : turns s2 ↔ turns s) (nl : next s < s.n) (nx : next s2 = next s) (tn : ¬ turns s → next s = s.turn) (tm : turns s → next s ≠ s.turn ∨ s.n = 1) :
    held s2 < held s ∨ held s2 = held s ∧ value' s2 i < value' s i ∧ ∀ u, u < i → value' s2 u = value' s u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    have k1 : ∀ u, u < i → s2.pc u = s.pc u := by grind
    have k2 : ∀ u, u < i → (s.pc u = .backing ∨ s.pc u = .waiting) → s2.flag (s2.seen u) = s.flag (s.seen u) := by
      intro u hu hw
      have a := h3 u hw
      have b := f2 u
      have c := f1 (s.seen u)
      have d : s.seen u ≠ i := Nat.ne_of_lt (Nat.lt_trans a hu)
      have e : u ≠ i := Nat.ne_of_lt hu
      clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 tu
      have b2 : s2.seen u = s.seen u := by simp_all
      rw [b2, c]; (try simp [d])
    by_cases hh : held s2 < held s
    · exact .inl hh
    right
    have z0 := f0 (next s); have z3 := f3 (next s)
    have y0 := h0.1 (next s); have y1 := h1 (next s); have y2 := h2 (next s)
    have w0 := f0 s.turn; have w3 := f3 s.turn; have w2 := h2 s.turn; have w1 := h1 s.turn
    have i0 := f0 i; have i1 := f1 i; have i2 := f2 i; have i3 := f3 i; have j1 := h1 i; have j2 := h2 i; have j3 := h3 i
    have m1 := f1 (s.seen i); have m2 := f1 (s2.seen i)
    simp only [held, nx] at hh ⊢
    have nt : inside (s.pc i) → s.pc i ≠ .turning → ¬ turns s := by
      rintro a b ⟨u, hu, w⟩
      have c : inside (s.pc u) := by simp [inside, w]
      rcases Nat.lt_trichotomy i u with e | e | e
      · exact h4 i u e a (.inr c)
      · exact b (e ▸ w)
      · exact h4 u i e c (.inr a)
    simp only [inside] at *
    have sh : (!(decide (turns s2)) && s2.want s2.turn) = (!(decide (turns s)) && s.want s.turn) := by
      by_cases v : turns s
      · have v2 := tu.2 v; simp only [v, v2, decide_true, Bool.not_true, Bool.false_and]
      · have v2 := fun y => v (tu.1 y)
        have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu
        simp only [v, v2, decide_false, Bool.not_false, Bool.true_and]
        rw [n1]
        by_cases e : s.turn = i
        · subst e; simp_all
        · simp_all
    refine ⟨?_, ?_, ?_⟩
    · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
      generalize next s = x at *
      grind (splits := 24)
    · unfold value'; rw [sh]
      by_cases v : turns s
      · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_true, Bool.not_true, Bool.false_and] at *
        grind (splits := 24) [value]
      · have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_false, Bool.not_false, Bool.true_and] at *
        grind (splits := 24) [value]
    · intro u hu
      have a := k1 u hu; have b := k2 u hu
      unfold value'; rw [sh, a]
      cases c : s.pc u <;> first | rfl | rw [k2 u hu (.inl c)] | rw [k2 u hu (.inr c)]
  · exact absurd hs ne

theorem enter_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f2 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h1 h2 h3 h4; grind (splits := 20)
  · exact absurd hs ne

theorem enter_flags (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : flags s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem enter_wants (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : wants s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem enter_seens (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : seens s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h0 h1 h2 h4; intro u; have := f0 u; have := f2 u; have := h3 u; grind (splits := 20)
  · exact absurd hs ne

theorem enter_apart (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.enter i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem enter_turns (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.enter i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) : turns s2 ↔ turns s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, wants, seens, apart, inside, turns] at *
    constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
  · exact absurd hs ne

theorem enter_falls (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.enter i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) (tu : turns s2 ↔ turns s) (nl : next s < s.n) (nx : next s2 = next s) (tn : ¬ turns s → next s = s.turn) (tm : turns s → next s ≠ s.turn ∨ s.n = 1) :
    held s2 < held s ∨ held s2 = held s ∧ value' s2 i < value' s i ∧ ∀ u, u < i → value' s2 u = value' s u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    have k1 : ∀ u, u < i → s2.pc u = s.pc u := by grind
    have k2 : ∀ u, u < i → (s.pc u = .backing ∨ s.pc u = .waiting) → s2.flag (s2.seen u) = s.flag (s.seen u) := by
      intro u hu hw
      have a := h3 u hw
      have b := f2 u
      have c := f1 (s.seen u)
      have d : s.seen u ≠ i := Nat.ne_of_lt (Nat.lt_trans a hu)
      have e : u ≠ i := Nat.ne_of_lt hu
      clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 tu
      have b2 : s2.seen u = s.seen u := by simp_all
      rw [b2, c]; (try simp [d])
    by_cases hh : held s2 < held s
    · exact .inl hh
    right
    have z0 := f0 (next s); have z3 := f3 (next s)
    have y0 := h0.1 (next s); have y1 := h1 (next s); have y2 := h2 (next s)
    have w0 := f0 s.turn; have w3 := f3 s.turn; have w2 := h2 s.turn; have w1 := h1 s.turn
    have i0 := f0 i; have i1 := f1 i; have i2 := f2 i; have i3 := f3 i; have j1 := h1 i; have j2 := h2 i; have j3 := h3 i
    have m1 := f1 (s.seen i); have m2 := f1 (s2.seen i)
    simp only [held, nx] at hh ⊢
    have nt : inside (s.pc i) → s.pc i ≠ .turning → ¬ turns s := by
      rintro a b ⟨u, hu, w⟩
      have c : inside (s.pc u) := by simp [inside, w]
      rcases Nat.lt_trichotomy i u with e | e | e
      · exact h4 i u e a (.inr c)
      · exact b (e ▸ w)
      · exact h4 u i e c (.inr a)
    simp only [inside] at *
    have sh : (!(decide (turns s2)) && s2.want s2.turn) = (!(decide (turns s)) && s.want s.turn) := by
      by_cases v : turns s
      · have v2 := tu.2 v; simp only [v, v2, decide_true, Bool.not_true, Bool.false_and]
      · have v2 := fun y => v (tu.1 y)
        have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu
        simp only [v, v2, decide_false, Bool.not_false, Bool.true_and]
        rw [n1]
        by_cases e : s.turn = i
        · subst e; simp_all
        · simp_all
    refine ⟨?_, ?_, ?_⟩
    · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
      generalize next s = x at *
      grind (splits := 24)
    · unfold value'; rw [sh]
      by_cases v : turns s
      · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_true, Bool.not_true, Bool.false_and] at *
        grind (splits := 24) [value]
      · have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_false, Bool.not_false, Bool.true_and] at *
        grind (splits := 24) [value]
    · intro u hu
      have a := k1 u hu; have b := k2 u hu
      unfold value'; rw [sh, a]
      cases c : s.pc u <;> first | rfl | rw [k2 u hu (.inl c)] | rw [k2 u hu (.inr c)]
  · exact absurd hs ne

theorem leave_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f2 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h1 h2 h3 h4; grind (splits := 20)
  · exact absurd hs ne

theorem leave_flags (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : flags s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem leave_wants (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : wants s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem leave_seens (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : seens s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h0 h1 h2 h4; intro u; have := f0 u; have := f2 u; have := h3 u; grind (splits := 20)
  · exact absurd hs ne

theorem leave_apart (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.leave i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem leave_turns (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.leave i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) : turns s2 ↔ turns s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, wants, seens, apart, inside, turns] at *
    constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
  · exact absurd hs ne

theorem leave_falls (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.leave i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) (tu : turns s2 ↔ turns s) (nl : next s < s.n) (nx : next s2 = next s) (tn : ¬ turns s → next s = s.turn) (tm : turns s → next s ≠ s.turn ∨ s.n = 1) :
    held s2 < held s ∨ held s2 = held s ∧ value' s2 i < value' s i ∧ ∀ u, u < i → value' s2 u = value' s u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    have k1 : ∀ u, u < i → s2.pc u = s.pc u := by grind
    have k2 : ∀ u, u < i → (s.pc u = .backing ∨ s.pc u = .waiting) → s2.flag (s2.seen u) = s.flag (s.seen u) := by
      intro u hu hw
      have a := h3 u hw
      have b := f2 u
      have c := f1 (s.seen u)
      have d : s.seen u ≠ i := Nat.ne_of_lt (Nat.lt_trans a hu)
      have e : u ≠ i := Nat.ne_of_lt hu
      clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 tu
      have b2 : s2.seen u = s.seen u := by simp_all
      rw [b2, c]; (try simp [d])
    by_cases hh : held s2 < held s
    · exact .inl hh
    right
    have z0 := f0 (next s); have z3 := f3 (next s)
    have y0 := h0.1 (next s); have y1 := h1 (next s); have y2 := h2 (next s)
    have w0 := f0 s.turn; have w3 := f3 s.turn; have w2 := h2 s.turn; have w1 := h1 s.turn
    have i0 := f0 i; have i1 := f1 i; have i2 := f2 i; have i3 := f3 i; have j1 := h1 i; have j2 := h2 i; have j3 := h3 i
    have m1 := f1 (s.seen i); have m2 := f1 (s2.seen i)
    simp only [held, nx] at hh ⊢
    have nt : inside (s.pc i) → s.pc i ≠ .turning → ¬ turns s := by
      rintro a b ⟨u, hu, w⟩
      have c : inside (s.pc u) := by simp [inside, w]
      rcases Nat.lt_trichotomy i u with e | e | e
      · exact h4 i u e a (.inr c)
      · exact b (e ▸ w)
      · exact h4 u i e c (.inr a)
    simp only [inside] at *
    have sh : (!(decide (turns s2)) && s2.want s2.turn) = (!(decide (turns s)) && s.want s.turn) := by
      by_cases v : turns s
      · have v2 := tu.2 v; simp only [v, v2, decide_true, Bool.not_true, Bool.false_and]
      · have v2 := fun y => v (tu.1 y)
        have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu
        simp only [v, v2, decide_false, Bool.not_false, Bool.true_and]
        rw [n1]
        by_cases e : s.turn = i
        · subst e; simp_all
        · simp_all
    refine ⟨?_, ?_, ?_⟩
    · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
      generalize next s = x at *
      grind (splits := 24)
    · unfold value'; rw [sh]
      by_cases v : turns s
      · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_true, Bool.not_true, Bool.false_and] at *
        grind (splits := 24) [value]
      · have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_false, Bool.not_false, Bool.true_and] at *
        grind (splits := 24) [value]
    · intro u hu
      have a := k1 u hu; have b := k2 u hu
      unfold value'; rw [sh, a]
      cases c : s.pc u <;> first | rfl | rw [k2 u hu (.inl c)] | rw [k2 u hu (.inr c)]
  · exact absurd hs ne

theorem keep_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.keep i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f2 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h1 h2 h3 h4; grind (splits := 20)
  · exact absurd hs ne

theorem keep_flags (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.keep i)) (ne : s2 ≠ s) : flags s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem keep_wants (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.keep i)) (ne : s2 ≠ s) : wants s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem keep_seens (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.keep i)) (ne : s2 ≠ s) : seens s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h0 h1 h2 h4; intro u; have := f0 u; have := f2 u; have := h3 u; grind (splits := 20)
  · exact absurd hs ne

theorem keep_apart (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.keep i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem keep_turns (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.keep i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) : turns s2 ↔ turns s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, wants, seens, apart, inside, turns] at *
    constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
  · exact absurd hs ne

theorem keep_falls (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.keep i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) (tu : turns s2 ↔ turns s) (nl : next s < s.n) (nx : next s2 = next s) (tn : ¬ turns s → next s = s.turn) (tm : turns s → next s ≠ s.turn ∨ s.n = 1) :
    held s2 < held s ∨ held s2 = held s ∧ value' s2 i < value' s i ∧ ∀ u, u < i → value' s2 u = value' s u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    have k1 : ∀ u, u < i → s2.pc u = s.pc u := by grind
    have k2 : ∀ u, u < i → (s.pc u = .backing ∨ s.pc u = .waiting) → s2.flag (s2.seen u) = s.flag (s.seen u) := by
      intro u hu hw
      have a := h3 u hw
      have b := f2 u
      have c := f1 (s.seen u)
      have d : s.seen u ≠ i := Nat.ne_of_lt (Nat.lt_trans a hu)
      have e : u ≠ i := Nat.ne_of_lt hu
      clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 tu
      have b2 : s2.seen u = s.seen u := by simp_all
      rw [b2, c]; (try simp [d])
    by_cases hh : held s2 < held s
    · exact .inl hh
    right
    have z0 := f0 (next s); have z3 := f3 (next s)
    have y0 := h0.1 (next s); have y1 := h1 (next s); have y2 := h2 (next s)
    have w0 := f0 s.turn; have w3 := f3 s.turn; have w2 := h2 s.turn; have w1 := h1 s.turn
    have i0 := f0 i; have i1 := f1 i; have i2 := f2 i; have i3 := f3 i; have j1 := h1 i; have j2 := h2 i; have j3 := h3 i
    have m1 := f1 (s.seen i); have m2 := f1 (s2.seen i)
    simp only [held, nx] at hh ⊢
    have nt : inside (s.pc i) → s.pc i ≠ .turning → ¬ turns s := by
      rintro a b ⟨u, hu, w⟩
      have c : inside (s.pc u) := by simp [inside, w]
      rcases Nat.lt_trichotomy i u with e | e | e
      · exact h4 i u e a (.inr c)
      · exact b (e ▸ w)
      · exact h4 u i e c (.inr a)
    simp only [inside] at *
    have sh : (!(decide (turns s2)) && s2.want s2.turn) = (!(decide (turns s)) && s.want s.turn) := by
      by_cases v : turns s
      · have v2 := tu.2 v; simp only [v, v2, decide_true, Bool.not_true, Bool.false_and]
      · have v2 := fun y => v (tu.1 y)
        have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu
        simp only [v, v2, decide_false, Bool.not_false, Bool.true_and]
        rw [n1]
        by_cases e : s.turn = i
        · subst e; simp_all
        · simp_all
    refine ⟨?_, ?_, ?_⟩
    · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
      generalize next s = x at *
      grind (splits := 24)
    · unfold value'; rw [sh]
      by_cases v : turns s
      · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_true, Bool.not_true, Bool.false_and] at *
        grind (splits := 24) [value]
      · have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_false, Bool.not_false, Bool.true_and] at *
        grind (splits := 24) [value]
    · intro u hu
      have a := k1 u hu; have b := k2 u hu
      unfold value'; rw [sh, a]
      cases c : s.pc u <;> first | rfl | rw [k2 u hu (.inl c)] | rw [k2 u hu (.inr c)]
  · exact absurd hs ne

theorem found_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.found i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f2 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h1 h2 h3 h4; grind (splits := 20)
  · exact absurd hs ne

theorem found_flags (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.found i)) (ne : s2 ≠ s) : flags s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem found_wants (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.found i)) (ne : s2 ≠ s) : wants s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem found_seens (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.found i)) (ne : s2 ≠ s) : seens s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h0 h1 h2 h4; intro u; have := f0 u; have := f2 u; have := h3 u; grind (splits := 20)
  · exact absurd hs ne

theorem found_apart (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.found i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem advance_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.advance i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f2 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h1 h2 h3 h4; grind (splits := 20)
  · exact absurd hs ne

theorem advance_flags (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.advance i)) (ne : s2 ≠ s) : flags s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem advance_wants (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.advance i)) (ne : s2 ≠ s) : wants s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem advance_seens (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.advance i)) (ne : s2 ≠ s) : seens s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h0 h1 h2 h4; intro u; have := f0 u; have := f2 u; have := h3 u; grind (splits := 20)
  · exact absurd hs ne

theorem advance_apart (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.advance i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem lower_below (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.lower i)) (ne : s2 ≠ s) : below s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f2 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h1 h2 h3 h4; grind (splits := 20)
  · exact absurd hs ne

theorem lower_flags (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.lower i)) (ne : s2 ≠ s) : flags s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem lower_wants (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.lower i)) (ne : s2 ≠ s) : wants s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem lower_seens (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.lower i)) (ne : s2 ≠ s) : seens s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f1 f3
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h0 h1 h2 h4; intro u; have := f0 u; have := f2 u; have := h3 u; grind (splits := 20)
  · exact absurd hs ne

theorem lower_apart (s s2 : State) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.lower i)) (ne : s2 ≠ s) : apart s2 := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    clear f2
    simp only [below, flags, wants, seens, apart, inside] at *
    clear h3; grind (splits := 20)
  · exact absurd hs ne

theorem lower_turns (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.lower i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) : turns s2 ↔ turns s := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    simp only [below, flags, wants, seens, apart, inside, turns] at *
    constructor <;> (rintro ⟨u, hu, w⟩; exact ⟨u, by grind, by grind⟩)
  · exact absurd hs ne

theorem lower_falls (s s2 : State) (t : Nat) (i : Thread) (h0 : below s) (h1 : flags s) (h2 : wants s) (h3 : seens s) (h4 : apart s) (hs : s2 = step s (.lower i)) (hp : s.want t = true) (hn : t < s.n) (ne : s2 ≠ s) (tu : turns s2 ↔ turns s) (nl : next s < s.n) (nx : next s2 = next s) (tn : ¬ turns s → next s = s.turn) (tm : turns s → next s ≠ s.turn ∨ s.n = 1) :
    held s2 < held s ∨ held s2 = held s ∧ value' s2 i < value' s i ∧ ∀ u, u < i → value' s2 u = value' s u := by
  simp only [step] at hs
  split at hs
  · rename_i g
    have f0 := fun u => congrFun (congrArg State.pc hs) u
    have f1 := fun u => congrFun (congrArg State.flag hs) u
    have f2 := fun u => congrFun (congrArg State.seen hs) u
    have f3 := fun u => congrFun (congrArg State.want hs) u
    have n0 := congrArg State.n hs
    have n1 := congrArg State.turn hs
    clear hs ne
    dsimp only at *
    have k1 : ∀ u, u < i → s2.pc u = s.pc u := by grind
    have k2 : ∀ u, u < i → (s.pc u = .backing ∨ s.pc u = .waiting) → s2.flag (s2.seen u) = s.flag (s.seen u) := by
      intro u hu hw
      have a := h3 u hw
      have b := f2 u
      have c := f1 (s.seen u)
      have d : s.seen u ≠ i := Nat.ne_of_lt (Nat.lt_trans a hu)
      have e : u ≠ i := Nat.ne_of_lt hu
      clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 tu
      have b2 : s2.seen u = s.seen u := by simp_all
      rw [b2, c]; (try simp [d])
    by_cases hh : held s2 < held s
    · exact .inl hh
    right
    have z0 := f0 (next s); have z3 := f3 (next s)
    have y0 := h0.1 (next s); have y1 := h1 (next s); have y2 := h2 (next s)
    have w0 := f0 s.turn; have w3 := f3 s.turn; have w2 := h2 s.turn; have w1 := h1 s.turn
    have i0 := f0 i; have i1 := f1 i; have i2 := f2 i; have i3 := f3 i; have j1 := h1 i; have j2 := h2 i; have j3 := h3 i
    have m1 := f1 (s.seen i); have m2 := f1 (s2.seen i)
    simp only [held, nx] at hh ⊢
    have nt : inside (s.pc i) → s.pc i ≠ .turning → ¬ turns s := by
      rintro a b ⟨u, hu, w⟩
      have c : inside (s.pc u) := by simp [inside, w]
      rcases Nat.lt_trichotomy i u with e | e | e
      · exact h4 i u e a (.inr c)
      · exact b (e ▸ w)
      · exact h4 u i e c (.inr a)
    simp only [inside] at *
    have sh : (!(decide (turns s2)) && s2.want s2.turn) = (!(decide (turns s)) && s.want s.turn) := by
      by_cases v : turns s
      · have v2 := tu.2 v; simp only [v, v2, decide_true, Bool.not_true, Bool.false_and]
      · have v2 := fun y => v (tu.1 y)
        have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu
        simp only [v, v2, decide_false, Bool.not_false, Bool.true_and]
        rw [n1]
        by_cases e : s.turn = i
        · subst e; simp_all
        · simp_all
    refine ⟨?_, ?_, ?_⟩
    · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
      generalize next s = x at *
      grind (splits := 24)
    · unfold value'; rw [sh]
      by_cases v : turns s
      · clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_true, Bool.not_true, Bool.false_and] at *
        grind (splits := 24) [value]
      · have tn := tn v
        rw [tn] at z0 z3 y0 y1 y2 hh
        clear f0 f1 f2 f3 h0 h1 h2 h3 h4 k1 k2 tu sh
        simp only [v, decide_false, Bool.not_false, Bool.true_and] at *
        grind (splits := 24) [value]
    · intro u hu
      have a := k1 u hu; have b := k2 u hu
      unfold value'; rw [sh, a]
      cases c : s.pc u <;> first | rfl | rw [k2 u hu (.inl c)] | rw [k2 u hu (.inr c)]
  · exact absurd hs ne

def down (x y : Nat × Nat × Nat × Nat) : Prop :=
  x.1 < y.1 ∨ x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ x.2.1 = y.2.1 ∧ (x.2.2.1 < y.2.2.1 ∨ x.2.2.1 = y.2.2.1 ∧ x.2.2.2 < y.2.2.2))

def rank (t : Nat) (s : State) : Nat × Nat × Nat × Nat :=
  (dist t s, if turns s then 1 else 0, held s, Temporal.ordered 40 (value' s) s.n)

theorem value_small (s : State) (u : Nat) : value' s u < 40 := by
  have k : ∀ a b p, value a b p ≤ 15 := by intro a b p; cases a <;> cases b <;> cases p <;> decide
  have := k (!(decide (turns s)) && s.want s.turn) (!(s.flag (s.seen u))) (s.pc u)
  unfold value'; split <;> omega

theorem quiet_down {s s2 : State} {t i : Nat} (hi : i < s.n) (n : s2.n = s.n) (tu : turns s2 ↔ turns s) (nx : next s2 = next s)
    (f : held s2 < held s ∨ held s2 = held s ∧ value' s2 i < value' s i ∧ ∀ u, u < i → value' s2 u = value' s u) :
    down (rank t s2) (rank t s) := by
  have d : dist t s2 = dist t s := by unfold dist; rw [n, nx]
  have e : (if turns s2 then 1 else 0) = (if turns s then 1 else 0) := by
    by_cases k : turns s
    · rw [if_pos k, if_pos (tu.2 k)]
    · rw [if_neg k, if_neg fun x => k (tu.1 x)]
  simp only [down, rank, d, e]
  rcases f with h | ⟨h, lt, same⟩
  · exact .inr ⟨trivial, .inr ⟨trivial, .inl h⟩⟩
  · exact .inr ⟨trivial, .inr ⟨trivial, .inr ⟨h, by rw [n]; exact Temporal.ordered_lt lt same (value_small s2) hi⟩⟩⟩

theorem founded : WellFounded (fun x y : Nat × Nat × Nat × Nat => down x y) := by
  refine Subrelation.wf (r := (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))).rel) ?_
    (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))).wf
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [down] at h
  simp only [Prod.lex, WellFoundedRelation.rel, Prod.lex_def]
  exact h

def inv (n : Nat) (s : State) : Prop := s.n = n ∧ below s ∧ flags s ∧ wants s ∧ seens s ∧ apart s

theorem inv_all {n : Nat} (hn : 0 < n) : Temporal.always (begun n) step (inv n) :=
  Temporal.always_of_inductive
    (by simp only [inv, begun, below, flags, wants, seens, apart, inside]; grind)
    (fun s a h => by
      by_cases ne : step s a = s
      · rw [ne]; exact h
      obtain ⟨hz, h0, h1, h2, h3, h4⟩ := h
      cases a with
      | start m => exact (ne (by simp only [step]; rw [if_neg (by omega)])).elim
      | ask i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, ask_below s _ i h0 h1 h2 h3 h4 rfl ne, ask_flags s _ i h0 h1 h2 h3 h4 rfl ne, ask_wants s _ i h0 h1 h2 h3 h4 rfl ne, ask_seens s _ i h0 h1 h2 h3 h4 rfl ne, ask_apart s _ i h0 h1 h2 h3 h4 rfl ne⟩
      | admit i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, admit_below s _ i h0 h1 h2 h3 h4 rfl ne, admit_flags s _ i h0 h1 h2 h3 h4 rfl ne, admit_wants s _ i h0 h1 h2 h3 h4 rfl ne, admit_seens s _ i h0 h1 h2 h3 h4 rfl ne, admit_apart s _ i h0 h1 h2 h3 h4 rfl ne⟩
      | raise i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, raise_below s _ i h0 h1 h2 h3 h4 rfl ne, raise_flags s _ i h0 h1 h2 h3 h4 rfl ne, raise_wants s _ i h0 h1 h2 h3 h4 rfl ne, raise_seens s _ i h0 h1 h2 h3 h4 rfl ne, raise_apart s _ i h0 h1 h2 h3 h4 rfl ne⟩
      | see i j =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, see_below s _ i j h0 h1 h2 h3 h4 rfl ne, see_flags s _ i j h0 h1 h2 h3 h4 rfl ne, see_wants s _ i j h0 h1 h2 h3 h4 rfl ne, see_seens s _ i j h0 h1 h2 h3 h4 rfl ne, see_apart s _ i j h0 h1 h2 h3 h4 rfl ne⟩
      | back i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, back_below s _ i h0 h1 h2 h3 h4 rfl ne, back_flags s _ i h0 h1 h2 h3 h4 rfl ne, back_wants s _ i h0 h1 h2 h3 h4 rfl ne, back_seens s _ i h0 h1 h2 h3 h4 rfl ne, back_apart s _ i h0 h1 h2 h3 h4 rfl ne⟩
      | retry i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, retry_below s _ i h0 h1 h2 h3 h4 rfl ne, retry_flags s _ i h0 h1 h2 h3 h4 rfl ne, retry_wants s _ i h0 h1 h2 h3 h4 rfl ne, retry_seens s _ i h0 h1 h2 h3 h4 rfl ne, retry_apart s _ i h0 h1 h2 h3 h4 rfl ne⟩
      | settle i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, settle_below s _ i h0 h1 h2 h3 h4 rfl ne, settle_flags s _ i h0 h1 h2 h3 h4 rfl ne, settle_wants s _ i h0 h1 h2 h3 h4 rfl ne, settle_seens s _ i h0 h1 h2 h3 h4 rfl ne, settle_apart s _ i h0 h1 h2 h3 h4 rfl ne⟩
      | enter i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, enter_below s _ i h0 h1 h2 h3 h4 rfl ne, enter_flags s _ i h0 h1 h2 h3 h4 rfl ne, enter_wants s _ i h0 h1 h2 h3 h4 rfl ne, enter_seens s _ i h0 h1 h2 h3 h4 rfl ne, enter_apart s _ i h0 h1 h2 h3 h4 rfl ne⟩
      | leave i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, leave_below s _ i h0 h1 h2 h3 h4 rfl ne, leave_flags s _ i h0 h1 h2 h3 h4 rfl ne, leave_wants s _ i h0 h1 h2 h3 h4 rfl ne, leave_seens s _ i h0 h1 h2 h3 h4 rfl ne, leave_apart s _ i h0 h1 h2 h3 h4 rfl ne⟩
      | keep i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, keep_below s _ i h0 h1 h2 h3 h4 rfl ne, keep_flags s _ i h0 h1 h2 h3 h4 rfl ne, keep_wants s _ i h0 h1 h2 h3 h4 rfl ne, keep_seens s _ i h0 h1 h2 h3 h4 rfl ne, keep_apart s _ i h0 h1 h2 h3 h4 rfl ne⟩
      | found i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, found_below s _ i h0 h1 h2 h3 h4 rfl ne, found_flags s _ i h0 h1 h2 h3 h4 rfl ne, found_wants s _ i h0 h1 h2 h3 h4 rfl ne, found_seens s _ i h0 h1 h2 h3 h4 rfl ne, found_apart s _ i h0 h1 h2 h3 h4 rfl ne⟩
      | advance i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, advance_below s _ i h0 h1 h2 h3 h4 rfl ne, advance_flags s _ i h0 h1 h2 h3 h4 rfl ne, advance_wants s _ i h0 h1 h2 h3 h4 rfl ne, advance_seens s _ i h0 h1 h2 h3 h4 rfl ne, advance_apart s _ i h0 h1 h2 h3 h4 rfl ne⟩
      | lower i =>
        exact ⟨by rw [← hz]; simp only [step]; split <;> rfl, lower_below s _ i h0 h1 h2 h3 h4 rfl ne, lower_flags s _ i h0 h1 h2 h3 h4 rfl ne, lower_wants s _ i h0 h1 h2 h3 h4 rfl ne, lower_seens s _ i h0 h1 h2 h3 h4 rfl ne, lower_apart s _ i h0 h1 h2 h3 h4 rfl ne⟩)

theorem lowered {n t : Nat} (ht : t < n) (s : State) (a : Action) (h : inv n s) (hp : s.want t = true)
    (ne : step s a ≠ s) : down (rank t (step s a)) (rank t s) := by
  obtain ⟨hz, h0, h1, h2, h3, h4⟩ := h
  subst hz
  have pos := Nat.zero_lt_of_lt ht
  have nl := next_lt s h0 pos
  have tm := next_turns s pos
  have tn := next_quiet s
  cases a with
  | start m => exact absurd (by simp only [step]; rw [if_neg (by omega)]) ne
  | found i => exact .inl (found_down s _ t i h0 h1 h2 h3 h4 rfl hp ht ne)
  | advance i =>
    have ⟨d, k, k2⟩ := advance_down s _ t i h0 h1 h2 h3 h4 rfl ht ne
    exact .inr ⟨d, .inl (by simp only [rank]; rw [if_pos k, if_neg k2]; exact Nat.zero_lt_one)⟩
  | ask i =>
    have hi : i < s.n := by
      apply Classical.byContradiction; intro no; apply ne; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
    have n : (step s (.ask i)).n = s.n := by simp only [step]; split <;> rfl
    have r : (step s (.ask i)).turn = s.turn := by simp only [step]; split <;> rfl
    have tu := ask_turns s _ t i h0 h1 h2 h3 h4 rfl hp ht ne
    have nx := next_same s _ tu n r
    exact quiet_down hi n tu nx (ask_falls s _ t i h0 h1 h2 h3 h4 rfl hp ht ne tu nl nx tn tm)
  | admit i =>
    have hi : i < s.n := by
      apply Classical.byContradiction; intro no; apply ne; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
    have n : (step s (.admit i)).n = s.n := by simp only [step]; split <;> rfl
    have r : (step s (.admit i)).turn = s.turn := by simp only [step]; split <;> rfl
    have tu := admit_turns s _ t i h0 h1 h2 h3 h4 rfl hp ht ne
    have nx := next_same s _ tu n r
    exact quiet_down hi n tu nx (admit_falls s _ t i h0 h1 h2 h3 h4 rfl hp ht ne tu nl nx tn tm)
  | raise i =>
    have hi : i < s.n := by
      apply Classical.byContradiction; intro no; apply ne; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
    have n : (step s (.raise i)).n = s.n := by simp only [step]; split <;> rfl
    have r : (step s (.raise i)).turn = s.turn := by simp only [step]; split <;> rfl
    have tu := raise_turns s _ t i h0 h1 h2 h3 h4 rfl hp ht ne
    have nx := next_same s _ tu n r
    exact quiet_down hi n tu nx (raise_falls s _ t i h0 h1 h2 h3 h4 rfl hp ht ne tu nl nx tn tm)
  | see i j =>
    have hi : i < s.n := by
      apply Classical.byContradiction; intro no; apply ne; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
    have n : (step s (.see i j)).n = s.n := by simp only [step]; split <;> rfl
    have r : (step s (.see i j)).turn = s.turn := by simp only [step]; split <;> rfl
    have tu := see_turns s _ t i j h0 h1 h2 h3 h4 rfl hp ht ne
    have nx := next_same s _ tu n r
    exact quiet_down hi n tu nx (see_falls s _ t i j h0 h1 h2 h3 h4 rfl hp ht ne tu nl nx tn tm)
  | back i =>
    have hi : i < s.n := by
      apply Classical.byContradiction; intro no; apply ne; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
    have n : (step s (.back i)).n = s.n := by simp only [step]; split <;> rfl
    have r : (step s (.back i)).turn = s.turn := by simp only [step]; split <;> rfl
    have tu := back_turns s _ t i h0 h1 h2 h3 h4 rfl hp ht ne
    have nx := next_same s _ tu n r
    exact quiet_down hi n tu nx (back_falls s _ t i h0 h1 h2 h3 h4 rfl hp ht ne tu nl nx tn tm)
  | retry i =>
    have hi : i < s.n := by
      apply Classical.byContradiction; intro no; apply ne; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
    have n : (step s (.retry i)).n = s.n := by simp only [step]; split <;> rfl
    have r : (step s (.retry i)).turn = s.turn := by simp only [step]; split <;> rfl
    have tu := retry_turns s _ t i h0 h1 h2 h3 h4 rfl hp ht ne
    have nx := next_same s _ tu n r
    exact quiet_down hi n tu nx (retry_falls s _ t i h0 h1 h2 h3 h4 rfl hp ht ne tu nl nx tn tm)
  | settle i =>
    have hi : i < s.n := by
      apply Classical.byContradiction; intro no; apply ne; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
    have n : (step s (.settle i)).n = s.n := by simp only [step]; split <;> rfl
    have r : (step s (.settle i)).turn = s.turn := by simp only [step]; split <;> rfl
    have tu := settle_turns s _ t i h0 h1 h2 h3 h4 rfl hp ht ne
    have nx := next_same s _ tu n r
    exact quiet_down hi n tu nx (settle_falls s _ t i h0 h1 h2 h3 h4 rfl hp ht ne tu nl nx tn tm)
  | enter i =>
    have hi : i < s.n := by
      apply Classical.byContradiction; intro no; apply ne; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
    have n : (step s (.enter i)).n = s.n := by simp only [step]; split <;> rfl
    have r : (step s (.enter i)).turn = s.turn := by simp only [step]; split <;> rfl
    have tu := enter_turns s _ t i h0 h1 h2 h3 h4 rfl hp ht ne
    have nx := next_same s _ tu n r
    exact quiet_down hi n tu nx (enter_falls s _ t i h0 h1 h2 h3 h4 rfl hp ht ne tu nl nx tn tm)
  | leave i =>
    have hi : i < s.n := by
      apply Classical.byContradiction; intro no; apply ne; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
    have n : (step s (.leave i)).n = s.n := by simp only [step]; split <;> rfl
    have r : (step s (.leave i)).turn = s.turn := by simp only [step]; split <;> rfl
    have tu := leave_turns s _ t i h0 h1 h2 h3 h4 rfl hp ht ne
    have nx := next_same s _ tu n r
    exact quiet_down hi n tu nx (leave_falls s _ t i h0 h1 h2 h3 h4 rfl hp ht ne tu nl nx tn tm)
  | keep i =>
    have hi : i < s.n := by
      apply Classical.byContradiction; intro no; apply ne; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
    have n : (step s (.keep i)).n = s.n := by simp only [step]; split <;> rfl
    have r : (step s (.keep i)).turn = s.turn := by simp only [step]; split <;> rfl
    have tu := keep_turns s _ t i h0 h1 h2 h3 h4 rfl hp ht ne
    have nx := next_same s _ tu n r
    exact quiet_down hi n tu nx (keep_falls s _ t i h0 h1 h2 h3 h4 rfl hp ht ne tu nl nx tn tm)
  | lower i =>
    have hi : i < s.n := by
      apply Classical.byContradiction; intro no; apply ne; simp only [step]; rw [if_neg (by intro x; exact no x.1)]
    have n : (step s (.lower i)).n = s.n := by simp only [step]; split <;> rfl
    have r : (step s (.lower i)).turn = s.turn := by simp only [step]; split <;> rfl
    have tu := lower_turns s _ t i h0 h1 h2 h3 h4 rfl hp ht ne
    have nx := next_same s _ tu n r
    exact quiet_down hi n tu nx (lower_falls s _ t i h0 h1 h2 h3 h4 rfl hp ht ne tu nl nx tn tm)

theorem waits (s : State) (a : Action) (t : Nat) (hp : (s.pc t = .gate ∨ s.pc t = .raising ∨ s.pc t = .checking ∨ s.pc t = .backing ∨ s.pc t = .waiting ∨ s.pc t = .settled))
    (hq : (step s a).pc t ≠ .critical) (hn : t < s.n) : ((step s a).pc t = .gate ∨ (step s a).pc t = .raising ∨ (step s a).pc t = .checking ∨ (step s a).pc t = .backing ∨ (step s a).pc t = .waiting ∨ (step s a).pc t = .settled) := by
  obtain ⟨s2, hs⟩ : ∃ s2, s2 = step s a := ⟨_, rfl⟩
  rw [← hs] at hq ⊢
  cases a <;> simp only [step] at hs <;> split at hs <;> have f0 := congrFun (congrArg State.pc hs) t <;>
    clear hs <;> (try dsimp only at f0) <;> grind

theorem wanted {s : State} {t : Nat} (h2 : wants s) (hp : (s.pc t = .gate ∨ s.pc t = .raising ∨ s.pc t = .checking ∨ s.pc t = .backing ∨ s.pc t = .waiting ∨ s.pc t = .settled)) : s.want t = true := by
  cases w : s.want t with
  | true => rfl
  | false => have := (h2 t).1 w; grind

theorem served.holds : served := by
  intro n t ht
  have facts := inv_all (Nat.zero_lt_of_lt ht)
  refine Temporal.leadsTo_of_wider (wider := fun s => (s.pc t = .gate ∨ s.pc t = .raising ∨ s.pc t = .checking ∨ s.pc t = .backing ∨ s.pc t = .waiting ∨ s.pc t = .settled)) (fun s _ hp => .inl hp) ?_
  exact Temporal.leadsTo_of_helper (inv := Temporal.Reachable (begun n) step) founded (fun u => moves u) (· < n)
    (fun run hr => hr)
    (by obtain ⟨run, h⟩ := @Temporal.strong_possible State Action ⟨.start 0⟩ (begun n) step (fun u => moves u)
        exact ⟨run, fun u _ => Temporal.weak_of_strong (h u)⟩)
    (fun _ r => r) (rank t) (fun s u => Temporal.enabled step (moves u) s)
    (fun s h hp _ => by
      obtain ⟨hz, h0, h1, h2, h3, h4⟩ := facts _ h
      subst hz
      apply Classical.byContradiction
      intro none
      exact some_moves s t h0 h1 h2 h3 h4 ht (wanted h2 hp) fun u hu a ha =>
        Classical.byContradiction fun ne => none ⟨u, hu, a, ha, ne⟩)
    (fun s a h hp _ hq => ⟨waits s a t hp hq (by have := (facts _ h).1; omega),
      (Classical.em (step s a = s)).elim (fun e => .inr (by rw [e])) fun ne =>
        .inl (lowered ht s a (facts _ h) (wanted (facts _ h).2.2.2.1 hp) ne)⟩)
    (fun s a u h hp _ hu hq => (Classical.em (step s a = s)).elim (fun e => .inr (by rw [e]; exact hu))
      fun ne => .inl (lowered ht s a (facts _ h) (wanted (facts _ h).2.2.2.1 hp) ne))
    (fun s u h hp _ hu => hu)
    (fun s a u h hp _ hu ha ne hq => lowered ht s a (facts _ h) (wanted (facts _ h).2.2.2.1 hp) ne)

end LamportOneBitFair
