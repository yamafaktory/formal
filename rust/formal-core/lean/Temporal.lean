namespace Temporal

def states {σ α : Type} (init : σ) (step : σ → α → σ) (run : Nat → α) : Nat → σ
  | 0 => init
  | n + 1 => step (states init step run n) (run n)

inductive Reachable {σ α : Type} (init : σ) (step : σ → α → σ) : σ → Prop
  | start : Reachable init step init
  | next {s : σ} (a : α) : Reachable init step s → Reachable init step (step s a)

def reachable {σ α : Type} (init : σ) (step : σ → α → σ) (p : σ → Prop) : Prop :=
  ∃ actions : List α, p (actions.foldl step init)

def fair {α : Type} (a : α) (run : Nat → α) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ run m = a

def always {σ α : Type} (init : σ) (step : σ → α → σ) (p : σ → Prop) : Prop :=
  ∀ s, Reachable init step s → p s

def eventually {σ α : Type} (init : σ) (step : σ → α → σ) (assumed : (Nat → α) → Prop)
    (p : σ → Prop) : Prop :=
  (∃ run, assumed run) ∧ ∀ run, assumed run → ∃ n, p (states init step run n)

def leadsTo {σ α : Type} (init : σ) (step : σ → α → σ) (assumed : (Nat → α) → Prop)
    (p q : σ → Prop) : Prop :=
  (∃ run, assumed run) ∧ ∀ run, assumed run → ∀ n, p (states init step run n) →
    ∃ m, n ≤ m ∧ q (states init step run m)

theorem reachable_states {σ α : Type} {init : σ} {step : σ → α → σ} (run : Nat → α) (n : Nat) :
    Reachable init step (states init step run n) := by
  induction n with
  | zero => exact .start
  | succ n ih => exact .next _ ih

theorem reachable_iff {σ α : Type} {init : σ} {step : σ → α → σ} {p : σ → Prop} :
    reachable init step p ↔ ∃ s, Reachable init step s ∧ p s := by
  constructor
  · intro ⟨actions, holds⟩
    have walked :
        ∀ (l : List α) (s : σ), Reachable init step s → Reachable init step (l.foldl step s) := by
      intro l
      induction l with
      | nil => exact fun _ h => h
      | cons a l ih => exact fun _ h => ih _ (.next a h)
    exact ⟨_, walked actions init .start, holds⟩
  · intro ⟨s, reached, holds⟩
    have : ∃ actions : List α, actions.foldl step init = s := by
      clear holds
      induction reached with
      | start => exact ⟨[], rfl⟩
      | next a _ ih =>
        obtain ⟨l, hl⟩ := ih
        exact ⟨l ++ [a], by rw [List.foldl_append, hl]; rfl⟩
    obtain ⟨actions, rfl⟩ := this
    exact ⟨actions, holds⟩

theorem fair_constant {α : Type} (a : α) : fair a (fun _ => a) :=
  fun n => ⟨n, Nat.le_refl n, rfl⟩

def cycle {α : Type} (first : α) (rest : List α) (n : Nat) : α :=
  (first :: rest).getD (n % (rest.length + 1)) first

theorem fair_cycle {α : Type} (first : α) (rest : List α) (a : α) (listed : a ∈ first :: rest) :
    fair a (cycle first rest) := by
  obtain ⟨i, hi, found⟩ := List.getElem_of_mem listed
  simp only [List.length_cons] at hi
  intro n
  refine ⟨n * (rest.length + 1) + i, ?_, ?_⟩
  · have := Nat.le_mul_of_pos_right n (show 0 < rest.length + 1 by omega)
    omega
  · show (first :: rest).getD ((n * (rest.length + 1) + i) % (rest.length + 1)) first = a
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    simp only [List.getD,
      List.getElem?_eq_getElem (show i < (first :: rest).length by simp; omega), found,
      Option.getD_some]

theorem always_true {σ α : Type} {init : σ} {step : σ → α → σ} :
    always init step (fun _ => True) :=
  fun _ _ => trivial

theorem always_of_inductive {σ α : Type} {init : σ} {step : σ → α → σ} {p : σ → Prop}
    (starts : p init) (kept : ∀ s a, p s → p (step s a)) : always init step p := by
  intro s reached
  induction reached with
  | start => exact starts
  | next a _ ih => exact kept _ a ih

theorem leadsTo_of_measure {σ α : Type} {init : σ} {step : σ → α → σ} {p q inv : σ → Prop}
    {assumed : (Nat → α) → Prop} (a : α) (fairness : ∀ run, assumed run → fair a run)
    (possible : ∃ run, assumed run) (invariant : always init step inv) (μ : σ → Nat)
    (kept : ∀ s b, inv s → p s → ¬ q s → q (step s b) ∨ (p (step s b) ∧ μ (step s b) ≤ μ s))
    (helps : ∀ s, inv s → p s → ¬ q s → q (step s a) ∨ (p (step s a) ∧ μ (step s a) < μ s)) :
    leadsTo init step assumed p q := by
  refine ⟨possible, ?_⟩
  intro run hr n start
  have holds : ∀ j, inv (states init step run j) := fun j => invariant _ (reachable_states run j)
  apply Classical.byContradiction
  intro none
  have noq : ∀ m, n ≤ m → ¬ q (states init step run m) := fun m hm hq => none ⟨m, hm, hq⟩
  have next : ∀ j, n ≤ j → p (states init step run j) →
      p (states init step run (j + 1)) ∧
        μ (states init step run (j + 1)) ≤ μ (states init step run j) := by
    intro j hj hp
    rcases kept _ (run j) (holds j) hp (noq j hj) with h | h
    · exact absurd h (noq (j + 1) (by omega))
    · exact h
  have stay : ∀ d, p (states init step run (n + d)) := by
    intro d
    induction d with
    | zero => exact start
    | succ d ih => exact (next (n + d) (by omega) ih).1
  have mono : ∀ j e, n ≤ j → μ (states init step run (j + e)) ≤ μ (states init step run j) := by
    intro j e hj
    induction e with
    | zero => exact Nat.le_refl _
    | succ e ih =>
      have hp : p (states init step run (j + e)) := by
        have := stay (j + e - n); rwa [show n + (j + e - n) = j + e by omega] at this
      exact Nat.le_trans (next (j + e) (by omega) hp).2 ih
  have drop : ∀ k, ∃ j, n ≤ j ∧ μ (states init step run j) + k ≤ μ (states init step run n) := by
    intro k
    induction k with
    | zero => exact ⟨n, Nat.le_refl _, by omega⟩
    | succ k ih =>
      obtain ⟨j, hj, hd⟩ := ih
      obtain ⟨m, hm, ha⟩ := fairness run hr j
      have hp : p (states init step run m) := by
        have := stay (m - n); rwa [show n + (m - n) = m by omega] at this
      have hmj := mono j (m - j) hj
      rw [show j + (m - j) = m by omega] at hmj
      have h := helps _ (holds m) hp (noq m (by omega))
      rw [← ha] at h
      rcases h with h | ⟨_, hlt⟩
      · exact absurd h (noq (m + 1) (by omega))
      · exact ⟨m + 1, by omega, by
          show μ (step (states init step run m) (run m)) + (k + 1) ≤ _
          omega⟩
  obtain ⟨j, _, hd⟩ := drop (μ (states init step run n) + 1)
  omega

inductive Table (β : Type) where
  | leaf
  | node (left : Table β) (entry : β) (right : Table β)

def Table.get {β : Type} (default : β) : Table β → Nat → β
  | .leaf, _ => default
  | .node left entry right, i =>
    if i = 0 then entry
    else if i % 2 = 1 then left.get default (i / 2)
    else right.get default (i / 2 - 1)

theorem leadsTo_of_ranks {σ α : Type} {init : σ} {step : σ → α → σ} {p q : σ → Prop}
    {assumed : (Nat → α) → Prop} (a : α) (fairness : ∀ run, assumed run → fair a run)
    (possible : ∃ run, assumed run) (n : Nat) (r : Nat → σ) (next : Nat → α → Nat)
    (rank : Nat → Nat) (starts : 0 < n ∧ r 0 = init)
    (closed : ∀ i, i < n → ∀ b, next i b < n ∧ step (r i) b = r (next i b))
    (kept : ∀ i, i < n → ∀ b, p (r i) → ¬ q (r i) →
      q (r (next i b)) ∨ (p (r (next i b)) ∧ rank (next i b) ≤ rank i))
    (helps : ∀ i, i < n → p (r i) → ¬ q (r i) →
      q (r (next i a)) ∨ (p (r (next i a)) ∧ rank (next i a) < rank i)) :
    leadsTo init step assumed p q := by
  have indexed : ∀ run k, states 0 next run k < n ∧
      states init step run k = r (states 0 next run k) := by
    intro run k
    induction k with
    | zero => exact ⟨starts.1, starts.2.symm⟩
    | succ k ih =>
      obtain ⟨hk, hs⟩ := ih
      obtain ⟨hn, he⟩ := closed _ hk (run k)
      refine ⟨hn, ?_⟩
      show step (states init step run k) (run k) = r (next (states 0 next run k) (run k))
      rw [hs, he]
  have lifted : leadsTo 0 next assumed (fun i => p (r i)) (fun i => q (r i)) :=
    leadsTo_of_measure (inv := fun i => i < n) a fairness possible
      (always_of_inductive starts.1 (fun i b h => (closed i h b).1)) rank
      (fun i b hi hp hq => kept i hi b hp hq) (fun i hi hp hq => helps i hi hp hq)
  refine ⟨possible, fun run hr k hp => ?_⟩
  rw [(indexed run k).2] at hp
  obtain ⟨m, hm, hq⟩ := lifted.2 run hr k hp
  exact ⟨m, hm, by rw [(indexed run m).2]; exact hq⟩

def Table.find {β : Type} : Table β → Nat → Option β
  | .leaf, _ => none
  | .node left entry right, i =>
    match i with
    | 0 => some entry
    | i + 1 => bif Nat.beq (i % 2) 0 then left.find (i / 2) else right.find (i / 2)

def Table.every {β : Type} (f : β → Bool) : Table β → Bool
  | .leaf => true
  | .node left entry right => f entry && (left.every f && right.every f)

theorem Table.every_find {β : Type} {f : β → Bool} {t : Table β} (h : t.every f = true) :
    ∀ {i e}, t.find i = some e → f e = true := by
  induction t with
  | leaf => intro i e he; simp [Table.find] at he
  | node left entry right hl hr =>
    simp only [Table.every, Bool.and_eq_true] at h
    intro i e he
    cases i with
    | zero => simp only [Table.find, Option.some.injEq] at he; exact he ▸ h.1
    | succ i =>
      simp only [Table.find] at he
      cases hb : Nat.beq (i % 2) 0 <;> simp only [hb, cond] at he
      · exact hr h.2.2 he
      · exact hl h.2.1 he

protected def row {n : Nat} {β : Type} (values : List β) (size : values.length = n)
    (i : Fin n) : β :=
  values.get (i.cast size.symm)

protected def decideRows {n : Nat} {β : Type} [DecidableEq β] :
    DecidableEq (Fin n → β) := fun f g =>
  decidable_of_iff (∀ i, f i = g i) ⟨funext, fun h _ => h ▸ rfl⟩

protected abbrev Ranked (σ : Type) := σ × Nat × Nat × List Nat

protected def follows {σ α : Type} [DecidableEq σ] [DecidableEq α] (t : Table (Temporal.Ranked σ))
    (step : σ → α → σ) (q : σ → Bool) (fairs : List α) (e : Temporal.Ranked σ) (waits : Bool) :
    List α → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | b :: bs, j :: js =>
    match t.find j with
    | none => false
    | some e' =>
      decide (step e.1 b = e'.1) &&
      (bif waits then q e'.1 || (Nat.blt 0 e'.2.1 && (Nat.blt e'.2.1 e.2.1 ||
        (Nat.beq e'.2.1 e.2.1 && (Nat.beq e'.2.2.1 e.2.2.1 &&
          (Nat.blt e.2.2.1 fairs.length && !decide (fairs[e.2.2.1]? = some b)))))) else true) &&
      Temporal.follows t step q fairs e waits bs js

protected def checked {σ α : Type} [DecidableEq σ] [DecidableEq α] (init : σ) (step : σ → α → σ)
    (p q : σ → Prop) [DecidablePred p] [DecidablePred q] (fairs actions : List α)
    (t : Table (Temporal.Ranked σ)) : Bool :=
  (match t.find 0 with
    | none => false
    | some e => decide (e.1 = init)) &&
  t.every fun e =>
    (Nat.blt 0 e.2.1 || !decide (p e.1) || decide (q e.1)) &&
      Temporal.follows t step (fun s => decide (q s)) fairs e
        (Nat.blt 0 e.2.1 && !decide (q e.1)) actions e.2.2.2

protected theorem follows_spec {σ α : Type} [DecidableEq σ] [DecidableEq α]
    {t : Table (Temporal.Ranked σ)}
    {step : σ → α → σ} {q : σ → Bool} {fairs : List α} {e : Temporal.Ranked σ} {waits : Bool} :
    ∀ {bs : List α} {js : List Nat}, Temporal.follows t step q fairs e waits bs js = true →
    ∀ b ∈ bs,
      ∃ j e', t.find j = some e' ∧ step e.1 b = e'.1 ∧
        (waits = true → q e'.1 = true ∨ (0 < e'.2.1 ∧ (e'.2.1 < e.2.1 ∨ (e'.2.1 = e.2.1 ∧
          e'.2.2.1 = e.2.2.1 ∧ e.2.2.1 < fairs.length ∧ fairs[e.2.2.1]? ≠ some b))))
  | [], _, _, b, hb => by simp at hb
  | _ :: _, [], h, _, _ => by simp [Temporal.follows] at h
  | c :: cs, j :: js, h, b, hb => by
    simp only [Temporal.follows] at h
    cases hj : t.find j with
    | none => simp [hj] at h
    | some e' =>
      simp only [hj, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hb with same | hb
      · subst same
        refine ⟨j, e', hj, h.1.1, fun hw => ?_⟩
        have hk := h.1.2
        simpa only [hw, Bool.cond_true, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq,
          Bool.not_eq_true', decide_eq_false_iff_not] using hk
      · exact Temporal.follows_spec h.2 b hb

theorem leadsTo_of_checked {σ α : Type} [DecidableEq σ] [DecidableEq α] {init : σ}
    {step : σ → α → σ} {p q : σ → Prop} [DecidablePred p] [DecidablePred q]
    {assumed : (Nat → α) → Prop} (fairs : List α)
    (fairness : ∀ run, assumed run → ∀ a ∈ fairs, fair a run) (possible : ∃ run, assumed run)
    (actions : List α) (complete : ∀ b, b ∈ actions) (t : Table (Temporal.Ranked σ))
    (h : Temporal.checked init step p q fairs actions t = true) :
    leadsTo init step assumed p q := by
  simp only [Temporal.checked, Bool.and_eq_true] at h
  have entry : ∀ {i e}, t.find i = some e → ∀ b, ∃ j e', t.find j = some e' ∧
      step e.1 b = e'.1 ∧ (0 < e.2.1 → ¬ q e.1 → q e'.1 ∨ (0 < e'.2.1 ∧ (e'.2.1 < e.2.1 ∨
        (e'.2.1 = e.2.1 ∧ e'.2.2.1 = e.2.2.1 ∧ e.2.2.1 < fairs.length ∧
          fairs[e.2.2.1]? ≠ some b)))) := by
    intro i e he b
    have here := Table.every_find h.2 he
    simp only [Bool.and_eq_true] at here
    obtain ⟨j, e', hj, hs, hk⟩ := Temporal.follows_spec here.2 b (complete b)
    exact ⟨j, e', hj, hs, fun hr hq => by simpa using hk (by simp [hr, hq])⟩
  have reach : ∀ run n, ∃ i e, t.find i = some e ∧ states init step run n = e.1 := by
    intro run n
    induction n with
    | zero =>
      cases h0 : t.find 0 with
      | none => simp [h0] at h
      | some e => simp [h0] at h; exact ⟨0, e, h0, h.1.symm⟩
    | succ n ih =>
      obtain ⟨i, e, he, hs⟩ := ih
      obtain ⟨j, e', hj, hn, _⟩ := entry he (run n)
      exact ⟨j, e', hj, by show step (states init step run n) (run n) = _; rw [hs, hn]⟩
  refine ⟨possible, fun run hr n hp => ?_⟩
  have descend : ∀ k n i e, t.find i = some e → states init step run n = e.1 → e.2.1 = k →
      0 < k → ∃ m, n ≤ m ∧ q (states init step run m) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ihk =>
      intro n i e he hs hrank hpos
      have move : ∀ l, n ≤ l → ∀ i' e', t.find i' = some e' → states init step run l = e'.1 →
          e'.2.1 = k → (∃ m, n ≤ m ∧ q (states init step run m)) ∨
            (e'.2.2.1 < fairs.length ∧ fairs[e'.2.2.1]? ≠ some (run l) ∧
              ∃ j e'', t.find j = some e'' ∧ states init step run (l + 1) = e''.1 ∧
                e''.2.1 = k ∧ e''.2.2.1 = e'.2.2.1) := by
        intro l hl i' e' he' hs' hrank'
        by_cases hq : q e'.1
        · exact Or.inl ⟨l, hl, hs' ▸ hq⟩
        · obtain ⟨j, e'', hj, hn, hk⟩ := entry he' (run l)
          have hs'' : states init step run (l + 1) = e''.1 := by
            show step (states init step run l) (run l) = _
            rw [hs', hn]
          rcases hk (hrank' ▸ hpos) hq with hq'' | ⟨hpos'', hlt | ⟨hsame, hhelp, hin, hnot⟩⟩
          · exact Or.inl ⟨l + 1, Nat.le_succ_of_le hl, hs'' ▸ hq''⟩
          · obtain ⟨m, hm, hqm⟩ := ihk e''.2.1 (hrank' ▸ hlt) (l + 1) j e'' hj hs'' rfl hpos''
            exact Or.inl ⟨m, Nat.le_trans (Nat.le_succ_of_le hl) hm, hqm⟩
          · exact Or.inr ⟨hin, hnot, j, e'', hj, hs'', hsame.trans hrank', hhelp⟩
      rcases move n (Nat.le_refl n) i e he hs hrank with done | ⟨hin, _⟩
      · exact done
      · obtain ⟨m, hm, hma⟩ := fairness run hr _ (List.getElem_mem hin) n
        have walk : ∀ d, (∃ l, n ≤ l ∧ q (states init step run l)) ∨ ∃ i' e',
            t.find i' = some e' ∧ states init step run (n + d) = e'.1 ∧ e'.2.1 = k ∧
              e'.2.2.1 = e.2.2.1 := by
          intro d
          induction d with
          | zero => exact Or.inr ⟨i, e, he, hs, hrank, rfl⟩
          | succ d ih =>
            rcases ih with done | ⟨i', e', he', hs', hrank', hhelp'⟩
            · exact Or.inl done
            · rcases move (n + d) (Nat.le_add_right _ _) i' e' he' hs' hrank' with
                done | ⟨_, _, j, e'', hj, hs'', hrank'', hhelp''⟩
              · exact Or.inl done
              · exact Or.inr ⟨j, e'', hj, hs'', hrank'', hhelp''.trans hhelp'⟩
        rcases walk (m - n) with done | ⟨i', e', he', hs', hrank', hhelp'⟩
        · exact done
        · rw [Nat.add_sub_cancel' hm] at hs'
          rcases move m hm i' e' he' hs' hrank' with done | ⟨_, hnot, _⟩
          · exact done
          · exact absurd (by rw [hhelp', hma, List.getElem?_eq_getElem hin]) hnot
  obtain ⟨i, e, he, hs⟩ := reach run n
  by_cases hq : q e.1
  · exact ⟨n, Nat.le_refl n, hs ▸ hq⟩
  · have here := Table.every_find h.2 he
    simp only [Bool.and_eq_true] at here
    exact descend e.2.1 n i e he hs rfl (by simpa [show p e.1 from hs ▸ hp, hq] using here.1)

theorem leadsTo_of_everywhere {σ α : Type} {init : σ} {step : σ → α → σ}
    {assumed : (Nat → α) → Prop} {p q : σ → Prop}
    (everywhere : leadsTo init step assumed (fun _ => True) q) : leadsTo init step assumed p q :=
  ⟨everywhere.1, fun run holds n _ => everywhere.2 run holds n trivial⟩

theorem leadsTo_of_fair_step {σ α : Type} {init : σ} {step : σ → α → σ} {p q inv : σ → Prop}
    {assumed : (Nat → α) → Prop} (a : α) (fairness : ∀ run, assumed run → fair a run)
    (possible : ∃ run, assumed run) (invariant : always init step inv)
    (kept : ∀ s b, inv s → p s → ¬ q s → p (step s b) ∨ q (step s b))
    (helps : ∀ s, inv s → p s → ¬ q s → q (step s a)) :
    leadsTo init step assumed p q :=
  leadsTo_of_measure a fairness possible invariant (fun _ => 0)
    (fun s b hi hp hq => (kept s b hi hp hq).elim (fun h => Or.inr ⟨h, Nat.le_refl _⟩) Or.inl)
    (fun s hi hp hq => Or.inl (helps s hi hp hq))

theorem leadsTo_trans {σ α : Type} {init : σ} {step : σ → α → σ} {assumed : (Nat → α) → Prop}
    {p q r : σ → Prop} (first : leadsTo init step assumed p q)
    (second : leadsTo init step assumed q r) : leadsTo init step assumed p r := by
  refine ⟨first.1, ?_⟩
  intro run holds n hp
  obtain ⟨m, hm, hq⟩ := first.2 run holds n hp
  obtain ⟨k, hk, hr⟩ := second.2 run holds m hq
  exact ⟨k, by omega, hr⟩

theorem leadsTo_of_imp {σ α : Type} {init : σ} {step : σ → α → σ} {assumed : (Nat → α) → Prop}
    {p q : σ → Prop} (possible : ∃ run, assumed run) (implies : ∀ s, p s → q s) :
    leadsTo init step assumed p q :=
  ⟨possible, fun _ _ n hp => ⟨n, Nat.le_refl n, implies _ hp⟩⟩

theorem leadsTo_or {σ α : Type} {init : σ} {step : σ → α → σ} {assumed : (Nat → α) → Prop}
    {p₁ p₂ q : σ → Prop} (first : leadsTo init step assumed p₁ q)
    (second : leadsTo init step assumed p₂ q) :
    leadsTo init step assumed (fun s => p₁ s ∨ p₂ s) q :=
  ⟨first.1, fun run holds n hp => hp.elim (first.2 run holds n) (second.2 run holds n)⟩

theorem eventually_of_leadsTo {σ α : Type} {init : σ} {step : σ → α → σ}
    {assumed : (Nat → α) → Prop} {p q : σ → Prop} (starts : p init)
    (leads : leadsTo init step assumed p q) : eventually init step assumed q := by
  refine ⟨leads.1, ?_⟩
  intro run holds
  obtain ⟨m, _, hq⟩ := leads.2 run holds 0 starts
  exact ⟨m, hq⟩

def progress {σ α : Type} (step : σ → α → σ) (start : σ) (run : Nat → α) : Prop :=
  ∀ n, (∃ a, step (states start step run n) a ≠ states start step run n) →
    ∃ m, n ≤ m ∧ states start step run (m + 1) ≠ states start step run m

def stable {σ α : Type} (initial : σ → Prop) (step : σ → α → σ) (p : σ → Prop) : Prop :=
  ∀ start, initial start → ∀ run, progress step start run →
    ∃ n, ∀ m, n ≤ m → p (states start step run m)

theorem progress_possible {σ α : Type} [Nonempty α] (step : σ → α → σ) (start : σ) :
    ∃ run, progress step start run := by
  classical
  let pick : σ → α := fun s =>
    if h : ∃ a, step s a ≠ s then Classical.choose h else Classical.choice inferInstance
  let walk : Nat → σ := fun n => Nat.rec start (fun _ s => step s (pick s)) n
  have same : ∀ n, states start step (fun n => pick (walk n)) n = walk n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => show step _ _ = step (walk n) (pick (walk n)); rw [ih]
  refine ⟨fun n => pick (walk n), fun n enabled => ⟨n, Nat.le_refl n, ?_⟩⟩
  simp only [same] at enabled ⊢
  show step (walk n) (pick (walk n)) ≠ walk n
  simp only [pick, enabled, ↓reduceDIte]
  exact Classical.choose_spec enabled

theorem stable_of_measure {σ α : Type} {initial : σ → Prop} {step : σ → α → σ}
    {p inv : σ → Prop} (starts : ∀ s, initial s → inv s) (keeps : ∀ s a, inv s → inv (step s a))
    (closed : ∀ s a, inv s → p s → p (step s a))
    (enabled : ∀ s, inv s → ¬ p s → ∃ a, step s a ≠ s) (μ : σ → Nat)
    (drops : ∀ s a, inv s → ¬ p s → step s a ≠ s → μ (step s a) < μ s) :
    stable initial step p := by
  intro start initially run moving
  have holds : ∀ n, inv (states start step run n) := by
    intro n
    induction n with
    | zero => exact starts _ initially
    | succ n ih => exact keeps _ _ ih
  have reached : ∃ n, p (states start step run n) := by
    apply Classical.byContradiction
    intro never
    have fails : ∀ n, ¬ p (states start step run n) := fun n h => never ⟨n, h⟩
    have down : ∀ n, μ (states start step run (n + 1)) ≤ μ (states start step run n) := by
      intro n
      by_cases moved : states start step run (n + 1) = states start step run n
      · rw [moved]; exact Nat.le_refl _
      · exact Nat.le_of_lt (drops _ _ (holds n) (fails n) moved)
    have below : ∀ n k, μ (states start step run (n + k)) ≤ μ (states start step run n) := by
      intro n k
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih => exact Nat.le_trans (down (n + k)) ih
    have fall : ∀ k, ∃ n, μ (states start step run n) + k ≤ μ (states start step run 0) := by
      intro k
      induction k with
      | zero => exact ⟨0, by omega⟩
      | succ k ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨m, hm, moved⟩ := moving n (enabled _ (holds n) (fails n))
        have lt := drops _ _ (holds m) (fails m) moved
        have le := below n (m - n)
        rw [show n + (m - n) = m by omega] at le
        exact ⟨m + 1, by
          show μ (step (states start step run m) (run m)) + (k + 1) ≤ _
          omega⟩
    obtain ⟨n, hn⟩ := fall (μ (states start step run 0) + 1)
    omega
  obtain ⟨n, hp⟩ := reached
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => exact hp
  | succ k ih => exact closed _ _ (holds _) (ih (by omega))

end Temporal
