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
      · exact Nat.le_of_eq (congrArg μ moved)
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

def taken {σ α : Type} (step : σ → α → σ) (group : α → Prop) (s t : σ) : Prop :=
  t ≠ s ∧ ∃ a, group a ∧ step s a = t

def enabled {σ α : Type} (step : σ → α → σ) (group : α → Prop) (s : σ) : Prop :=
  ∃ a, group a ∧ step s a ≠ s

def weak {σ α : Type} (init : σ) (step : σ → α → σ) (group : α → Prop) (run : Nat → α) : Prop :=
  ∀ n, (∀ m, n ≤ m → enabled step group (states init step run m)) →
    ∃ m, n ≤ m ∧ taken step group (states init step run m) (states init step run (m + 1))

def strong {σ α : Type} (init : σ) (step : σ → α → σ) (group : α → Prop) (run : Nat → α) : Prop :=
  (∀ n, ∃ m, n ≤ m ∧ enabled step group (states init step run m)) →
    ∀ n, ∃ m, n ≤ m ∧ taken step group (states init step run m) (states init step run (m + 1))

theorem weak_of_strong {σ α : Type} {init : σ} {step : σ → α → σ} {group : α → Prop}
    {run : Nat → α} (h : strong init step group run) : weak init step group run := by
  intro n on
  exact h (fun k => ⟨max n k, Nat.le_max_right n k, on _ (Nat.le_max_left n k)⟩) n

def total (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => total f n + f (n + 1)

theorem total_le {f g : Nat → Nat} (h : ∀ j, f j ≤ g j) (n : Nat) : total f n ≤ total g n := by
  induction n with
  | zero => exact h 0
  | succ n ih => exact Nat.add_le_add ih (h _)

theorem total_lt {f g : Nat → Nat} (h : ∀ j, f j ≤ g j) {i : Nat} (lt : f i < g i) :
    ∀ {n : Nat}, i ≤ n → total f n < total g n := by
  intro n
  induction n with
  | zero => intro hi; obtain rfl := Nat.le_zero.mp hi; exact lt
  | succ n ih =>
    intro hi
    rcases Nat.lt_or_ge n i with far | near
    · obtain rfl : i = n + 1 := by omega
      exact Nat.add_lt_add_of_le_of_lt (total_le h n) lt
    · exact Nat.add_lt_add_of_lt_of_le (ih near) (h _)

theorem least {p : Nat → Prop} (f : Nat → Nat) (some : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, p j → f i ≤ f j := by
  obtain ⟨i, hi⟩ := some
  generalize hk : f i = k
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    by_cases h : ∃ j, p j ∧ f j < k
    · obtain ⟨j, hj, lt⟩ := h
      exact ih _ lt j hj rfl
    · exact ⟨i, hi, fun j hj => by
        rw [hk]; exact Nat.le_of_not_lt fun lt => h ⟨j, hj, lt⟩⟩

theorem served_possible {σ α : Type} [Nonempty α] (init : σ) (step : σ → α → σ)
    (wants : Nat → σ → Prop) (serves : Nat → σ → α → Prop)
    (able : ∀ i s, wants i s → ∃ a, serves i s a) :
    ∃ run, ∀ i, (∀ n, ∃ m, n ≤ m ∧ wants i (states init step run m)) →
      ∀ n, ∃ m, n ≤ m ∧ serves i (states init step run m) (run m) := by
  classical
  have choice : ∀ c : σ × (Nat → Nat), ∃ a : α, ∃ i : Nat,
      (∃ j, wants j c.1) →
        serves i c.1 a ∧
          ∀ j, wants j c.1 → i + c.2 i ≤ j + c.2 j := by
    intro c
    by_cases h : ∃ j, wants j c.1
    · obtain ⟨i, hi, low⟩ := least (fun j => j + c.2 j) h
      obtain ⟨a, ha⟩ := able i c.1 hi
      exact ⟨a, i, fun _ => ⟨ha, low⟩⟩
    · exact ⟨Classical.choice inferInstance, 0, fun on => absurd on h⟩
  let act c := Classical.choose (choice c)
  let who c := Classical.choose (Classical.choose_spec (choice c))
  have good : ∀ c : σ × (Nat → Nat), (∃ j, wants j c.1) →
      serves (who c) c.1 (act c) ∧
        ∀ j, wants j c.1 → who c + c.2 (who c) ≤ j + c.2 j :=
    fun c => Classical.choose_spec (Classical.choose_spec (choice c))
  let next : σ × (Nat → Nat) → σ × (Nat → Nat) := fun c =>
    (step c.1 (act c),
      fun j => if (∃ j, wants j c.1) ∧ j = who c then c.2 j + 1 else c.2 j)
  let walk : Nat → σ × (Nat → Nat) := fun n => Nat.rec (init, fun _ => 0) (fun _ c => next c) n
  have walked : ∀ n, states init step (fun n => act (walk n)) n = (walk n).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [states, ih]; rfl
  refine ⟨fun n => act (walk n), fun i often n => Classical.byContradiction fun never => ?_⟩
  simp only [walked] at often never
  have idle : ∀ m, n ≤ m → (∃ j, wants j (walk m).1) → who (walk m) ≠ i := by
    intro m hm on same
    obtain ⟨served, _⟩ := good _ on
    exact never ⟨m, hm, same ▸ served⟩
  have grows : ∀ m j, (walk m).2 j ≤ (walk (m + 1)).2 j := by
    intro m j
    show (walk m).2 j ≤ if _ then (walk m).2 j + 1 else (walk m).2 j
    split
    · exact Nat.le_succ _
    · exact Nat.le_refl _
  have fixed : ∀ k, (walk (n + k)).2 i = (walk n).2 i := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show (if _ then _ else _) = _
      rw [ite_eq_right fun h => idle (n + k) (Nat.le_add_right n k) h.1 h.2.symm]
      exact ih
  let bound := i + (walk n).2 i
  let room : Nat → Nat → Nat := fun m j => bound + 1 - (j + (walk m).2 j)
  have shrinks : ∀ m j, room (m + 1) j ≤ room m j := by
    intro m j
    have := grows m j
    show bound + 1 - _ ≤ bound + 1 - _
    omega
  have spent : ∀ left m, n ≤ m → total (room m) bound = left → False := by
    intro left
    induction left using Nat.strongRecOn with
    | ind left ih =>
      intro m hm hl
      obtain ⟨m', later, on⟩ := often m
      have falls : ∀ k, total (room (m + k)) bound ≤ total (room m) bound := by
        intro k
        induction k with
        | zero => exact Nat.le_refl _
        | succ k ih => exact Nat.le_trans (total_le (shrinks (m + k)) bound) ih
      have fallen : total (room m') bound ≤ left := by
        have := falls (m' - m)
        rwa [Nat.add_sub_cancel' later, hl] at this
      have low := (good (walk m') ⟨i, on⟩).2 i on
      have same : (walk m').2 i = (walk n).2 i := by
        have := fixed (m' - n)
        rwa [Nat.add_sub_cancel' (Nat.le_trans hm later)] at this
      rw [same] at low
      have rises : (walk (m' + 1)).2 (who (walk m')) = (walk m').2 (who (walk m')) + 1 :=
        ite_eq_left ⟨⟨i, on⟩, rfl⟩
      have less : room (m' + 1) (who (walk m')) < room m' (who (walk m')) := by
        show bound + 1 - _ < bound + 1 - _
        have : who (walk m') + (walk m').2 (who (walk m')) ≤ bound := low
        omega
      have drop := total_lt (shrinks m') less (n := bound)
        (Nat.le_trans (Nat.le_add_right _ _) low)
      exact ih _ (Nat.lt_of_lt_of_le drop fallen) (m' + 1) (by omega) rfl
  exact spent _ n (Nat.le_refl n) rfl

theorem strong_possible {σ α : Type} [Nonempty α] (init : σ) (step : σ → α → σ)
    (groups : Nat → α → Prop) : ∃ run, ∀ i, strong init step (groups i) run := by
  obtain ⟨run, served⟩ := served_possible init step (fun i => enabled step (groups i))
    (fun i s a => groups i a ∧ step s a ≠ s) (fun _ _ on => on)
  refine ⟨run, fun i often n => ?_⟩
  obtain ⟨m, hm, member, moves⟩ := served i often n
  exact ⟨m, hm, moves, run m, member, rfl⟩

theorem not_less_self {β : Type} {less : β → β → Prop} (founded : WellFounded less) (k : β) :
    ¬ less k k := by
  induction k using founded.induction with
  | _ k ih => exact fun lower => ih k lower lower

theorem leadsTo_of_drops {σ α β : Type} {init : σ} {step : σ → α → σ}
    {assumed : (Nat → α) → Prop} {p q : σ → Prop} {less : β → β → Prop}
    (founded : WellFounded less) (μ : σ → β) (possible : ∃ run, assumed run)
    (drops : ∀ run, assumed run → ∀ n, p (states init step run n) →
      ∃ m, n ≤ m ∧ (q (states init step run m) ∨
        p (states init step run m) ∧
          less (μ (states init step run m)) (μ (states init step run n)))) :
    leadsTo init step assumed p q := by
  refine ⟨possible, fun run holds n hp => ?_⟩
  generalize hk : μ (states init step run n) = k
  induction k using founded.induction generalizing n with
  | _ k ih =>
    obtain ⟨m, hm, hq | ⟨hp', lower⟩⟩ := drops run holds n hp
    · exact ⟨m, hm, hq⟩
    · obtain ⟨m', hm', hq⟩ := ih _ (hk ▸ lower) m hp' rfl
      exact ⟨m', Nat.le_trans hm hm', hq⟩

theorem drops_or_stays {σ α β ι : Type} {init : σ} {step : σ → α → σ} {p q inv : σ → Prop}
    {less : β → β → Prop} (invariant : always init step inv) (μ : σ → β) (helper : σ → ι)
    (kept : ∀ s a, inv s → p s → ¬ q s → q (step s a) ∨ p (step s a) ∧
      (less (μ (step s a)) (μ s) ∨ μ (step s a) = μ s ∧ helper (step s a) = helper s))
    (run : Nat → α) (n : Nat) (hp : p (states init step run n)) :
    (∃ m, n ≤ m ∧ (q (states init step run m) ∨ p (states init step run m) ∧
      less (μ (states init step run m)) (μ (states init step run n)))) ∨
    ∀ m, n ≤ m → p (states init step run m) ∧ ¬ q (states init step run m) ∧
      μ (states init step run m) = μ (states init step run n) ∧
      helper (states init step run m) = helper (states init step run n) := by
  classical
  by_cases h : ∃ m, n ≤ m ∧ (q (states init step run m) ∨ p (states init step run m) ∧
      less (μ (states init step run m)) (μ (states init step run n)))
  · exact .inl h
  · refine .inr fun m hm => ?_
    have no : ∀ m, n ≤ m → ¬ q (states init step run m) := fun m hm hq => h ⟨m, hm, .inl hq⟩
    induction m with
    | zero => obtain rfl := Nat.le_zero.mp hm; exact ⟨hp, no _ hm, rfl, rfl⟩
    | succ m ih =>
      rcases Nat.lt_or_ge m n with before | after
      · obtain rfl : n = m + 1 := by omega
        exact ⟨hp, no _ hm, rfl, rfl⟩
      · obtain ⟨hp', hq', same, sameHelper⟩ := ih after
        rcases kept _ (run m) (invariant _ (reachable_states run m)) hp' hq' with
          hq | ⟨hp'', lower | ⟨eq, eqHelper⟩⟩
        · exact absurd hq (no _ hm)
        · exact absurd ⟨m + 1, hm, .inr ⟨hp'', same ▸ lower⟩⟩ h
        · exact ⟨hp'', no _ hm, eq.trans same, eqHelper.trans sameHelper⟩

theorem drops_when_taken {σ α β ι : Type} {init : σ} {step : σ → α → σ} {p q inv : σ → Prop}
    {less : β → β → Prop} {groups : ι → α → Prop} (invariant : always init step inv) (μ : σ → β)
    (helper : σ → ι)
    (helps : ∀ s a, inv s → p s → ¬ q s → groups (helper s) a → step s a ≠ s →
      q (step s a) ∨ p (step s a) ∧ less (μ (step s a)) (μ s))
    {run : Nat → α} {n : Nat}
    (stays : ∀ m, n ≤ m → p (states init step run m) ∧ ¬ q (states init step run m) ∧
      μ (states init step run m) = μ (states init step run n) ∧
      helper (states init step run m) = helper (states init step run n))
    (moved : ∃ m, n ≤ m ∧ taken step (groups (helper (states init step run n)))
      (states init step run m) (states init step run (m + 1))) :
    ∃ m, n ≤ m ∧ (q (states init step run m) ∨ p (states init step run m) ∧
      less (μ (states init step run m)) (μ (states init step run n))) := by
  obtain ⟨m, hm, moves, a, member, same⟩ := moved
  obtain ⟨hp, hq, level, sameHelper⟩ := stays m hm
  have := helps _ a (invariant _ (reachable_states run m)) hp hq (sameHelper ▸ member)
    (same ▸ moves)
  rw [same, level] at this
  exact ⟨m + 1, Nat.le_succ_of_le hm, this⟩

theorem leadsTo_of_weak {σ α β ι : Type} {init : σ} {step : σ → α → σ} {p q inv : σ → Prop}
    {assumed : (Nat → α) → Prop} {less : β → β → Prop} (founded : WellFounded less)
    (groups : ι → α → Prop) (fairness : ∀ run, assumed run → ∀ i, weak init step (groups i) run)
    (possible : ∃ run, assumed run) (invariant : always init step inv) (μ : σ → β)
    (helper : σ → ι)
    (kept : ∀ s a, inv s → p s → ¬ q s → q (step s a) ∨ p (step s a) ∧
      (less (μ (step s a)) (μ s) ∨ μ (step s a) = μ s ∧ helper (step s a) = helper s))
    (ready : ∀ s, inv s → p s → ¬ q s → enabled step (groups (helper s)) s)
    (helps : ∀ s a, inv s → p s → ¬ q s → groups (helper s) a → step s a ≠ s →
      q (step s a) ∨ p (step s a) ∧ less (μ (step s a)) (μ s)) :
    leadsTo init step assumed p q := by
  refine leadsTo_of_drops founded μ possible fun run holds n hp => ?_
  rcases drops_or_stays invariant μ helper kept run n hp with done | stays
  · exact done
  · refine drops_when_taken invariant μ helper helps stays (fairness run holds _ n fun m hm => ?_)
    obtain ⟨hp', hq', _, same⟩ := stays m hm
    exact same ▸ ready _ (invariant _ (reachable_states run m)) hp' hq'

theorem leadsTo_of_strong {σ α β ι : Type} {init : σ} {step : σ → α → σ} {p q inv : σ → Prop}
    {assumed : (Nat → α) → Prop} {less : β → β → Prop} (founded : WellFounded less)
    (groups : ι → α → Prop)
    (fairness : ∀ run, assumed run → ∀ i, strong init step (groups i) run)
    (possible : ∃ run, assumed run) (invariant : always init step inv) (μ : σ → β)
    (helper : σ → ι)
    (kept : ∀ s a, inv s → p s → ¬ q s → q (step s a) ∨ p (step s a) ∧
      (less (μ (step s a)) (μ s) ∨ μ (step s a) = μ s ∧ helper (step s a) = helper s))
    (opens : ∀ i k, leadsTo init step assumed (fun s => p s ∧ helper s = i ∧ μ s = k)
      (fun s => q s ∨ less (μ s) k ∨ enabled step (groups i) s))
    (helps : ∀ s a, inv s → p s → ¬ q s → groups (helper s) a → step s a ≠ s →
      q (step s a) ∨ p (step s a) ∧ less (μ (step s a)) (μ s)) :
    leadsTo init step assumed p q := by
  refine leadsTo_of_drops founded μ possible fun run holds n hp => ?_
  rcases drops_or_stays invariant μ helper kept run n hp with done | stays
  · exact done
  · refine drops_when_taken invariant μ helper helps stays (fairness run holds _ (fun k => ?_) n)
    have after := Nat.le_max_left n k
    obtain ⟨hp', _, level, same⟩ := stays _ after
    obtain ⟨m, hm, hq | lower | on⟩ := (opens _ _).2 run holds (max n k) ⟨hp', same, level⟩
    · exact absurd hq (stays m (Nat.le_trans after hm)).2.1
    · rw [(stays m (Nat.le_trans after hm)).2.2.1] at lower
      exact absurd lower (not_less_self founded _)
    · exact ⟨m, Nat.le_trans (Nat.le_max_right n k) hm, on⟩

end Temporal
