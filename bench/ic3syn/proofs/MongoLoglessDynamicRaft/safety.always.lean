namespace MongoLoglessDynamicRaft.Proof

theorem overlap_self (x : List Nat) : overlap x x := by
  intro p q ⟨np, sp, lp⟩ ⟨nq, sq, lq⟩
  by_cases h : ∃ v, v ∈ p ∧ v ∈ q
  · exact h
  · have apart : (p ++ q).Nodup :=
      List.nodup_append.mpr ⟨np, nq, fun a ha b hb e => h ⟨a, ha, e ▸ hb⟩⟩
    have := apart.length_le_of_subset fun v mv => (List.mem_append.mp mv).elim (sp v) (sq v)
    rw [List.length_append] at this
    omega

theorem overlap_comm {x y : List Nat} (h : overlap x y) : overlap y x := by
  intro p q hp hq
  obtain ⟨v, a, b⟩ := h q p hq hp
  exact ⟨v, b, a⟩

/-- Some quorum of the configuration of `i` holds no newer configuration. -/
def Active (s : State) (i : Nat) : Prop :=
  ∃ q, quorum (s.config i) q ∧ ∀ n ∈ q, ¬ newer s n i

structure Good (s : State) : Prop where
  one : ∀ i j, s.primary i = true → s.primary j = true → s.currentTerm i = s.currentTerm j → i = j
  own : ∀ i, s.primary i = true → s.configTerm i = s.currentTerm i
  same : ∀ i j, s.configVersion i = s.configVersion j → s.configTerm i = s.configTerm j →
    s.config i = s.config j
  newest : ∀ p i, s.primary p = true → s.configTerm i = s.currentTerm p →
    s.configVersion i ≤ s.configVersion p
  meet : ∀ i j, Active s i → Active s j → overlap (s.config i) (s.config j)
  safe : ∀ i j, Active s j → ∀ q, quorum (s.config j) q →
    ∃ n ∈ q, s.configTerm i ≤ s.currentTerm n

theorem good_init : Good init := by
  refine ⟨by simp [init], by simp [init], by simp [init], by simp [init], ?_, ?_⟩
  · intro i j _ _
    exact overlap_self _
  · intro i j _ q hq
    obtain ⟨_, _, many⟩ := hq
    match q, many with
    | [], many => simp at many
    | n :: _, _ => exact ⟨n, by simp, by simp [init]⟩

theorem good_reconfig {s : State} (h : Good s) (i : Nat) (new q : List Nat) :
    Good (step s (.reconfig i new q)) := by
  simp only [step]
  split
  case isFalse => exact h
  case isTrue guard =>
  obtain ⟨one, own, same, newest, meet, safe⟩ := h
  obtain ⟨lead, ⟨term, hq, all⟩, _, over, _⟩ := guard
  have active : Active s i := ⟨q, hq, fun n mn => by
    have := all n mn
    simp only [newer]
    omega⟩
  have top : ∀ j, s.configTerm j ≤ s.currentTerm i := by
    intro j
    obtain ⟨n, mn, le⟩ := safe j i active q hq
    have := all n mn
    omega
  have before : ∀ j, j ≠ i → Active { s with
      configTerm := fun j => if j = i then s.currentTerm i else s.configTerm j,
      configVersion := fun j => if j = i then s.configVersion i + 1 else s.configVersion j,
      config := fun j => if j = i then new else s.config j } j → Active s j := by
    intro j ne ⟨p, hp, old⟩
    simp only [ne, if_false] at hp
    refine ⟨p, hp, fun n mn => ?_⟩
    have was := old n mn
    simp only [newer, ne, if_false] at was ⊢
    have := newest i n lead
    by_cases e : n = i
    · subst e
      simp only [if_true] at was
      omega
    · simpa only [e, if_false] using was
  have joined : ∀ j, j ≠ i → Active s j → overlap new (s.config j) := by
    intro j ne act
    have both := meet i j active act
    by_cases e : s.configVersion i = s.configVersion j ∧ s.configTerm i = s.configTerm j
    · rw [← same i j e.1 e.2]
      exact overlap_comm over
    · exfalso
      obtain ⟨p, hp, old⟩ := act
      obtain ⟨n, mn, mp⟩ := both q p hq hp
      have a := all n mn
      have b := old n mp
      have c := top j
      have d := newest i j lead
      simp only [newer] at b
      omega
  refine ⟨one, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; have := own j; grind
  · intro j k; have := newest i j lead; have := newest i k lead; have := same j k; grind
  · intro p j hp; have := newest p j hp; have := newest p i hp; have := one p i hp lead; grind
  · intro j k aj ak
    by_cases ej : j = i <;> by_cases ek : k = i
    · subst ej; subst ek; exact overlap_self _
    · subst ej; simpa [ek] using joined k ek (before k ek ak)
    · subst ek; simpa [ej] using overlap_comm (joined j ej (before j ej aj))
    · simpa [ej, ek] using meet j k (before j ej aj) (before k ek ak)
  · intro j k ak p hp
    have low : (if j = i then s.currentTerm i else s.configTerm j) ≤ s.currentTerm i := by
      split
      · exact Nat.le_refl _
      · exact top j
    by_cases ek : k = i
    · subst ek
      simp only [if_true] at hp
      obtain ⟨n, mn, mp⟩ := over q p hq hp
      exact ⟨n, mp, by have := all n mn; simp only; omega⟩
    · simp only [ek, if_false] at hp
      obtain ⟨n, mn, le⟩ := safe j k (before k ek ak) p hp
      obtain ⟨m, mm, le'⟩ := safe i k (before k ek ak) p hp
      by_cases ej : j = i
      · exact ⟨m, mm, by simp only [ej, if_true]; omega⟩
      · exact ⟨n, mn, by simpa only [ej, if_false] using le⟩

theorem good_send {s : State} (h : Good s) (i j : Nat) : Good (step s (.sendConfig i j)) := by
  simp only [step]
  split
  case isFalse => exact h
  case isTrue guard =>
  obtain ⟨one, own, same, newest, meet, safe⟩ := h
  obtain ⟨idle, new⟩ := guard
  have apart : i ≠ j := by
    intro e
    subst e
    simp [newer] at new
  let from_ (k : Nat) : Nat := if k = j then i else k
  have version : ∀ k, (if k = j then s.configVersion i else s.configVersion k) =
      s.configVersion (from_ k) := by intro k; simp only [from_]; split <;> rfl
  have term : ∀ k, (if k = j then s.configTerm i else s.configTerm k) =
      s.configTerm (from_ k) := by intro k; simp only [from_]; split <;> rfl
  have config : ∀ k, (if k = j then s.config i else s.config k) =
      s.config (from_ k) := by intro k; simp only [from_]; split <;> rfl
  simp only [version, term, config]
  have before : ∀ k, Active { s with
      configVersion := fun k => s.configVersion (from_ k),
      configTerm := fun k => s.configTerm (from_ k),
      config := fun k => s.config (from_ k) } k → Active s (from_ k) := by
    intro k ⟨p, hp, old⟩
    refine ⟨p, hp, fun n mn => ?_⟩
    have := old n mn
    simp only [newer, from_] at this new ⊢
    by_cases e : n = j
    · subst e; simp only [if_true] at this; omega
    · simp only [e, if_false] at this; exact this
  refine ⟨one, ?_, fun a b => same _ _, fun p a hp => ?_,
    fun a b ha hb => meet _ _ (before a ha) (before b hb),
    fun a b hb => safe _ _ (before b hb)⟩
  · intro p hp
    have : p ≠ j := by intro e; subst e; simp [idle] at hp
    simpa [from_, this] using own p hp
  · have : p ≠ j := by intro e; subst e; simp [idle] at hp
    simpa [from_, this] using newest p (from_ a) hp

theorem good_lead {s : State} (h : Good s) (i : Nat) (q : List Nat) :
    Good (step s (.becomeLeader i q)) := by
  simp only [step]
  split
  case isFalse => exact h
  case isTrue guard =>
  obtain ⟨one, own, same, newest, meet, safe⟩ := h
  obtain ⟨_, hq, mine, all⟩ := guard
  have active : Active s i := ⟨q, hq, fun n mn => by
    have := (all n mn).2
    simp only [newer, newerOrEqual] at this ⊢
    omega⟩
  have top : ∀ j, s.configTerm j < s.currentTerm i + 1 := by
    intro j
    obtain ⟨n, mn, le⟩ := safe j i active q hq
    have := (all n mn).1
    omega
  have before : ∀ j, j ≠ i → Active { s with
      currentTerm := fun j => if j ∈ q then s.currentTerm i + 1 else s.currentTerm j,
      primary := fun j => if j = i then true else if j ∈ q then false else s.primary j,
      configTerm := fun j => if j = i then s.currentTerm i + 1 else s.configTerm j } j →
        Active s j := by
    intro j ne ⟨p, hp, old⟩
    refine ⟨p, hp, fun n mn => ?_⟩
    have := old n mn
    have := top n
    simp only [newer, ne, if_false] at *
    by_cases e : n = i
    · subst e; simp only [if_true] at *; have := top j; omega
    · simp only [e, if_false] at *; assumption
  have was : ∀ j, Active { s with
      currentTerm := fun j => if j ∈ q then s.currentTerm i + 1 else s.currentTerm j,
      primary := fun j => if j = i then true else if j ∈ q then false else s.primary j,
      configTerm := fun j => if j = i then s.currentTerm i + 1 else s.configTerm j } j →
        Active s j := by
    intro j act
    by_cases e : j = i
    · exact e ▸ active
    · exact before j e act
  have grown : ∀ n, s.currentTerm n ≤ if n ∈ q then s.currentTerm i + 1 else s.currentTerm n := by
    intro n
    split
    · have := (all n ‹_›).1; omega
    · exact Nat.le_refl _
  refine ⟨?_, ?_, ?_, ?_, fun j k aj ak => meet j k (was j aj) (was k ak), ?_⟩
  · intro j k; have := own j; have := own k; have := top j; have := top k; have := one j k; grind
  · intro j; have := own j; grind
  · intro j k; have := top j; have := top k; have := same j k; grind
  · intro p j; have := newest p j; have := top j; have := top p; have := own p; grind
  · intro j k ak p hp
    by_cases e : j = i
    · obtain ⟨n, mn, mp⟩ := meet i k active (was k ak) q p hq hp
      exact ⟨n, mp, by simp [e, mn]⟩
    · obtain ⟨n, mn, le⟩ := safe j k (was k ak) p hp
      exact ⟨n, mn, by simp only [e, if_false]; exact Nat.le_trans le (grown n)⟩

theorem good_terms {s : State} (h : Good s) (i j : Nat) : Good (step s (.updateTerms i j)) := by
  simp only [step]
  split
  case isFalse => exact h
  case isTrue guard =>
  obtain ⟨one, own, same, newest, meet, safe⟩ := h
  refine ⟨?_, ?_, same, ?_, meet, ?_⟩
  · intro a b; have := one a b; grind
  · intro a; have := own a; grind
  · intro a b; have := newest a b; grind
  · intro a b hb p hp
    obtain ⟨n, mn, le⟩ := safe a b hb p hp
    exact ⟨n, mn, by simp only; split <;> grind⟩

theorem good_run (actions : List Action) : Good (run actions) := by
  have key : ∀ (l : List Action) (s : State), Good s → Good (l.foldl step s) := by
    intro l
    induction l with
    | nil => intro s h; exact h
    | cons a l ih =>
      intro s h
      refine ih _ ?_
      cases a with
      | reconfig i new q => exact good_reconfig h i new q
      | sendConfig i j => exact good_send h i j
      | becomeLeader i q => exact good_lead h i q
      | updateTerms i j => exact good_terms h i j
  exact key actions init good_init

end MongoLoglessDynamicRaft.Proof

theorem MongoLoglessDynamicRaft.safety.always.holds :
    MongoLoglessDynamicRaft.safety.always :=
  fun actions => (MongoLoglessDynamicRaft.Proof.good_run actions).one
