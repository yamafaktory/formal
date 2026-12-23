namespace HashicorpRaft

/-! ## Lists, terms and configuration indices -/

theorem take_pre {l : List Entry} {a b : Nat} (h : a ≤ b) : l.take a <+: l.take b := by
  exact List.take_prefix_take_left h

theorem pre_total {p q l : List Entry} (hp : p <+: l) (hq : q <+: l) (h : p.length ≤ q.length) :
    p <+: q := by
  exact List.prefix_of_prefix_length_le hp hq h

theorem pre_take_of {p l : List Entry} {a : Nat} (h : p <+: l) (ha : p.length ≤ a) :
    p <+: l.take a := by
  exact List.prefix_take_iff.mpr ⟨h, ha⟩

theorem take_eq_of_pre {p l : List Entry} {a : Nat} (h : p <+: l) (ha : a ≤ p.length) :
    p.take a = l.take a := by
  obtain ⟨r, rfl⟩ := h
  rw [List.take_append_of_le_length ha]

theorem get_pre {p l : List Entry} (h : p <+: l) {x : Nat} (hx : x < p.length) : p[x]? = l[x]? := by
  obtain ⟨r, rfl⟩ := h
  rw [List.getElem?_append_left hx]

theorem termAt_zero (l : List Entry) : termAt l 0 = 0 := by
  simp [termAt]

theorem termAt_pre {p l : List Entry} (h : p <+: l) {d : Nat} (hd : d ≤ p.length) :
    termAt p d = termAt l d := by
  unfold termAt
  split
  · rfl
  · rw [get_pre h (by omega)]

theorem termAt_take {l : List Entry} {d a : Nat} (h : d ≤ a) : termAt (l.take a) d = termAt l d := by
  unfold termAt
  split
  · rfl
  · rw [List.getElem?_take_of_lt (by omega)]

theorem termAt_gt {l : List Entry} {d : Nat} (h : l.length < d) : termAt l d = 0 := by
  unfold termAt
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega)]; rfl

theorem termAt_snoc (l : List Entry) (e : Entry) : termAt (l ++ [e]) (l.length + 1) = e.term := by
  simp [termAt]

theorem termAt_append {l r : List Entry} {d : Nat} (h : d ≤ l.length) :
    termAt (l ++ r) d = termAt l d := by
  exact (termAt_pre (List.prefix_append l r) h).symm

theorem configOf_zero (l : List Entry) : configOf l 0 = none := by
  unfold configOf
  split <;> simp

theorem configOf_pre {p l : List Entry} (h : p <+: l) {d : Nat} (hd : d ≤ p.length) :
    configOf p d = configOf l d := by
  by_cases h0 : d = 0
  · subst h0; rw [configOf_zero, configOf_zero]
  · unfold configOf
    rw [get_pre h (by omega)]

theorem configOf_take {l : List Entry} {d a : Nat} (h : d ≤ a) :
    configOf (l.take a) d = configOf l d := by
  by_cases h0 : d = 0
  · subst h0; rw [configOf_zero, configOf_zero]
  · unfold configOf
    rw [List.getElem?_take_of_lt (by omega)]

theorem configOf_gt {l : List Entry} {d : Nat} (h : l.length < d) : configOf l d = none := by
  unfold configOf
  rw [List.getElem?_eq_none (by omega)]

theorem configOf_le {l : List Entry} {d : Nat} (h : configOf l d ≠ none) : 0 < d ∧ d ≤ l.length := by
  constructor
  · apply Nat.pos_of_ne_zero
    intro h0; subst h0; exact h (configOf_zero l)
  · apply Nat.le_of_not_lt
    intro h1; exact h (configOf_gt h1)

theorem configOf_append {l r : List Entry} {d : Nat} (h : d ≤ l.length) :
    configOf (l ++ r) d = configOf l d := by
  exact (configOf_pre (List.prefix_append l r) h).symm

theorem configOf_snoc_value (l : List Entry) (t v : Nat) :
    configOf (l ++ [⟨t, .value v⟩]) (l.length + 1) = none := by
  simp [configOf]

theorem configOf_snoc_config (l : List Entry) (t : Nat) (v : List Server) :
    configOf (l ++ [⟨t, .config v⟩]) (l.length + 1) = some v := by
  simp [configOf]

theorem last_spec (xs : List Nat) (h : xs.Pairwise (· < ·)) :
    (∀ x ∈ xs, x ≤ xs.getLast?.getD 0) ∧ (xs.getLast?.getD 0 = 0 ∨ xs.getLast?.getD 0 ∈ xs) := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, z, rfl⟩
  · simp
  · simp only [List.concat_eq_append] at *
    rw [List.pairwise_append] at h
    simp only [List.getLast?_concat, Option.getD_some]
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact Nat.le_of_lt (h.2.2 x hx z (by simp))
      · simp at hx; omega
    · right; simp

theorem prev_spec (xs : List Nat) (h : xs.Pairwise (· < ·)) :
    (∀ x ∈ xs, x ≤ xs.dropLast.getLast?.getD 0 ∨ x = xs.getLast?.getD 0) ∧
    (xs.dropLast.getLast?.getD 0 = 0 ∨
      (xs.dropLast.getLast?.getD 0 ∈ xs ∧ xs.dropLast.getLast?.getD 0 < xs.getLast?.getD 0)) := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, z, rfl⟩
  · simp
  · simp only [List.concat_eq_append] at *
    rw [List.pairwise_append] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hy := last_spec ys h1
    simp only [List.getLast?_concat, Option.getD_some, List.dropLast_concat]
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl (hy.1 x hx)
      · simp at hx; exact Or.inr hx
    · rcases hy.2 with hy | hy
      · exact Or.inl hy
      · exact Or.inr ⟨List.mem_append.mpr (Or.inl hy), h3 _ hy z (by simp)⟩

theorem configIndices_sorted (l : List Entry) : (configIndices l).Pairwise (· < ·) := by
  unfold configIndices
  exact List.Pairwise.filter _ List.pairwise_lt_range

theorem mem_configIndices {l : List Entry} {d : Nat} : d ∈ configIndices l ↔ configOf l d ≠ none := by
  unfold configIndices
  rw [List.mem_filter, List.mem_range]
  constructor
  · intro h h'; rw [h'] at h; simp at h
  · intro h
    refine ⟨by have := configOf_le h; omega, ?_⟩
    exact Option.isSome_iff_ne_none.mpr h

theorem lci_max {l : List Entry} {d : Nat} (h : configOf l d ≠ none) : d ≤ lastConfigIndex l := by
  exact (last_spec _ (configIndices_sorted l)).1 d (mem_configIndices.mpr h)

theorem lci_spec (l : List Entry) :
    lastConfigIndex l = 0 ∨ configOf l (lastConfigIndex l) ≠ none := by
  rcases (last_spec _ (configIndices_sorted l)).2 with h | h
  · exact Or.inl h
  · exact Or.inr (mem_configIndices.mp h)

theorem lci_le (l : List Entry) : lastConfigIndex l ≤ l.length := by
  rcases lci_spec l with h | h
  · omega
  · exact (configOf_le h).2

theorem lci_eq {l : List Entry} {c : Nat} (h1 : c = 0 ∨ configOf l c ≠ none)
    (h2 : ∀ d, configOf l d ≠ none → d ≤ c) : lastConfigIndex l = c := by
  have a : c ≤ lastConfigIndex l := by
    rcases h1 with h1 | h1
    · omega
    · exact lci_max h1
  have b : lastConfigIndex l ≤ c := by
    rcases lci_spec l with h | h
    · omega
    · exact h2 _ h
  omega

theorem pci_max {l : List Entry} {d : Nat} (h : configOf l d ≠ none) :
    d ≤ previousConfigIndex l ∨ d = lastConfigIndex l := by
  exact (prev_spec _ (configIndices_sorted l)).1 d (mem_configIndices.mpr h)

theorem pci_spec (l : List Entry) : previousConfigIndex l = 0 ∨
    (configOf l (previousConfigIndex l) ≠ none ∧ previousConfigIndex l < lastConfigIndex l) := by
  rcases (prev_spec _ (configIndices_sorted l)).2 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨mem_configIndices.mp h.1, h.2⟩

theorem pci_le (l : List Entry) : previousConfigIndex l ≤ lastConfigIndex l := by
  rcases pci_spec l with h | h
  · omega
  · omega

theorem pci_eq {l : List Entry} {c : Nat}
    (h1 : c = 0 ∨ (configOf l c ≠ none ∧ c < lastConfigIndex l))
    (h2 : ∀ d, configOf l d ≠ none → d ≤ c ∨ d = lastConfigIndex l) : previousConfigIndex l = c := by
  have a : c ≤ previousConfigIndex l := by
    rcases h1 with h1 | h1
    · omega
    · rcases pci_max h1.1 with h | h
      · exact h
      · omega
  have b : previousConfigIndex l ≤ c := by
    rcases pci_spec l with h | h
    · omega
    · rcases h2 _ h.1 with h' | h'
      · exact h'
      · omega
  omega

/-- The configuration that a log puts in force. -/
def cfg (n : Nat) (l : List Entry) : List Server := configAt n l (lastConfigIndex l)

theorem cfg_of_none {n : Nat} {l : List Entry} (h : ∀ d, configOf l d = none) :
    cfg n l = List.range n := by
  have : lastConfigIndex l = 0 := lci_eq (Or.inl rfl) (fun d hd => absurd (h d) hd)
  simp [cfg, configAt, this]

theorem cfg_of_last {n : Nat} {l : List Entry} {c : Nat} {v : List Server} (h : configOf l c = some v)
    (h2 : ∀ d, configOf l d ≠ none → d ≤ c) : cfg n l = v := by
  have h1 : configOf l c ≠ none := by rw [h]; simp
  have : lastConfigIndex l = c := lci_eq (Or.inr h1) h2
  have h0 := (configOf_le h1).1
  simp only [cfg, configAt, this, h]
  rw [if_neg (by omega)]; rfl

theorem cfg_cases (n : Nat) (l : List Entry) :
    ((∀ d, configOf l d = none) ∧ cfg n l = List.range n) ∨
    (∃ c v, configOf l c = some v ∧ (∀ d, configOf l d ≠ none → d ≤ c) ∧ cfg n l = v) := by
  by_cases h : ∀ d, configOf l d = none
  · exact Or.inl ⟨h, cfg_of_none h⟩
  · right
    have ⟨d, hd⟩ : ∃ d, configOf l d ≠ none := Classical.not_forall.mp h
    have h1 := lci_max hd
    have h2 := (configOf_le hd).1
    rcases lci_spec l with h3 | h3
    · omega
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h3
      exact ⟨_, v, hv, fun d hd => lci_max hd, cfg_of_last hv fun d hd => lci_max hd⟩

theorem cfg_take {n : Nat} {l : List Entry} {a : Nat}
    (h : ∀ d, a < d → configOf l d = none) : cfg n (l.take a) = cfg n l := by
  rcases cfg_cases n l with ⟨h1, h2⟩ | ⟨c, v, h1, h2, h3⟩
  · rw [h2]
    apply cfg_of_none
    intro d
    by_cases hd : d ≤ a
    · rw [configOf_take hd]; exact h1 d
    · apply configOf_gt
      have := List.length_take_le a l
      omega
  · rw [h3]
    have hc : c ≤ a := by
      apply Nat.le_of_not_lt
      intro hc
      rw [h c hc] at h1; cases h1
    apply cfg_of_last (c := c)
    · rw [configOf_take hc]; exact h1
    · intro d hd
      by_cases hda : d ≤ a
      · rw [configOf_take hda] at hd; exact h2 d hd
      · exfalso; apply hd
        apply configOf_gt
        have := List.length_take_le a l
        omega

theorem snoc_cases {l : List Entry} {e : Entry} {d : Nat} (h : configOf (l ++ [e]) d ≠ none) :
    (d ≤ l.length ∧ configOf l d ≠ none) ∨ d = l.length + 1 := by
  have := (configOf_le h).2
  simp at this
  by_cases hd : d ≤ l.length
  · rw [configOf_append hd] at h; exact Or.inl ⟨hd, h⟩
  · right; omega

theorem lci_snoc_value (l : List Entry) (t v : Nat) :
    lastConfigIndex (l ++ [⟨t, .value v⟩]) = lastConfigIndex l := by
  apply lci_eq
  · rcases lci_spec l with h | h
    · exact Or.inl h
    · right; rw [configOf_append (lci_le l)]; exact h
  · intro d hd
    rcases snoc_cases hd with ⟨_, h⟩ | h
    · exact lci_max h
    · subst h; exact absurd (configOf_snoc_value l t v) hd

theorem lci_snoc_config (l : List Entry) (t : Nat) (v : List Server) :
    lastConfigIndex (l ++ [⟨t, .config v⟩]) = l.length + 1 := by
  apply lci_eq
  · right; rw [configOf_snoc_config]; simp
  · intro d hd
    rcases snoc_cases hd with ⟨h, _⟩ | h <;> omega

theorem pci_snoc_value (l : List Entry) (t v : Nat) :
    previousConfigIndex (l ++ [⟨t, .value v⟩]) = previousConfigIndex l := by
  apply pci_eq
  · rcases pci_spec l with h | h
    · exact Or.inl h
    · right
      have := lci_le l
      rw [lci_snoc_value, configOf_append (by omega)]; exact h
  · intro d hd
    rw [lci_snoc_value]
    rcases snoc_cases hd with ⟨_, h⟩ | h
    · exact pci_max h
    · subst h; exact absurd (configOf_snoc_value l t v) hd

theorem pci_snoc_config (l : List Entry) (t : Nat) (v : List Server) :
    previousConfigIndex (l ++ [⟨t, .config v⟩]) = lastConfigIndex l := by
  have := lci_le l
  apply pci_eq
  · rcases lci_spec l with h | h
    · exact Or.inl h
    · right
      rw [lci_snoc_config, configOf_append (by omega)]; exact ⟨h, by omega⟩
  · intro d hd
    rw [lci_snoc_config]
    rcases snoc_cases hd with ⟨_, h⟩ | h
    · exact Or.inl (lci_max h)
    · exact Or.inr h

theorem cfg_snoc_value (n : Nat) (l : List Entry) (t v : Nat) :
    cfg n (l ++ [⟨t, .value v⟩]) = cfg n l := by
  have h : cfg n ((l ++ [(⟨t, .value v⟩ : Entry)]).take l.length) = cfg n (l ++ [⟨t, .value v⟩]) := by
    apply cfg_take
    intro d hd
    by_cases h : configOf (l ++ [(⟨t, .value v⟩ : Entry)]) d = none
    · exact h
    · rcases snoc_cases h with h1 | h1
      · omega
      · subst h1; exact configOf_snoc_value l t v
  rw [← h, List.take_append_length]

theorem cfg_snoc_config (n : Nat) (l : List Entry) (t : Nat) (v : List Server) :
    cfg n (l ++ [⟨t, .config v⟩]) = v := by
  apply cfg_of_last (configOf_snoc_config l t v)
  intro d hd
  rcases snoc_cases hd with ⟨h, _⟩ | h <;> omega

theorem filter_config_le_one {l : List Entry} {x : Nat} (h : previousConfigIndex l ≤ x) :
    ((configIndices l).filter fun k => decide (x < k)).length ≤ 1 := by
  have hs := List.Pairwise.filter (fun k => decide (x < k)) (configIndices_sorted l)
  have hm : ∀ d ∈ (configIndices l).filter (fun k => decide (x < k)), d = lastConfigIndex l := by
    intro d hd
    rw [List.mem_filter, mem_configIndices] at hd
    have h2 : x < d := by simpa using hd.2
    rcases pci_max hd.1 with h1 | h1
    · omega
    · exact h1
  generalize (configIndices l).filter (fun k => decide (x < k)) = ys at hs hm
  match ys, hs, hm with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: r, hs, hm =>
    exfalso
    have h1 := hm a (by simp)
    have h2 := hm b (by simp)
    have h3 : a < b := (List.pairwise_cons.mp hs).1 b (by simp)
    omega

/-- Two logs have a longest common prefix. -/
theorem exists_common (l1 l2 : List Entry) : ∃ a, a ≤ l1.length ∧ a ≤ l2.length ∧
    l1.take a = l2.take a ∧ ∀ p, p <+: l1 → p <+: l2 → p.length ≤ a := by
  induction l1 generalizing l2 with
  | nil =>
    refine ⟨0, by simp, by simp, by simp, ?_⟩
    intro p hp _
    simp at hp; simp [hp]
  | cons x xs ih =>
    cases l2 with
    | nil =>
      refine ⟨0, by simp, by simp, by simp, ?_⟩
      intro p _ hp
      simp at hp; simp [hp]
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨a, h1, h2, h3, h4⟩ := ih ys
        refine ⟨a + 1, by simpa using h1, by simpa using h2, by simp [h3], ?_⟩
        intro p hp1 hp2
        rcases List.prefix_cons_iff.mp hp1 with h | ⟨t, rfl, ht⟩
        · simp [h]
        · have := h4 t ht (List.cons_prefix_cons.mp hp2).2
          simpa using this
      · refine ⟨0, by simp, by simp, by simp, ?_⟩
        intro p hp1 hp2
        rcases List.prefix_cons_iff.mp hp1 with h | ⟨t, rfl, ht⟩
        · simp [h]
        · exact absurd (List.cons_prefix_cons.mp hp2).1 hxy

/-! ## Quorums of neighbouring configurations overlap -/

theorem quorum_mono {C : List Server} {q q' : Server → Bool} (h : ∀ j, q j = true → q' j = true)
    (hq : quorum C q = true) : quorum C q' = true := by
  unfold quorum at *
  have : (C.filter q).length ≤ (C.filter q').length := by
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact List.countP_mono_left fun x _ => h x
  simp only [decide_eq_true_eq] at *
  omega

/-- `C` and `C'` differ in at most one server. -/
def Near (n : Nat) (C C' : List Server) : Prop :=
  ∃ (p p' : Nat → Bool) (j : Nat), C = (List.range n).filter p ∧ C' = (List.range n).filter p' ∧
    ∀ k, k < n → k ≠ j → p k = p' k

def IsCfg (n : Nat) (C : List Server) : Prop := ∃ p : Nat → Bool, C = (List.range n).filter p

theorem isCfg_range (n : Nat) : IsCfg n (List.range n) := by
  exact ⟨fun _ => true, (List.filter_eq_self.mpr fun _ _ => rfl).symm⟩

theorem isCfg_toggled (n : Nat) (C : List Server) (j : Nat) : IsCfg n (toggled n C j) := by
  exact ⟨_, rfl⟩

theorem near_refl {n : Nat} {C : List Server} (h : IsCfg n C) : Near n C C := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, p, 0, hp, hp, fun _ _ _ => rfl⟩

theorem near_symm {n : Nat} {C C' : List Server} (h : Near n C C') : Near n C' C := by
  obtain ⟨p, p', j, h1, h2, h3⟩ := h
  exact ⟨p', p, j, h2, h1, fun k hk hj => (h3 k hk hj).symm⟩

theorem near_toggled {n : Nat} {C : List Server} (h : IsCfg n C) (j : Nat) :
    Near n C (toggled n C j) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, _, j, hp, rfl, ?_⟩
  intro k hk hj
  have : (k ∈ C) ↔ p k = true := by
    rw [hp, List.mem_filter, List.mem_range]; simp [hk]
  simp only [this, hj]
  cases p k <;> simp

theorem count_split (p p' q q' : Nat → Bool) (l : List Nat) :
    2 * l.countP (fun k => p k || p' k) =
      l.countP p + l.countP p' + l.countP (fun k => p k != p' k) ∧
    l.countP (fun k => q k && p k) + l.countP (fun k => q' k && p' k) ≤
      l.countP (fun k => p k || p' k) + l.countP (fun k => (q k && p k) && (q' k && p' k)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases p x <;> cases p' x <;> cases q x <;> cases q' x <;> simp <;> omega

theorem count_le_one {n j : Nat} {r : Nat → Bool} (h : ∀ k, k < n → k ≠ j → r k = false) :
    (List.range n).countP r ≤ 1 := by
  have h1 : (List.range n).countP r ≤ (List.range n).countP (· == j) := by
    apply List.countP_mono_left
    intro x hx hr
    by_cases hxj : x = j
    · simp [hxj]
    · rw [h x (List.mem_range.mp hx) hxj] at hr; cases hr
  have h2 : (List.range n).countP (· == j) ≤ 1 :=
    List.nodup_iff_count.mp List.nodup_range j
  omega

theorem near_overlap {n : Nat} {C C' : List Server} {q q' : Server → Bool} (h : Near n C C')
    (hq : quorum C q = true) (hq' : quorum C' q' = true) : ∃ j, q j = true ∧ q' j = true := by
  obtain ⟨p, p', j, rfl, rfl, h3⟩ := h
  unfold quorum at *
  simp only [decide_eq_true_eq, List.filter_filter] at hq hq'
  simp only [← List.countP_eq_length_filter] at hq hq'
  have hq2 : (List.range n).countP p < 2 * (List.range n).countP (fun k : Nat => q k && p k) := hq
  have hq3 : (List.range n).countP p' < 2 * (List.range n).countP (fun k : Nat => q' k && p' k) := hq'
  clear hq hq'
  have h1 := count_split p p' q q' (List.range n)
  have h2 : (List.range n).countP (fun k => p k != p' k) ≤ 1 := by
    apply count_le_one (j := j)
    intro k hk hj
    rw [h3 k hk hj]; simp
  have h4 : 0 < (List.range n).countP (fun k : Nat => (q k && p k) && (q' k && p' k)) := by omega
  obtain ⟨a, _, ha⟩ := List.countP_pos_iff.mp h4
  simp only [Bool.and_eq_true] at ha
  exact ⟨a, ha.1.1, ha.2.1⟩

/-! ## Ghost history and the static safety argument -/

/-- What the run has done, term by term: the leader `ldr`, its log when elected `E` and its longest
log `L`, the length `A` that each server acknowledged, the votes `V`, the log `VL` of each voter when
it voted, and the log `CL` of each candidate. -/
structure Ghost where
  ldr : Nat → Option Server
  E : Nat → List Entry
  L : Nat → List Entry
  A : Nat → Server → Nat
  V : Nat → Server → Option Server
  VL : Nat → Server → List Entry
  CL : Nat → Server → List Entry

/-- Each entry of `l` was created by the leader of its term, after the same entries. -/
def WF (g : Ghost) (l : List Entry) : Prop :=
  ∀ d, 0 < d → d ≤ l.length → g.ldr (termAt l d) ≠ none ∧ (g.E (termAt l d)).length < d ∧
    d ≤ (g.L (termAt l d)).length ∧ l.take d = (g.L (termAt l d)).take d

/-- The log `c` is at least as up to date as `v`. -/
def Upd (v c : List Entry) : Prop :=
  lastTerm v < lastTerm c ∨ lastTerm c = lastTerm v ∧ v.length ≤ c.length

/-- The leader of `T` committed index `k` when its log had length `m`. -/
def RC (n : Nat) (g : Ghost) (T k m : Nat) : Prop :=
  g.ldr T ≠ none ∧ (g.E T).length < k ∧ k ≤ m ∧ m ≤ (g.L T).length ∧
  quorum (cfg n ((g.L T).take m)) (fun j => decide (k ≤ g.A T j)) = true

/-- `l` holds all that `j` acknowledged below term `a`, except what a leader below `b` lacked. -/
def AckOK (g : Ghost) (j : Server) (l : List Entry) (a b : Nat) : Prop :=
  ∀ T k, g.ldr T ≠ none → T < a → k ≤ g.A T j → (g.L T).take k <+: l ∨
    ∃ T', T < T' ∧ T' < b ∧ g.ldr T' ≠ none ∧ ¬ (g.L T).take k <+: g.E T'

structure GW (n : Nat) (g : Ghost) : Prop where
  pos : ∀ T, g.ldr T ≠ none → 0 < T
  ldr_cand : ∀ T c, g.ldr T = some c → g.V T c = some c ∧ g.E T = g.CL T c
  ldr_won : ∀ T c, g.ldr T = some c → ∃ q : Server → Bool, quorum (cfg n (g.E T)) q = true ∧
    ∀ j, q j = true → g.V T j = some c ∧ AckOK g j (g.VL T j) T T
  E_L : ∀ T, g.ldr T ≠ none → g.E T <+: g.L T
  L_term : ∀ T, g.ldr T ≠ none → ∀ d, (g.E T).length < d → d ≤ (g.L T).length →
    termAt (g.L T) d = T
  L_cfg : ∀ T, g.ldr T ≠ none → ∀ d v, (g.E T).length < d → configOf (g.L T) d = some v →
    (∃ k m, RC n g T k m ∧ m < d ∧ ∀ x, k < x → x < d → configOf (g.L T) x = none) ∧
    ∃ j, v = toggled n (cfg n ((g.L T).take (d - 1))) j
  vote : ∀ T j c, g.V T j = some c → g.V T c = some c ∧ WF g (g.VL T j) ∧
    Upd (g.VL T j) (g.CL T c) ∧ AckOK g j (g.VL T j) T (T + 1)
  cand : ∀ T c, g.V T c = some c → 0 < T ∧ WF g (g.CL T c) ∧ ∀ d, termAt (g.CL T c) d < T
  ack_le : ∀ T j, g.A T j ≤ (g.L T).length
  ack_none : ∀ T j, g.ldr T = none → g.A T j = 0

theorem E_term {n : Nat} {g : Ghost} (gw : GW n g) {T : Nat} (h : g.ldr T ≠ none) (d : Nat) :
    termAt (g.E T) d < T := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
  have h1 := gw.ldr_cand T c hc
  rw [h1.2]
  exact (gw.cand T c h1.1).2.2 d

theorem WF_E {n : Nat} {g : Ghost} (gw : GW n g) {T : Nat} (h : g.ldr T ≠ none) : WF g (g.E T) := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
  have h1 := gw.ldr_cand T c hc
  rw [h1.2]
  exact (gw.cand T c h1.1).2.1

theorem L_term_le {n : Nat} {g : Ghost} (gw : GW n g) {T : Nat} (h : g.ldr T ≠ none) (d : Nat) :
    termAt (g.L T) d ≤ T := by
  by_cases h1 : d ≤ (g.E T).length
  · rw [← termAt_pre (gw.E_L T h) h1]
    exact Nat.le_of_lt (E_term gw h d)
  · by_cases h2 : d ≤ (g.L T).length
    · rw [gw.L_term T h d (by omega) h2]; exact Nat.le_refl _
    · rw [termAt_gt (by omega)]; omega

theorem WF_L {n : Nat} {g : Ghost} (gw : GW n g) {T : Nat} (h : g.ldr T ≠ none) : WF g (g.L T) := by
  intro d h0 h1
  by_cases h2 : d ≤ (g.E T).length
  · have h3 := WF_E gw h d h0 h2
    rw [termAt_pre (gw.E_L T h) h2, take_eq_of_pre (gw.E_L T h) h2] at h3
    exact h3
  · rw [gw.L_term T h d (by omega) h1]
    exact ⟨h, by omega, h1, rfl⟩

theorem WF_pre {g : Ghost} {l p : List Entry} (w : WF g l) (h : p <+: l) : WF g p := by
  intro d h0 h1
  have h2 := w d h0 (Nat.le_trans h1 h.length_le)
  rw [← termAt_pre h h1, ← take_eq_of_pre h h1] at h2
  exact h2

theorem WF_take {g : Ghost} {l : List Entry} (w : WF g l) (a : Nat) : WF g (l.take a) := by
  exact WF_pre w (List.take_prefix a l)

theorem WF_term {n : Nat} {g : Ghost} (gw : GW n g) {l : List Entry} (w : WF g l) {d x : Nat}
    (hd : d ≤ l.length) (hx : x ≤ d) (hx2 : (g.E (termAt l d)).length < x) :
    termAt l x = termAt l d := by
  have h1 := w d (by omega) hd
  have h2 : termAt l x = termAt (g.L (termAt l d)) x := by
    rw [← termAt_take hx, h1.2.2.2, termAt_take hx]
  rw [h2]
  exact gw.L_term _ h1.1 x hx2 (by omega)

theorem WF_mono {n : Nat} {g : Ghost} (gw : GW n g) {l : List Entry} (w : WF g l) {d x : Nat}
    (hd : d ≤ l.length) (hx : x ≤ d) : termAt l x ≤ termAt l d := by
  by_cases h0 : x = 0
  · subst h0; rw [termAt_zero]; omega
  · have h1 := w d (by omega) hd
    have h2 : termAt l x = termAt (g.L (termAt l d)) x := by
      rw [← termAt_take hx, h1.2.2.2, termAt_take hx]
    rw [h2]
    exact L_term_le gw h1.1 x

theorem WF_last {n : Nat} {g : Ghost} (gw : GW n g) {l : List Entry} (w : WF g l) (d : Nat) :
    termAt l d ≤ lastTerm l := by
  by_cases h : d ≤ l.length
  · exact WF_mono gw w (Nat.le_refl _) h
  · rw [termAt_gt (by omega)]; omega

theorem WF_match {g : Ghost} {l1 l2 : List Entry} (w1 : WF g l1) (w2 : WF g l2) {d : Nat}
    (h1 : d ≤ l1.length) (h2 : d ≤ l2.length) (h : termAt l1 d = termAt l2 d) :
    l1.take d = l2.take d := by
  by_cases h0 : d = 0
  · subst h0; simp
  · have a := (w1 d (by omega) h1).2.2.2
    have b := (w2 d (by omega) h2).2.2.2
    rw [a, b, h]

theorem cfg_entry {n : Nat} {g : Ghost} (gw : GW n g) {l : List Entry} (w : WF g l) {d : Nat}
    {v : List Server} (h : configOf l d = some v) :
    (∃ k m, RC n g (termAt l d) k m ∧ m < d ∧ ∀ x, k < x → x < d → configOf l x = none) ∧
    ∃ j, v = toggled n (cfg n (l.take (d - 1))) j := by
  have hd := configOf_le (l := l) (d := d) (by rw [h]; simp)
  have h1 := w d hd.1 hd.2
  have hc : ∀ x, x ≤ d → configOf (g.L (termAt l d)) x = configOf l x := by
    intro x hx
    rw [← configOf_take hx, ← h1.2.2.2, configOf_take hx]
  have h2 := gw.L_cfg _ h1.1 d v h1.2.1 (by rw [hc d (Nat.le_refl _)]; exact h)
  obtain ⟨⟨k, m, a1, a2, a3⟩, j, hj⟩ := h2
  refine ⟨⟨k, m, a1, a2, fun x x1 x2 => ?_⟩, j, ?_⟩
  · rw [← hc x (by omega)]; exact a3 x x1 x2
  · have : (g.L (termAt l d)).take (d - 1) = l.take (d - 1) := by
      have h3 := congrArg (List.take (d - 1)) h1.2.2.2
      rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at h3
      exact h3.symm
    rw [← this]; exact hj

theorem cfg_isCfg {n : Nat} {g : Ghost} (gw : GW n g) {l : List Entry} (w : WF g l) :
    IsCfg n (cfg n l) := by
  rcases cfg_cases n l with ⟨_, h⟩ | ⟨c, v, h1, _, h3⟩
  · rw [h]; exact isCfg_range n
  · rw [h3]
    obtain ⟨_, j, hj⟩ := cfg_entry gw w h1
    rw [hj]; exact isCfg_toggled n _ j

/-- One configuration entry beyond `a` changes at most one server. -/
theorem near_ext {n : Nat} {g : Ghost} (gw : GW n g) {l : List Entry} (w : WF g l) {a : Nat}
    (h : ∀ d, a < d → configOf l d ≠ none → ∀ x, a < x → x < d → configOf l x = none) :
    Near n (cfg n (l.take a)) (cfg n l) := by
  by_cases hn : ∀ d, a < d → configOf l d = none
  · rw [cfg_take hn]; exact near_refl (cfg_isCfg gw w)
  · have ⟨d, hd⟩ : ∃ d, ¬ (a < d → configOf l d = none) := Classical.not_forall.mp hn
    have hda : a < d := Classical.byContradiction fun h => hd fun h' => absurd h' h
    have hd2 : configOf l d ≠ none := fun h => hd fun _ => h
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hd2
    have hl : ∀ x, configOf l x ≠ none → x ≤ d := by
      intro x hx
      apply Nat.le_of_not_lt
      intro hdx
      exact hd2 (h x (by omega) hx d hda hdx)
    rw [cfg_of_last hv hl]
    obtain ⟨_, j, hj⟩ := cfg_entry gw w hv
    have he : cfg n (l.take a) = cfg n (l.take (d - 1)) := by
      have h1 : (l.take (d - 1)).take a = l.take a := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [← h1]
      apply cfg_take
      intro x hx
      by_cases hxd : x ≤ d - 1
      · rw [configOf_take hxd]; exact h d hda hd2 x hx (by omega)
      · apply configOf_gt
        have := List.length_take_le (d - 1) l
        omega
    rw [hj, he]
    exact near_toggled (cfg_isCfg gw (WF_take w _)) j

/-- Two logs that hold all that was committed below `T` have neighbouring configurations. -/
theorem adj {n : Nat} {g : Ghost} (gw : GW n g) {T : Nat} {l1 l2 : List Entry}
    (w1 : WF g l1) (w2 : WF g l2) (t1 : ∀ d, termAt l1 d < T) (t2 : ∀ d, termAt l2 d < T)
    (c1 : ∀ T0 k m, T0 < T → RC n g T0 k m → (g.L T0).take k <+: l1)
    (c2 : ∀ T0 k m, T0 < T → RC n g T0 k m → (g.L T0).take k <+: l2) :
    Near n (cfg n l1) (cfg n l2) := by
  obtain ⟨a, ha1, ha2, ha3, ha4⟩ := exists_common l1 l2
  have key : ∀ l, WF g l → (∀ d, termAt l d < T) → ∀ d, configOf l d ≠ none →
      ∃ k, (g.E (termAt l d)).length < k ∧ k < d ∧ k ≤ a ∧
        ∀ x, k < x → x < d → configOf l x = none := by
    intro l w t d hd
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hd
    obtain ⟨⟨k, m, h1, h2, h3⟩, _⟩ := cfg_entry gw w hv
    refine ⟨k, h1.2.1, by have := h1.2.2.1; omega, ?_, h3⟩
    have h4 := ha4 _ (c1 _ k m (t d) h1) (c2 _ k m (t d) h1)
    rw [List.length_take] at h4
    have h5 := h1.2.2.1
    have h6 := h1.2.2.2.1
    omega
  have one : ∀ l, WF g l → (∀ d, termAt l d < T) →
      ∀ d, a < d → configOf l d ≠ none → ∀ x, a < x → x < d → configOf l x = none := by
    intro l w t d _ hd x hx hxd
    obtain ⟨k, _, _, h3, h4⟩ := key l w t d hd
    exact h4 x (by omega) hxd
  by_cases n2 : ∀ d, a < d → configOf l2 d = none
  · rw [← cfg_take n2, ← ha3]
    exact near_symm (near_ext gw w1 (one l1 w1 t1))
  · by_cases n1 : ∀ d, a < d → configOf l1 d = none
    · rw [← cfg_take n1, ha3]
      exact near_ext gw w2 (one l2 w2 t2)
    · exfalso
      obtain ⟨d1, hd1⟩ := Classical.not_forall.mp n1
      obtain ⟨d2, hd2⟩ := Classical.not_forall.mp n2
      have a1 : a < d1 := Classical.byContradiction fun h => hd1 fun h' => absurd h' h
      have a2 : a < d2 := Classical.byContradiction fun h => hd2 fun h' => absurd h' h
      have b1 : configOf l1 d1 ≠ none := fun h => hd1 fun _ => h
      have b2 : configOf l2 d2 ≠ none := fun h => hd2 fun _ => h
      have e1 := configOf_le b1
      have e2 := configOf_le b2
      obtain ⟨k1, f1, g1, i1, _⟩ := key l1 w1 t1 d1 b1
      obtain ⟨k2, f2, g2, i2, _⟩ := key l2 w2 t2 d2 b2
      have same : ∀ x, x ≤ a → termAt l1 x = termAt l2 x := by
        intro x hx
        rw [← termAt_take hx, ha3, termAt_take hx]
      have u1 := WF_term gw w1 e1.2 (Nat.le_of_lt g1) f1
      have u2 := WF_term gw w2 e2.2 (Nat.le_of_lt g2) f2
      have m1 := WF_mono gw w1 (d := d1) (x := k2) e1.2 (by omega)
      have m2 := WF_mono gw w2 (d := d2) (x := k1) e2.2 (by omega)
      rw [same k2 i2, u2] at m1
      rw [← same k1 i1, u1] at m2
      have ht : termAt l1 d1 = termAt l2 d2 := by omega
      have v1 := (w1 d1 e1.1 e1.2).2.2.2
      have v2 := (w2 d2 e2.1 e2.2).2.2.2
      rw [ht] at v1
      have hm : l1.take (min d1 d2) = l2.take (min d1 d2) := by
        have w3 := congrArg (List.take (min d1 d2)) v1
        have w4 := congrArg (List.take (min d1 d2)) v2
        rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at w3 w4
        rw [w3, w4]
      have h5 := ha4 (l1.take (min d1 d2)) (List.take_prefix _ _) (hm ▸ List.take_prefix _ _)
      rw [List.length_take] at h5
      omega

/-- A term that commits has a commit before its leader changed the configuration. -/
theorem first_commit {n : Nat} {g : Ghost} (gw : GW n g) {T k m : Nat} (h : RC n g T k m) :
    ∃ k1 m1, RC n g T k1 m1 ∧
      ∀ d, (g.E T).length < d → d ≤ m1 → configOf (g.L T) d = none := by
  induction m using Nat.strongRecOn generalizing k with
  | ind m ih =>
    by_cases hn : ∀ d, (g.E T).length < d → d ≤ m → configOf (g.L T) d = none
    · exact ⟨k, m, h, hn⟩
    · obtain ⟨d, hd⟩ := Classical.not_forall.mp hn
      have h1 : (g.E T).length < d := Classical.byContradiction fun h => hd fun h' => absurd h' h
      have h2 : d ≤ m := Classical.byContradiction fun h => hd fun _ h' => absurd h' h
      have h3 : configOf (g.L T) d ≠ none := fun h => hd fun _ _ => h
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h3
      obtain ⟨⟨k2, m2, h4, h5, _⟩, _⟩ := gw.L_cfg T h.1 d v h1 hv
      exact ih m2 (by omega) h4

theorem core {n : Nat} {g : Ghost} (gw : GW n g) {T' : Nat} {l : List Entry} {q : Server → Bool}
    (w : WF g l) (ht : ∀ d, termAt l d < T') (hq : quorum (cfg n l) q = true)
    (ih : ∀ T, T < T' → g.ldr T ≠ none → ∀ T0 k m, T0 < T → RC n g T0 k m →
      (g.L T0).take k <+: g.E T)
    (hv : ∀ j, q j = true → ∃ vl, WF g vl ∧ Upd vl l ∧
      ∀ T0 k m, T0 < T' → RC n g T0 k m → k ≤ g.A T0 j → (g.L T0).take k <+: vl) :
    ∀ T0, T0 < T' → ∀ k m, RC n g T0 k m → (g.L T0).take k <+: l := by
  intro T0
  induction T0 using Nat.strongRecOn with
  | ind T0 ihT =>
    intro hT0 k m hrc
    have h0 := gw.pos T0 hrc.1
    have vc : ∀ k m, RC n g T0 k m → ∀ j, q j = true → k ≤ g.A T0 j →
        T0 < lastTerm l ∨ (T0 ≤ lastTerm l ∧ k ≤ l.length) := by
      intro k m hr j hj hk
      obtain ⟨vl, v1, v2, v3⟩ := hv j hj
      have v4 := v3 T0 k m hT0 hr hk
      obtain ⟨r1, r2, r3, r4, _⟩ := hr
      have v5 : ((g.L T0).take k).length = k := by rw [List.length_take]; omega
      have v6 := v4.length_le
      rw [v5] at v6
      have v7 : termAt vl k = T0 := by
        rw [← termAt_pre v4 (by omega), termAt_take (Nat.le_refl _)]
        exact gw.L_term T0 r1 k r2 (by omega)
      have v8 := WF_last gw v1 k
      rw [v7] at v8
      rcases v2 with v2 | ⟨v2, v9⟩
      · left; omega
      · right; omega
    have hlast : 0 < lastTerm l → 0 < l.length := by
      intro h
      apply Nat.pos_of_ne_zero
      intro h1
      unfold lastTerm at h
      rw [h1, termAt_zero] at h; omega
    rcases Nat.lt_trichotomy (lastTerm l) T0 with hlt | heq | hgt
    · exfalso
      obtain ⟨k1, m1, hr1, hn1⟩ := first_commit gw hrc
      have hc : cfg n ((g.L T0).take m1) = cfg n (g.E T0) := by
        have h1 : ((g.L T0).take m1).take (g.E T0).length = g.E T0 := by
          rw [List.take_take, Nat.min_eq_left (by have := hr1.2.1; have := hr1.2.2.1; omega)]
          exact (List.prefix_iff_eq_take.mp (gw.E_L T0 hrc.1)).symm
        rw [← cfg_take (n := n) (l := (g.L T0).take m1) (a := (g.E T0).length), h1]
        intro d hd
        by_cases hdm : d ≤ m1
        · rw [configOf_take hdm]; exact hn1 d hd hdm
        · apply configOf_gt
          have := List.length_take_le m1 (g.L T0)
          omega
      have hnear : Near n (cfg n (g.E T0)) (cfg n l) := by
        apply adj gw (T := T0) (WF_E gw hrc.1) w (E_term gw hrc.1)
        · intro d
          have := WF_last gw w d
          omega
        · intro T1 k m h1 h2; exact ih T0 hT0 hrc.1 T1 k m h1 h2
        · intro T1 k m h1 h2; exact ihT T1 h1 (by omega) k m h2
      have hq1 := hr1.2.2.2.2
      rw [hc] at hq1
      obtain ⟨j, hj1, hj2⟩ := near_overlap hnear hq1 hq
      rcases vc k1 m1 hr1 j hj2 (by simpa using hj1) with h | h <;> omega
    · have hl := hlast (by omega)
      have hw := w l.length hl (Nat.le_refl _)
      have ht : termAt l l.length = T0 := heq
      rw [ht, List.take_length] at hw
      have claim : ∀ m k, RC n g T0 k m → k ≤ l.length := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ihm =>
          intro k hr
          apply Nat.le_of_not_lt
          intro hk
          have hkm := hr.2.2.1
          have hnear := near_ext gw (WF_take (WF_L gw hrc.1) m) (a := l.length) (by
            intro d hd hcd x hx hxd
            have hdm : d ≤ m := by
              have h1 := (configOf_le hcd).2
              have := List.length_take_le m (g.L T0)
              omega
            rw [configOf_take hdm] at hcd
            rw [configOf_take (by omega)]
            obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hcd
            obtain ⟨⟨k2, m2, h4, h5, h6⟩, _⟩ := gw.L_cfg T0 hrc.1 d v (by omega) hv
            have h7 := ihm m2 (by omega) k2 h4
            exact h6 x (by omega) hxd)
          rw [List.take_take, Nat.min_eq_left (by omega), ← hw.2.2.2] at hnear
          obtain ⟨j, hj1, hj2⟩ := near_overlap hnear hq hr.2.2.2.2
          rcases vc k m hr j hj1 (by simpa using hj2) with h | h <;> omega
      rw [hw.2.2.2]
      exact take_pre (claim m k hrc)
    · have hl := hlast (by omega)
      have hw := w l.length hl (Nat.le_refl _)
      rw [List.take_length] at hw
      have h1 := ih (termAt l l.length) (ht _) hw.1 T0 k m hgt hrc
      apply h1.trans
      have h2 := List.take_prefix l.length (g.L (termAt l l.length))
      rw [← hw.2.2.2] at h2
      exact pre_total (gw.E_L _ hw.1) h2 (Nat.le_of_lt hw.2.1)

/-- A leader holds all that was committed in the terms before. -/
theorem leader_complete {n : Nat} {g : Ghost} (gw : GW n g) (T : Nat) (hT : g.ldr T ≠ none) :
    ∀ T0 k m, T0 < T → RC n g T0 k m → (g.L T0).take k <+: g.E T := by
  induction T using Nat.strongRecOn with
  | ind T ih =>
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hT
    obtain ⟨q, hq, hqv⟩ := gw.ldr_won T c hc
    intro T0 k m h1 h2
    refine core gw (WF_E gw hT) (E_term gw hT) hq ih ?_ T0 h1 k m h2
    intro j hj
    obtain ⟨h3, h4⟩ := hqv j hj
    obtain ⟨_, h5, h6, _⟩ := gw.vote T j c h3
    refine ⟨g.VL T j, h5, ?_, ?_⟩
    · rw [(gw.ldr_cand T c hc).2]; exact h6
    · intro T1 k m h7 h8 h9
      rcases h4 T1 k h8.1 h7 h9 with h | ⟨T2, a1, a2, a3, a4⟩
      · exact h
      · exact absurd (ih T2 a2 a3 T1 k m a1 h8) a4

/-- A candidate with a quorum of votes holds all that was committed in the terms before. -/
theorem winner_complete {n : Nat} {g : Ghost} (gw : GW n g) {T : Nat} {c : Server}
    {q : Server → Bool} (hc : g.V T c = some c) (hq : quorum (cfg n (g.CL T c)) q = true)
    (hv : ∀ j, q j = true → g.V T j = some c) :
    ∀ T0 k m, T0 < T → RC n g T0 k m → (g.L T0).take k <+: g.CL T c := by
  obtain ⟨_, h1, h2⟩ := gw.cand T c hc
  intro T0 k m h3 h4
  refine core gw h1 h2 hq (fun T _ hT => leader_complete gw T hT) ?_ T0 h3 k m h4
  intro j hj
  obtain ⟨_, h5, h6, h7⟩ := gw.vote T j c (hv j hj)
  refine ⟨g.VL T j, h5, h6, ?_⟩
  intro T1 k m h8 h9 h10
  rcases h7 T1 k h9.1 h8 h10 with h | ⟨T2, a1, a2, a3, a4⟩
  · exact h
  · exact absurd (leader_complete gw T2 a3 T1 k m a1 h9) a4

/-- Only one candidate can win a term. -/
theorem winner_unique {n : Nat} {g : Ghost} (gw : GW n g) {T : Nat} {c c1 : Server}
    {q : Server → Bool} (hc : g.V T c = some c) (hq : quorum (cfg n (g.CL T c)) q = true)
    (hv : ∀ j, q j = true → g.V T j = some c) (h1 : g.ldr T = some c1) : c = c1 := by
  have hT : g.ldr T ≠ none := by rw [h1]; simp
  obtain ⟨_, h2, h3⟩ := gw.cand T c hc
  have hnear := adj gw (WF_E gw hT) h2 (E_term gw hT) h3 (leader_complete gw T hT)
    (winner_complete gw hc hq hv)
  obtain ⟨q1, hq1, hqv⟩ := gw.ldr_won T c1 h1
  obtain ⟨j, hj1, hj2⟩ := near_overlap hnear hq1 hq
  have h4 := (hqv j hj1).1
  rw [hv j hj2] at h4
  exact Option.some.inj h4

/-! ## How the history grows -/

structure Ext (g g' : Ghost) : Prop where
  ldr : ∀ T c, g.ldr T = some c → g'.ldr T = some c
  E : ∀ T, g.ldr T ≠ none → g'.E T = g.E T
  L : ∀ T, g.ldr T ≠ none → g.L T <+: g'.L T
  A : ∀ T j, g.A T j ≤ g'.A T j
  V : ∀ T j c, g.V T j = some c → g'.V T j = some c
  VL : ∀ T j c, g.V T j = some c → g'.VL T j = g.VL T j
  CL : ∀ T c, g.V T c = some c → g'.CL T c = g.CL T c

theorem Ext_refl (g : Ghost) : Ext g g := by
  exact ⟨fun _ _ h => h, fun _ _ => rfl, fun _ _ => List.prefix_rfl, fun _ _ => Nat.le_refl _,
    fun _ _ _ h => h, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Ext_ne {g g' : Ghost} (x : Ext g g') {T : Nat} (h : g.ldr T ≠ none) : g'.ldr T ≠ none := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
  rw [x.ldr T c hc]; simp

theorem WF_ext {g g' : Ghost} (x : Ext g g') {l : List Entry} (w : WF g l) : WF g' l := by
  intro d h0 h1
  obtain ⟨a, b, c, e⟩ := w d h0 h1
  refine ⟨Ext_ne x a, ?_, ?_, ?_⟩
  · rw [x.E _ a]; exact b
  · exact Nat.le_trans c (x.L _ a).length_le
  · rw [e, take_eq_of_pre (x.L _ a) c]

theorem RC_ext {n : Nat} {g g' : Ghost} (x : Ext g g') {T k m : Nat} (h : RC n g T k m) :
    RC n g' T k m := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨Ext_ne x a, ?_, c, Nat.le_trans d (x.L _ a).length_le, ?_⟩
  · rw [x.E _ a]; exact b
  · rw [← take_eq_of_pre (x.L _ a) d]
    refine quorum_mono ?_ e
    intro j hj
    have h1 := x.A T j
    simp only [decide_eq_true_eq] at *
    omega

theorem AckOK_ext {n : Nat} {g g' : Ghost} (gw : GW n g) (x : Ext g g') {j : Server}
    {l : List Entry} {a b : Nat} (ha : ∀ T, T < a → g'.A T j = g.A T j) (h : AckOK g j l a b) :
    AckOK g' j l a b := by
  intro T k h1 h2 h3
  rw [ha T h2] at h3
  by_cases h0 : g.ldr T = none
  · rw [gw.ack_none T j h0] at h3
    have : k = 0 := by omega
    subst this; left; simp
  · have h4 := take_eq_of_pre (x.L T h0) (Nat.le_trans h3 (gw.ack_le T j))
    rw [← h4]
    rcases h T k h0 h2 h3 with h | ⟨T', a1, a2, a3, a4⟩
    · exact Or.inl h
    · exact Or.inr ⟨T', a1, a2, Ext_ne x a3, by rw [x.E _ a3]; exact a4⟩

theorem AckOK_weak {g : Ghost} {j : Server} {l : List Entry} {a b a' b' : Nat}
    (h : AckOK g j l a b) (ha : a' ≤ a) (hb : b ≤ b') : AckOK g j l a' b' := by
  intro T k h1 h2 h3
  rcases h T k h1 (by omega) h3 with h | ⟨T', a1, a2, a3, a4⟩
  · exact Or.inl h
  · exact Or.inr ⟨T', a1, by omega, a3, a4⟩

def upd {α : Type} (f : Nat → α) (T : Nat) (a : α) : Nat → α := fun T' => if T' = T then a else f T'

def upd2 {α : Type} (f : Nat → Server → α) (T : Nat) (j : Server) (a : α) : Nat → Server → α :=
  fun T' j' => if T' = T ∧ j' = j then a else f T' j'

theorem upd_eq {α : Type} (f : Nat → α) (T : Nat) (a : α) : upd f T a T = a := by
  simp [upd]

theorem upd_ne {α : Type} (f : Nat → α) {T T' : Nat} (a : α) (h : T' ≠ T) :
    upd f T a T' = f T' := by
  simp [upd, h]

theorem upd2_eq {α : Type} (f : Nat → Server → α) (T : Nat) (j : Server) (a : α) :
    upd2 f T j a T j = a := by
  simp [upd2]

theorem upd2_ne {α : Type} (f : Nat → Server → α) {T T' : Nat} {j j' : Server} (a : α)
    (h : ¬ (T' = T ∧ j' = j)) : upd2 f T j a T' j' = f T' j' := by
  simp only [upd2, if_neg h]

/-- `j`, with log `l`, votes for `c` in term `T`. -/
def castVote (g : Ghost) (T : Nat) (j c : Server) (l : List Entry) (cl : Nat → Server → List Entry) :
    Ghost :=
  { g with V := upd2 g.V T j (some c), VL := upd2 g.VL T j l, CL := cl }

def elect (g : Ghost) (T : Nat) (c : Server) : Ghost :=
  { g with ldr := upd g.ldr T (some c), E := upd g.E T (g.CL T c), L := upd g.L T (g.CL T c) }

def append (g : Ghost) (T : Nat) (e : Entry) : Ghost :=
  { g with L := upd g.L T (g.L T ++ [e]) }

def ack (g : Ghost) (T : Nat) (j : Server) (k : Nat) : Ghost :=
  { g with A := upd2 g.A T j (max (g.A T j) k) }

theorem cast_Ext {g : Ghost} {T : Nat} {j c : Server} {l : List Entry}
    {cl : Nat → Server → List Entry} (hV : g.V T j = none)
    (hcl : ∀ T' c', g.V T' c' = some c' → cl T' c' = g.CL T' c') : Ext g (castVote g T j c l cl) := by
  refine ⟨fun _ _ h => h, fun _ _ => rfl, fun _ _ => List.prefix_rfl, fun _ _ => Nat.le_refl _,
    ?_, ?_, hcl⟩
  · intro T' j' c' h
    show upd2 g.V T j (some c) T' j' = some c'
    rw [upd2_ne]; exact h
    rintro ⟨rfl, rfl⟩; rw [hV] at h; cases h
  · intro T' j' c' h
    show upd2 g.VL T j l T' j' = _
    rw [upd2_ne]
    rintro ⟨rfl, rfl⟩; rw [hV] at h; cases h

theorem cast_GW {n : Nat} {g : Ghost} (gw : GW n g) {T : Nat} {j c : Server} {l : List Entry}
    {cl : Nat → Server → List Entry} (hV : g.V T j = none)
    (hcl : ∀ T' c', g.V T' c' = some c' → cl T' c' = g.CL T' c') (hT : 0 < T) (w : WF g l)
    (hu : Upd l (cl T c))
    (hc : (c = j ∧ (∀ d, termAt (cl T c) d < T) ∧ WF g (cl T c)) ∨ g.V T c = some c)
    (hack : AckOK g j l T (T + 1)) : GW n (castVote g T j c l cl) := by
  have x : Ext g (castVote g T j c l cl) := cast_Ext hV hcl
  have hA : ∀ T' j', (castVote g T j c l cl).A T' j' = g.A T' j' := fun _ _ => rfl
  constructor
  · exact gw.pos
  · intro T' c' h
    have h1 := gw.ldr_cand T' c' h
    exact ⟨x.V _ _ _ h1.1, h1.2.trans (hcl _ _ h1.1).symm⟩
  · intro T' c' h
    obtain ⟨q, h1, h2⟩ := gw.ldr_won T' c' h
    refine ⟨q, h1, fun i hi => ?_⟩
    obtain ⟨h3, h4⟩ := h2 i hi
    refine ⟨x.V _ _ _ h3, ?_⟩
    rw [x.VL _ _ _ h3]
    exact AckOK_ext gw x (fun T _ => hA T i) h4
  · exact gw.E_L
  · exact gw.L_term
  · intro T' h d v h1 h2
    obtain ⟨⟨k, m, h3, h4⟩, h5⟩ := gw.L_cfg T' h d v h1 h2
    exact ⟨⟨k, m, RC_ext x h3, h4⟩, h5⟩
  · intro T' i c' h
    by_cases hi : T' = T ∧ i = j
    · obtain ⟨rfl, rfl⟩ := hi
      have h1 : some c = some c' := by rw [← h]; exact (upd2_eq g.V T' i (some c)).symm
      cases h1
      have h2 : (castVote g T' i c l cl).VL T' i = l := upd2_eq g.VL T' i l
      rw [h2]
      refine ⟨?_, WF_ext x w, hu, AckOK_ext gw x (fun T _ => hA T i) hack⟩
      rcases hc with ⟨rfl, _⟩ | hc
      · exact h
      · exact x.V _ _ _ hc
    · have h1 : g.V T' i = some c' := by rw [← h]; exact (upd2_ne g.V (some c) hi).symm
      obtain ⟨h2, h3, h4, h5⟩ := gw.vote T' i c' h1
      rw [x.VL _ _ _ h1, x.CL _ _ h2]
      exact ⟨x.V _ _ _ h2, WF_ext x h3, h4, AckOK_ext gw x (fun T _ => hA T i) h5⟩
  · intro T' c' h
    by_cases hi : T' = T ∧ c' = j
    · obtain ⟨rfl, rfl⟩ := hi
      have h1 : some c = some c' := by rw [← h]; exact (upd2_eq g.V T' c' (some c)).symm
      cases h1
      rcases hc with ⟨_, h2, h3⟩ | hc
      · exact ⟨hT, WF_ext x h3, h2⟩
      · rw [hV] at hc; cases hc
    · have h1 : g.V T' c' = some c' := by rw [← h]; exact (upd2_ne g.V (some c) hi).symm
      obtain ⟨h2, h3, h4⟩ := gw.cand T' c' h1
      rw [x.CL _ _ h1]
      exact ⟨h2, WF_ext x h3, h4⟩
  · exact gw.ack_le
  · exact gw.ack_none

theorem elect_Ext {g : Ghost} {T : Nat} {c : Server} (h0 : g.ldr T = none) :
    Ext g (elect g T c) := by
  have ne : ∀ T', g.ldr T' ≠ none → T' ≠ T := by
    rintro T' h rfl; exact h h0
  refine ⟨?_, ?_, ?_, fun _ _ => Nat.le_refl _, fun _ _ _ h => h, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  · intro T' c' h
    show upd g.ldr T (some c) T' = _
    rw [upd_ne _ _ (ne T' (by rw [h]; simp))]; exact h
  · intro T' h; exact upd_ne _ _ (ne T' h)
  · intro T' h
    show _ <+: upd g.L T (g.CL T c) T'
    rw [upd_ne _ _ (ne T' h)]; exact List.prefix_rfl

theorem elect_GW {n : Nat} {g : Ghost} (gw : GW n g) {T : Nat} {c : Server} {q : Server → Bool}
    (h0 : g.ldr T = none) (hc : g.V T c = some c) (hq : quorum (cfg n (g.CL T c)) q = true)
    (hv : ∀ j, q j = true → g.V T j = some c) : GW n (elect g T c) := by
  have x : Ext g (elect g T c) := elect_Ext h0
  have hA : ∀ T' j', (elect g T c).A T' j' = g.A T' j' := fun _ _ => rfl
  have eE : (elect g T c).E T = g.CL T c := upd_eq _ _ _
  have eL : (elect g T c).L T = g.CL T c := upd_eq _ _ _
  have el : (elect g T c).ldr T = some c := upd_eq _ _ _
  have nE : ∀ T', T' ≠ T → (elect g T c).E T' = g.E T' := fun _ h => upd_ne _ _ h
  have nL : ∀ T', T' ≠ T → (elect g T c).L T' = g.L T' := fun _ h => upd_ne _ _ h
  have nl : ∀ T', T' ≠ T → (elect g T c).ldr T' = g.ldr T' := fun _ h => upd_ne _ _ h
  constructor
  · intro T' h
    by_cases hT : T' = T
    · subst hT; exact (gw.cand _ _ hc).1
    · rw [nl T' hT] at h; exact gw.pos T' h
  · intro T' c' h
    by_cases hT : T' = T
    · subst hT; rw [el] at h; cases h; exact ⟨hc, eE⟩
    · rw [nl T' hT] at h; rw [nE T' hT]; exact gw.ldr_cand T' c' h
  · intro T' c' h
    by_cases hT : T' = T
    · subst hT; rw [el] at h; cases h; rw [eE]
      refine ⟨q, hq, fun j hj => ⟨hv j hj, ?_⟩⟩
      apply AckOK_ext gw x (fun T _ => hA T j)
      intro T k h1 h2 h3
      rcases (gw.vote T' j c (hv j hj)).2.2.2 T k h1 h2 h3 with h | ⟨T2, a1, a2, a3, a4⟩
      · exact Or.inl h
      · refine Or.inr ⟨T2, a1, ?_, a3, a4⟩
        have : T2 ≠ T' := by rintro rfl; exact a3 h0
        omega
    · rw [nl T' hT] at h; rw [nE T' hT]
      obtain ⟨q, h1, h2⟩ := gw.ldr_won T' c' h
      exact ⟨q, h1, fun j hj => ⟨(h2 j hj).1, AckOK_ext gw x (fun T _ => hA T j) (h2 j hj).2⟩⟩
  · intro T' h
    by_cases hT : T' = T
    · subst hT; rw [eE, eL]; exact List.prefix_rfl
    · rw [nl T' hT] at h; rw [nE T' hT, nL T' hT]; exact gw.E_L T' h
  · intro T' h d
    by_cases hT : T' = T
    · subst hT; rw [eE, eL]; intro h1 h2; omega
    · rw [nl T' hT] at h; rw [nE T' hT, nL T' hT]; exact gw.L_term T' h d
  · intro T' h d v
    by_cases hT : T' = T
    · subst hT; rw [eE, eL]; intro h1 h2
      have := (configOf_le (l := g.CL T' c) (d := d) (by rw [h2]; simp)).2
      omega
    · rw [nl T' hT] at h; rw [nE T' hT, nL T' hT]; intro h1 h2
      obtain ⟨⟨k, m, h3, h4⟩, h5⟩ := gw.L_cfg T' h d v h1 h2
      exact ⟨⟨k, m, RC_ext x h3, h4⟩, h5⟩
  · intro T' j c' h
    obtain ⟨h2, h3, h4, h5⟩ := gw.vote T' j c' h
    exact ⟨h2, WF_ext x h3, h4, AckOK_ext gw x (fun T _ => hA T j) h5⟩
  · intro T' c' h
    obtain ⟨h2, h3, h4⟩ := gw.cand T' c' h
    exact ⟨h2, WF_ext x h3, h4⟩
  · intro T' j
    by_cases hT : T' = T
    · subst hT; rw [hA, gw.ack_none T' j h0]; exact Nat.zero_le _
    · rw [nL T' hT]; exact gw.ack_le T' j
  · intro T' j h
    by_cases hT : T' = T
    · subst hT; rw [el] at h; cases h
    · rw [nl T' hT] at h; exact gw.ack_none T' j h

theorem append_Ext {g : Ghost} {T : Nat} {e : Entry} : Ext g (append g T e) := by
  refine ⟨fun _ _ h => h, fun _ _ => rfl, ?_, fun _ _ => Nat.le_refl _, fun _ _ _ h => h,
    fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  intro T' _
  show _ <+: upd g.L T (g.L T ++ [e]) T'
  by_cases hT : T' = T
  · subst hT; rw [upd_eq]; exact List.prefix_append _ _
  · rw [upd_ne _ _ hT]; exact List.prefix_rfl

theorem append_GW {n : Nat} {g : Ghost} (gw : GW n g) {T : Nat} {e : Entry} (hT : g.ldr T ≠ none)
    (he : e.term = T)
    (hcfg : ∀ v, e.data = .config v → (∃ k m, RC n g T k m ∧
      ∀ x, k < x → x ≤ (g.L T).length → configOf (g.L T) x = none) ∧
      ∃ j, v = toggled n (cfg n (g.L T)) j) : GW n (append g T e) := by
  have x : Ext g (append g T e) := append_Ext
  have hA : ∀ T' j', (append g T e).A T' j' = g.A T' j' := fun _ _ => rfl
  have eL : (append g T e).L T = g.L T ++ [e] := upd_eq _ _ _
  have nL : ∀ T', T' ≠ T → (append g T e).L T' = g.L T' := fun _ h => upd_ne _ _ h
  have eE : ∀ T', (append g T e).E T' = g.E T' := fun _ => rfl
  constructor
  · exact gw.pos
  · exact gw.ldr_cand
  · intro T' c' h
    obtain ⟨q, h1, h2⟩ := gw.ldr_won T' c' h
    exact ⟨q, h1, fun j hj => ⟨(h2 j hj).1, AckOK_ext gw x (fun T _ => hA T j) (h2 j hj).2⟩⟩
  · intro T' h; exact (gw.E_L T' h).trans (x.L T' h)
  · intro T' h d
    by_cases hT' : T' = T
    · subst hT'; rw [eL, eE]; intro h1 h2
      by_cases h3 : d ≤ (g.L T').length
      · rw [termAt_append h3]; exact gw.L_term T' h d h1 h3
      · simp at h2
        have : d = (g.L T').length + 1 := by omega
        rw [this, termAt_snoc, he]
    · rw [nL T' hT']; exact gw.L_term T' h d
  · intro T' h d v
    by_cases hT' : T' = T
    · subst hT'; rw [eL, eE]; intro h1 h2
      by_cases h3 : d ≤ (g.L T').length
      · rw [configOf_append h3] at h2
        obtain ⟨⟨k, m, h4, h5, h6⟩, j, h7⟩ := gw.L_cfg T' h d v h1 h2
        refine ⟨⟨k, m, RC_ext x h4, h5, fun y y1 y2 => ?_⟩, j, ?_⟩
        · rw [configOf_append (by omega)]; exact h6 y y1 y2
        · rw [List.take_append_of_le_length (by omega)]; exact h7
      · have h4 := (configOf_le (l := g.L T' ++ [e]) (d := d) (by rw [h2]; simp)).2
        simp at h4
        have h5 : d = (g.L T').length + 1 := by omega
        subst h5
        have h6 : e.data = .config v := by
          obtain ⟨t, dat⟩ := e
          cases dat with
          | value w => rw [configOf_snoc_value] at h2; cases h2
          | config w => rw [configOf_snoc_config] at h2; cases h2; rfl
        obtain ⟨⟨k, m, h7, h8⟩, j, h9⟩ := hcfg v h6
        refine ⟨⟨k, m, RC_ext x h7, ?_, fun y y1 y2 => ?_⟩, j, ?_⟩
        · have := h7.2.2.2.1; omega
        · rw [configOf_append (by omega)]; exact h8 y y1 (by omega)
        · rw [Nat.add_sub_cancel, List.take_append_length]; exact h9
    · rw [nL T' hT']; intro h1 h2
      obtain ⟨⟨k, m, h3, h4⟩, h5⟩ := gw.L_cfg T' h d v h1 h2
      exact ⟨⟨k, m, RC_ext x h3, h4⟩, h5⟩
  · intro T' j c' h
    obtain ⟨h2, h3, h4, h5⟩ := gw.vote T' j c' h
    exact ⟨h2, WF_ext x h3, h4, AckOK_ext gw x (fun T _ => hA T j) h5⟩
  · intro T' c' h
    obtain ⟨h2, h3, h4⟩ := gw.cand T' c' h
    exact ⟨h2, WF_ext x h3, h4⟩
  · intro T' j
    have h1 := gw.ack_le T' j
    by_cases hT' : T' = T
    · subst hT'; rw [eL, hA]; simp; omega
    · rw [nL T' hT']; exact h1
  · exact gw.ack_none

theorem ack_Ext {g : Ghost} {T : Nat} {j : Server} {k : Nat} : Ext g (ack g T j k) := by
  refine ⟨fun _ _ h => h, fun _ _ => rfl, fun _ _ => List.prefix_rfl, ?_, fun _ _ _ h => h,
    fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  intro T' j'
  show _ ≤ upd2 g.A T j (max (g.A T j) k) T' j'
  by_cases h : T' = T ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := h; rw [upd2_eq]; omega
  · rw [upd2_ne _ _ h]; exact Nat.le_refl _

theorem ack_GW {n : Nat} {g : Ghost} (gw : GW n g) {T : Nat} {j : Server} {k : Nat}
    (hT : g.ldr T ≠ none) (hk : k ≤ (g.L T).length) (hV : ∀ T', T < T' → g.V T' j = none) :
    GW n (ack g T j k) := by
  have x : Ext g (ack g T j k) := ack_Ext
  have eA : (ack g T j k).A T j = max (g.A T j) k := upd2_eq _ _ _ _
  have nA : ∀ T' j', ¬ (T' = T ∧ j' = j) → (ack g T j k).A T' j' = g.A T' j' :=
    fun _ _ h => upd2_ne _ _ h
  have old : ∀ T' i c, g.V T' i = some c → ∀ T0, T0 < T' → (ack g T j k).A T0 i = g.A T0 i := by
    intro T' i c h T0 h0
    apply nA
    rintro ⟨rfl, rfl⟩
    rw [hV T' h0] at h; cases h
  constructor
  · exact gw.pos
  · exact gw.ldr_cand
  · intro T' c' h
    obtain ⟨q, h1, h2⟩ := gw.ldr_won T' c' h
    exact ⟨q, h1, fun i hi =>
      ⟨(h2 i hi).1, AckOK_ext gw x (old T' i c' (h2 i hi).1) (h2 i hi).2⟩⟩
  · exact gw.E_L
  · exact gw.L_term
  · intro T' h d v h1 h2
    obtain ⟨⟨k, m, h3, h4⟩, h5⟩ := gw.L_cfg T' h d v h1 h2
    exact ⟨⟨k, m, RC_ext x h3, h4⟩, h5⟩
  · intro T' i c' h
    obtain ⟨h2, h3, h4, h5⟩ := gw.vote T' i c' h
    exact ⟨h2, WF_ext x h3, h4, AckOK_ext gw x (old T' i c' h) h5⟩
  · intro T' c' h
    obtain ⟨h2, h3, h4⟩ := gw.cand T' c' h
    exact ⟨h2, WF_ext x h3, h4⟩
  · intro T' i
    by_cases h : T' = T ∧ i = j
    · obtain ⟨rfl, rfl⟩ := h
      rw [eA]
      have := gw.ack_le T' i
      show max (g.A T' i) k ≤ (g.L T').length
      omega
    · rw [nA T' i h]; exact gw.ack_le T' i
  · intro T' i h
    by_cases h1 : T' = T ∧ i = j
    · obtain ⟨rfl, rfl⟩ := h1; exact absurd h hT
    · rw [nA T' i h1]; exact gw.ack_none T' i h

/-! ## Invariants of the state -/

/-- `p` was committed in a term up to `T`. -/
def Com (n : Nat) (g : Ghost) (T : Nat) (p : List Entry) : Prop :=
  p = [] ∨ ∃ t k m, t ≤ T ∧ RC n g t k m ∧ p <+: (g.L t).take k

theorem Com_le {n : Nat} {g : Ghost} {T T' : Nat} {p : List Entry} (h : Com n g T p) (hT : T ≤ T') :
    Com n g T' p := by
  rcases h with h | ⟨t, k, m, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨t, k, m, by omega, h2⟩

theorem Com_ext {n : Nat} {g g' : Ghost} (x : Ext g g') {T : Nat} {p : List Entry}
    (h : Com n g T p) : Com n g' T p := by
  rcases h with h | ⟨t, k, m, h1, h2, h3⟩
  · exact Or.inl h
  · refine Or.inr ⟨t, k, m, h1, RC_ext x h2, ?_⟩
    rw [← take_eq_of_pre (x.L t h2.1) (Nat.le_trans h2.2.2.1 h2.2.2.2.1)]
    exact h3

theorem Com_elected {n : Nat} {g : Ghost} (gw : GW n g) {T T' : Nat} {p : List Entry}
    (h : Com n g T p) (hT : T < T') (hl : g.ldr T' ≠ none) : p <+: g.E T' := by
  rcases h with h | ⟨t, k, m, h1, h2, h3⟩
  · rw [h]; exact List.nil_prefix
  · exact h3.trans (leader_complete gw T' hl t k m (by omega) h2)

theorem Com_leader {n : Nat} {g : Ghost} (gw : GW n g) {T T' : Nat} {p : List Entry}
    (h : Com n g T p) (hT : T ≤ T') (hl : g.ldr T' ≠ none) : p <+: g.L T' := by
  rcases h with h | ⟨t, k, m, h1, h2, h3⟩
  · rw [h]; exact List.nil_prefix
  · by_cases ht : t = T'
    · subst ht; exact h3.trans (List.take_prefix _ _)
    · exact (h3.trans (leader_complete gw T' hl t k m (by omega) h2)).trans (gw.E_L T' hl)

theorem Com_total {n : Nat} {g : Ghost} (gw : GW n g) {T T' : Nat} {p p' : List Entry}
    (h : Com n g T p) (h' : Com n g T' p') : p <+: p' ∨ p' <+: p := by
  rcases h with h | ⟨t, k, m, h1, h2, h3⟩
  · rw [h]; exact Or.inl List.nil_prefix
  · rcases h' with h' | ⟨t', k', m', h1', h2', h3'⟩
    · rw [h']; exact Or.inr List.nil_prefix
    · have a : Com n g t p := Or.inr ⟨t, k, m, Nat.le_refl _, h2, h3⟩
      have b : Com n g t' p' := Or.inr ⟨t', k', m', Nat.le_refl _, h2', h3'⟩
      by_cases ht : t ≤ t'
      · exact List.prefix_or_prefix_of_prefix (Com_leader gw a ht h2'.1)
          (Com_leader gw b (Nat.le_refl _) h2'.1)
      · exact List.prefix_or_prefix_of_prefix (Com_leader gw a (Nat.le_refl _) h2.1)
          (Com_leader gw b (by omega) h2.1)

structure SI (g : Ghost) (s : State) (i : Server) : Prop where
  saved : s.savedTerm i = s.term i
  lci : s.latestConfigIndex i = lastConfigIndex (s.log i)
  lc : s.latestConfig i = cfg s.n (s.log i)
  prev_le : previousConfigIndex (s.log i) ≤ s.committedConfigIndex i
  cci_le : s.committedConfigIndex i ≤ lastConfigIndex (s.log i)
  wf : WF g (s.log i)
  log_term : ∀ d, termAt (s.log i) d ≤ s.term i
  vote_fut : ∀ T, s.term i < T → g.V T i = none
  vote_now : ∀ c, g.V (s.term i) i = some c →
    s.vote i = some c ∧ s.savedVoteTerm i = s.term i ∧ s.savedVote i = some c
  pend : ∀ b, s.pendingVote i = some b → s.role i = .follower ∧ b.term ≤ s.term i ∧
    (∀ T, b.term ≤ T → g.V T i = none) ∧ (b.term = s.term i → s.vote i = some b.candidate) ∧
    g.V b.term b.candidate = some b.candidate ∧ Upd (s.log i) (g.CL b.term b.candidate) ∧
    AckOK g i (s.log i) b.term (b.term + 1)
  cand : s.role i = .candidate → g.V (s.term i) i = some i ∧ g.CL (s.term i) i = s.log i ∧
    g.ldr (s.term i) ≠ some i ∧ ∀ j, s.granted i j = true → g.V (s.term i) j = some i
  lead : s.role i = .leader → g.ldr (s.term i) = some i ∧ g.L (s.term i) = s.log i ∧
    (∀ j, s.matched i j ≤ g.A (s.term i) j) ∧ (∀ j, s.next i j ≤ (s.log i).length + 1) ∧
    (s.committedConfigIndex i ≤ s.commit i ∨ s.committedConfigIndex i ≤ (g.E (s.term i)).length)
  ack_fut : ∀ T, s.term i < T → g.A T i = 0
  ack_log : AckOK g i (s.log i) (s.term i + 1) (s.term i + 1)
  commit_le : s.commit i ≤ (s.log i).length
  com : Com s.n g (s.term i) ((s.log i).take (s.commit i))

def MI (n : Nat) (g : Ghost) (m : Message) : Prop :=
  match m.body with
  | .voteRequest lt li => g.V m.term m.source = some m.source ∧
      lt = lastTerm (g.CL m.term m.source) ∧ li = (g.CL m.term m.source).length
  | .voteResponse granted => granted = true → g.V m.term m.source = some m.dest
  | .appendRequest kind prev prevTerm entries commit => g.ldr m.term ≠ none ∧
      prev + entries.length ≤ (g.L m.term).length ∧
      entries = ((g.L m.term).take (prev + entries.length)).drop prev ∧
      (0 < prev → prevTerm = termAt (g.L m.term) prev) ∧
      commit ≤ prev + entries.length ∧ Com n g m.term ((g.L m.term).take commit) ∧
      (kind = .heartbeat → prev = 0 ∧ entries = [] ∧ commit = 0)
  | .appendResponse kind success index => kind = .replicate → success = true →
      index ≤ g.A m.term m.source

theorem MI_ext {n : Nat} {g g' : Ghost} (x : Ext g g') {m : Message} (h : MI n g m) :
    MI n g' m := by
  obtain ⟨src, dst, T, body⟩ := m
  cases body with
  | voteRequest lt li =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨x.V _ _ _ h1, by rw [x.CL _ _ h1]; exact h2, by rw [x.CL _ _ h1]; exact h3⟩
  | voteResponse granted => intro hg; exact x.V _ _ _ (h hg)
  | appendRequest kind prev prevTerm entries commit =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    have hp := x.L _ h1
    have hl := hp.length_le
    refine ⟨Ext_ne x h1, Nat.le_trans h2 hl, ?_, ?_, h5, ?_, h7⟩
    · rw [← take_eq_of_pre hp h2]; exact h3
    · intro h0; rw [← termAt_pre hp (Nat.le_trans (Nat.le_add_right _ _) h2)]; exact h4 h0
    · rw [← take_eq_of_pre hp (Nat.le_trans h5 h2)]; exact Com_ext x h6
  | appendResponse kind success index =>
    intro h1 h2; exact Nat.le_trans (h h1 h2) (x.A _ _)

structure Core (g : Ghost) (s : State) : Prop where
  gw : GW s.n g
  npos : 0 < s.n
  si : ∀ i, SI g s i
  mi : ∀ m, 0 < s.messages m → MI s.n g m

structure Inv (g : Ghost) (s : State) : Prop where
  core : Core g s
  com : ∀ e, s.committed e = true → Com s.n g e.term e.entries ∧ e.term ≤ s.term e.server ∧
    e.entries <+: s.log e.server
  el : ∀ e, s.elected e = true → g.ldr e.term = some e.server ∧ g.E e.term = e.entries

/-- `t` agrees with `s` on all that the invariants of server `i` name. -/
structure Same (s t : State) (i : Server) : Prop where
  n : t.n = s.n
  term : t.term i = s.term i
  vote : t.vote i = s.vote i
  role : t.role i = s.role i
  log : t.log i = s.log i
  commit : t.commit i = s.commit i
  next : t.next i = s.next i
  matched : t.matched i = s.matched i
  granted : t.granted i = s.granted i
  latestConfig : t.latestConfig i = s.latestConfig i
  committedConfigIndex : t.committedConfigIndex i = s.committedConfigIndex i
  latestConfigIndex : t.latestConfigIndex i = s.latestConfigIndex i
  savedTerm : t.savedTerm i = s.savedTerm i
  savedVoteTerm : t.savedVoteTerm i = s.savedVoteTerm i
  savedVote : t.savedVote i = s.savedVote i
  pendingVote : t.pendingVote i = s.pendingVote i

theorem SI_frame {g g' : Ghost} {s t : State} {i : Server} (gw : GW s.n g) (x : Ext g g')
    (h : SI g s i) (e : Same s t i) (hV : ∀ T, g'.V T i = g.V T i) (hA : ∀ T, g'.A T i = g.A T i)
    (hc : s.role i = .candidate → g'.ldr (s.term i) ≠ some i)
    (hl : s.role i = .leader → g'.L (s.term i) = g.L (s.term i)) : SI g' t i := by
  constructor
  · rw [e.savedTerm, e.term]; exact h.saved
  · rw [e.latestConfigIndex, e.log]; exact h.lci
  · rw [e.latestConfig, e.log, e.n]; exact h.lc
  · rw [e.committedConfigIndex, e.log]; exact h.prev_le
  · rw [e.committedConfigIndex, e.log]; exact h.cci_le
  · rw [e.log]; exact WF_ext x h.wf
  · rw [e.log, e.term]; exact h.log_term
  · rw [e.term]; intro T hT; rw [hV]; exact h.vote_fut T hT
  · rw [e.term, e.vote, e.savedVoteTerm, e.savedVote, hV]; exact h.vote_now
  · intro b hb
    rw [e.pendingVote] at hb
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.pend b hb
    rw [e.role, e.term, e.vote, e.log, x.CL _ _ h5]
    exact ⟨h1, h2, fun T hT => by rw [hV]; exact h3 T hT, h4, x.V _ _ _ h5, h6,
      AckOK_ext gw x (fun T _ => hA T) h7⟩
  · intro hr
    rw [e.role] at hr
    obtain ⟨h1, h2, h3, h4⟩ := h.cand hr
    rw [e.term, e.log, e.granted, hV, x.CL _ _ h1]
    exact ⟨h1, h2, hc hr, fun j hj => x.V _ _ _ (h4 j hj)⟩
  · intro hr
    rw [e.role] at hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.lead hr
    rw [e.term, e.log, e.matched, e.next, e.committedConfigIndex, e.commit, hl hr,
      x.E _ (by rw [h1]; simp)]
    exact ⟨x.ldr _ _ h1, h2, fun j => Nat.le_trans (h3 j) (x.A _ _), h4, h5⟩
  · rw [e.term]; intro T hT; rw [hA]; exact h.ack_fut T hT
  · rw [e.log, e.term]; exact AckOK_ext gw x (fun T _ => hA T) h.ack_log
  · rw [e.commit, e.log]; exact h.commit_le
  · rw [e.n, e.term, e.log, e.commit]; exact Com_ext x h.com

theorem SI_same {g : Ghost} {s t : State} {i : Server} (gw : GW s.n g) (h : SI g s i)
    (e : Same s t i) : SI g t i := by
  exact SI_frame gw (Ext_refl g) h e (fun _ => rfl) (fun _ => rfl) (fun hr => (h.cand hr).2.2.1)
    (fun _ => rfl)

theorem AckOK_later {g : Ghost} {i : Server} {l : List Entry} {a a' : Nat}
    (h : AckOK g i l a a) (ha : a ≤ a') (h0 : ∀ T, a ≤ T → g.A T i = 0) : AckOK g i l a' a' := by
  intro T k h1 h2 h3
  by_cases hT : T < a
  · rcases h T k h1 hT h3 with h | ⟨T', a1, a2, a3⟩
    · exact Or.inl h
    · exact Or.inr ⟨T', a1, by omega, a3⟩
  · rw [h0 T (by omega)] at h3
    have : k = 0 := by omega
    subst this; left; simp

/-- Server `i` becomes a follower, perhaps in a later term, and keeps its log. -/
theorem SI_down {g : Ghost} {s t : State} {i : Server} (h : SI g s i) (n : t.n = s.n)
    (term : s.term i ≤ t.term i) (savedTerm : t.savedTerm i = t.term i)
    (vote : t.term i = s.term i → t.vote i = s.vote i) (role : t.role i = .follower)
    (log : t.log i = s.log i) (commit : t.commit i = s.commit i)
    (latestConfig : t.latestConfig i = s.latestConfig i)
    (committedConfigIndex : t.committedConfigIndex i = s.committedConfigIndex i)
    (latestConfigIndex : t.latestConfigIndex i = s.latestConfigIndex i)
    (savedVoteTerm : t.savedVoteTerm i = s.savedVoteTerm i)
    (savedVote : t.savedVote i = s.savedVote i)
    (pendingVote : t.pendingVote i = s.pendingVote i) : SI g t i := by
  constructor
  · exact savedTerm
  · rw [latestConfigIndex, log]; exact h.lci
  · rw [latestConfig, log, n]; exact h.lc
  · rw [committedConfigIndex, log]; exact h.prev_le
  · rw [committedConfigIndex, log]; exact h.cci_le
  · rw [log]; exact h.wf
  · rw [log]; intro d; exact Nat.le_trans (h.log_term d) term
  · intro T hT; exact h.vote_fut T (by omega)
  · intro c hc
    by_cases ht : t.term i = s.term i
    · rw [ht] at hc ⊢
      rw [vote ht, savedVoteTerm, savedVote]; exact h.vote_now c hc
    · rw [h.vote_fut _ (by omega)] at hc; cases hc
  · intro b hb
    rw [pendingVote] at hb
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.pend b hb
    rw [log]
    refine ⟨role, by omega, h3, fun hbt => ?_, h5, h6, h7⟩
    rw [vote (by omega)]; exact h4 (by omega)
  · intro hr; rw [role] at hr; cases hr
  · intro hr; rw [role] at hr; cases hr
  · intro T hT; exact h.ack_fut T (by omega)
  · rw [log]; exact AckOK_later h.ack_log (by omega) (fun T hT => h.ack_fut T (by omega))
  · rw [commit, log]; exact h.commit_le
  · rw [n, log, commit]; exact Com_le h.com term

theorem Core_record {g : Ghost} {s t : State} (c : Core g t) : Core g (record s t) := by
  refine ⟨c.gw, c.npos, fun i => ?_, c.mi⟩
  have h := c.si i
  exact ⟨h.saved, h.lci, h.lc, h.prev_le, h.cci_le, h.wf, h.log_term, h.vote_fut, h.vote_now, h.pend,
    h.cand, h.lead, h.ack_fut, h.ack_log, h.commit_le, h.com⟩

/-- The events that a step records keep the invariants. -/
theorem inv_record {g g' : Ghost} {s t : State} (h : Inv g s) (x : Ext g g') (c : Core g' t)
    (hn : t.n = s.n) (hc : t.committed = s.committed) (he : t.elected = s.elected)
    (ht : ∀ i, s.term i ≤ t.term i)
    (hl : ∀ i p T, Com s.n g T p → T ≤ s.term i → p <+: s.log i → p <+: t.log i)
    (hr : ∀ i, s.role i ≠ .leader → t.role i = .leader →
      g'.ldr (t.term i) = some i ∧ g'.E (t.term i) = t.log i) : Inv g' (record s t) := by
  refine ⟨Core_record c, ?_, ?_⟩
  · intro e hev
    show Com t.n g' e.term e.entries ∧ e.term ≤ t.term e.server ∧ e.entries <+: t.log e.server
    have hev2 : (s.committed e || decide (s.commit e.server < t.commit e.server ∧
      e = ⟨e.server, t.term e.server, (t.log e.server).take (t.commit e.server)⟩)) = true := hev
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hev2
    rcases hev2 with h1 | ⟨_, h1⟩
    · obtain ⟨a1, a2, a3⟩ := h.com e h1
      rw [hn]
      exact ⟨Com_ext x a1, Nat.le_trans a2 (ht _), hl _ _ _ a1 a2 a3⟩
    · obtain ⟨sv, T, p⟩ := e
      simp only [Event.mk.injEq, true_and] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨(c.si sv).com, Nat.le_refl _, List.take_prefix _ _⟩
  · intro e hev
    have hev2 : (s.elected e || decide (s.role e.server ≠ .leader ∧
      t.role e.server = .leader ∧ e = ⟨e.server, t.term e.server, t.log e.server⟩)) = true := hev
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hev2
    rcases hev2 with h1 | ⟨h1, h2, h3⟩
    · obtain ⟨a1, a2⟩ := h.el e h1
      exact ⟨x.ldr _ _ a1, by rw [x.E _ (by rw [a1]; simp)]; exact a2⟩
    · obtain ⟨sv, T, p⟩ := e
      simp only [Event.mk.injEq, true_and] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact hr sv h1 h2

/-- A step that keeps every log and makes no leader. -/
theorem inv_record' {g g' : Ghost} {s t : State} (h : Inv g s) (x : Ext g g') (c : Core g' t)
    (hn : t.n = s.n) (hc : t.committed = s.committed) (he : t.elected = s.elected)
    (ht : ∀ i, s.term i ≤ t.term i) (hl : t.log = s.log)
    (hr : ∀ i, s.role i ≠ .leader → t.role i ≠ .leader) : Inv g' (record s t) := by
  refine inv_record h x c hn hc he ht ?_ ?_
  · intro i p T _ _ hp; rw [hl]; exact hp
  · intro i h1 h2; exact absurd h2 (hr i h1)

theorem set_eq {α : Type} (f : Server → α) (i : Server) (a : α) : set f i a i = a := by
  simp [set]

theorem set_ne {α : Type} (f : Server → α) {i j : Server} (a : α) (h : j ≠ i) :
    set f i a j = f j := by
  simp [set, h]

theorem add_pos {m x : Message} {b : Bag} (h : 0 < add m b x) : x = m ∨ 0 < b x := by
  unfold add at h
  by_cases hx : x = m
  · exact Or.inl hx
  · rw [if_neg hx] at h; exact Or.inr h

theorem remove_pos {m x : Message} {b : Bag} (h : 0 < remove m b x) : 0 < b x := by
  unfold remove at h
  split at h <;> omega

theorem reply_pos {r m x : Message} {b : Bag} (h : 0 < add r (remove m b) x) : x = r ∨ 0 < b x := by
  rcases add_pos h with h | h
  · exact Or.inl h
  · exact Or.inr (remove_pos h)

theorem record_self (s : State) : record s s = s := by
  have h1 : (fun e : Event => s.committed e || decide (s.commit e.server < s.commit e.server ∧
      e = ⟨e.server, s.term e.server, (s.log e.server).take (s.commit e.server)⟩)) =
      s.committed := by
    funext e; simp
  have h2 : (fun e : Event => s.elected e || decide (s.role e.server ≠ .leader ∧
      s.role e.server = .leader ∧ e = ⟨e.server, s.term e.server, s.log e.server⟩)) =
      s.elected := by
    funext e
    have : ¬ (s.role e.server ≠ .leader ∧ s.role e.server = .leader ∧
      e = ⟨e.server, s.term e.server, s.log e.server⟩) := fun h => h.1 h.2.1
    simp only [decide_eq_false this, Bool.or_false]
  unfold record
  rw [h1, h2]

/-- A step that changes only messages, contacts and blocked disks. -/
theorem inv_same {g : Ghost} {s t : State} (h : Inv g s) (e : ∀ i, Same s t i)
    (hc : t.committed = s.committed) (he : t.elected = s.elected)
    (hm : ∀ m, 0 < t.messages m → MI s.n g m) : Inv g (record s t) := by
  have hn : t.n = s.n := (e 0).n
  refine inv_record' h (Ext_refl g) ⟨by rw [hn]; exact h.core.gw, by rw [hn]; exact h.core.npos,
    fun i => SI_same h.core.gw (h.core.si i) (e i), by rw [hn]; exact hm⟩ hn hc he
    (fun i => Nat.le_of_eq (e i).term.symm) (funext fun i => (e i).log) ?_
  intro i hi; rw [(e i).role]; exact hi

/-- A step that changes server `i` and keeps its log, and that makes no leader. -/
theorem inv_one {g g' : Ghost} {s t : State} (i : Server) (h : Inv g s) (x : Ext g g')
    (gw' : GW s.n g') (hi : SI g' t i) (hj : ∀ j, j ≠ i → SI g' t j) (hn : t.n = s.n)
    (hc : t.committed = s.committed) (he : t.elected = s.elected)
    (hm : ∀ m, 0 < t.messages m → MI s.n g' m) (ht : s.term i ≤ t.term i)
    (htj : ∀ j, j ≠ i → t.term j = s.term j) (hl : t.log = s.log)
    (hr : s.role i ≠ .leader → t.role i ≠ .leader) (hrj : ∀ j, j ≠ i → t.role j = s.role j) :
    Inv g' (record s t) := by
  refine inv_record' h x ⟨by rw [hn]; exact gw', by rw [hn]; exact h.core.npos, ?_,
    by rw [hn]; exact hm⟩ hn hc he ?_ hl ?_
  · intro j
    by_cases hji : j = i
    · subst hji; exact hi
    · exact hj j hji
  · intro j
    by_cases hji : j = i
    · subst hji; exact ht
    · exact Nat.le_of_eq (htj j hji).symm
  · intro j
    by_cases hji : j = i
    · subst hji; exact hr
    · rw [hrj j hji]; exact id

theorem lci_mono {l l' : List Entry} (h : l <+: l') : lastConfigIndex l ≤ lastConfigIndex l' := by
  rcases lci_spec l with h1 | h1
  · omega
  · apply lci_max; rw [← configOf_pre h (lci_le l)]; exact h1

theorem AckOK_log {g : Ghost} {j : Server} {l l' : List Entry} {a b : Nat} (h : AckOK g j l a b)
    (hl : l <+: l') : AckOK g j l' a b := by
  intro T k h1 h2 h3
  rcases h T k h1 h2 h3 with h | h
  · exact Or.inl (h.trans hl)
  · exact Or.inr h

/-! ## Elections -/

theorem step_timeout {g : Ghost} {s : State} (h : Inv g s) (i : Server) :
    ∃ g', Inv g' (step s (.timeout i)) := by
  have hsi := h.core.si i
  have gw := h.core.gw
  unfold step
  simp only [protocolStep]
  split
  case isFalse => rw [record_self]; exact ⟨g, h⟩
  case isTrue hen =>
    obtain ⟨h1, h2, h3⟩ := hen
    have hV : g.V (s.term i + 1) i = none := hsi.vote_fut _ (by omega)
    have hcl : ∀ T' c', g.V T' c' = some c' →
        upd2 g.CL (s.term i + 1) i (s.log i) T' c' = g.CL T' c' := by
      intro T' c' h'
      apply upd2_ne
      rintro ⟨rfl, rfl⟩; rw [hV] at h'; cases h'
    have ecl : upd2 g.CL (s.term i + 1) i (s.log i) (s.term i + 1) i = s.log i := upd2_eq _ _ _ _
    have x := cast_Ext (c := i) (l := s.log i) hV hcl
    have gw' := cast_GW (l := s.log i) (c := i) gw hV hcl (by omega) hsi.wf
      (by rw [ecl]; exact Or.inr ⟨rfl, Nat.le_refl _⟩)
      (by left; rw [ecl]; exact ⟨rfl, fun d => by have := hsi.log_term d; omega, hsi.wf⟩)
      (AckOK_weak hsi.ack_log (Nat.le_refl _) (by omega))
    generalize hg : castVote g (s.term i + 1) i i (s.log i)
      (upd2 g.CL (s.term i + 1) i (s.log i)) = g' at x gw'
    have eV : g'.V (s.term i + 1) i = some i := by rw [← hg]; exact upd2_eq _ _ _ _
    have nV : ∀ T j, ¬ (T = s.term i + 1 ∧ j = i) → g'.V T j = g.V T j := by
      intro T j hj; rw [← hg]; exact upd2_ne _ _ hj
    have eC : g'.CL (s.term i + 1) i = s.log i := by rw [← hg]; exact ecl
    have eA : g'.A = g.A := by rw [← hg]; rfl
    have el : g'.ldr = g.ldr := by rw [← hg]; rfl
    have eL : g'.L = g.L := by rw [← hg]; rfl
    clear hg
    refine ⟨g', inv_one i h x gw' ?_ ?_ rfl rfl rfl ?_ ?_ ?_ rfl ?_ ?_⟩
    · constructor
      · simp only [set_eq]
      · exact hsi.lci
      · exact hsi.lc
      · exact hsi.prev_le
      · exact hsi.cci_le
      · exact WF_ext x hsi.wf
      · intro d; simp only [set_eq]; have := hsi.log_term d; omega
      · intro T hT
        simp only [set_eq] at hT
        rw [nV T i (by omega)]; exact hsi.vote_fut T (by omega)
      · intro c hc
        simp only [set_eq] at hc ⊢
        rw [eV] at hc; cases hc; simp
      · intro b hb
        have hb2 : s.pendingVote i = some b := hb
        rw [h3] at hb2; cases hb2
      · intro _
        simp only [set_eq]
        refine ⟨eV, eC, ?_, ?_⟩
        · rw [el]; intro hl
          have := (gw.ldr_cand _ _ hl).1
          rw [hV] at this; cases this
        · intro j hj
          have : j = i := by simpa using hj
          subst this; exact eV
      · intro hr
        simp only [set_eq] at hr; cases hr
      · intro T hT
        simp only [set_eq] at hT
        rw [eA]; exact hsi.ack_fut T (by omega)
      · simp only [set_eq]
        exact AckOK_later (AckOK_ext gw x (fun T _ => by rw [eA]) hsi.ack_log) (by omega)
          (fun T hT => by rw [eA]; exact hsi.ack_fut T (by omega))
      · exact hsi.commit_le
      · simp only [set_eq]
        exact Com_le (Com_ext x hsi.com) (by omega)
    · intro j hj
      refine SI_frame gw x (h.core.si j) ?_ (fun T => nV T j (by simp [hj])) (fun T => by rw [eA])
        (fun hr => by rw [el]; exact ((h.core.si j).cand hr).2.2.1) (fun _ => by rw [eL])
      constructor <;> simp [set, hj]
    · intro m hm
      have hm2 : 0 < broadcast i (s.latestConfig i) (s.term i + 1)
          (.voteRequest (lastTerm (s.log i)) (s.log i).length) s.messages m := hm
      unfold broadcast at hm2
      split at hm2
      · next hx =>
        obtain ⟨_, _, hx⟩ := hx
        rw [hx]
        exact ⟨eV, by show _ = lastTerm (g'.CL _ _); rw [eC], by show _ = (g'.CL _ _).length; rw [eC]⟩
      · exact MI_ext x (h.core.mi m hm2)
    · simp only [set_eq]; omega
    · intro j hj; simp only [set_ne _ _ hj]
    · intro _; simp only [set_eq]; simp
    · intro j hj; simp only [set_ne _ _ hj]

theorem step_becomeLeader {g : Ghost} {s : State} (h : Inv g s) (i : Server) :
    ∃ g', Inv g' (step s (.becomeLeader i)) := by
  have hsi := h.core.si i
  have gw := h.core.gw
  unfold step
  simp only [protocolStep]
  split
  case isFalse => rw [record_self]; exact ⟨g, h⟩
  case isTrue hen =>
    obtain ⟨h1, h2⟩ := hen
    obtain ⟨c1, c2, c3, c4⟩ := hsi.cand h1
    have hq : quorum (cfg s.n (g.CL (s.term i) i)) (s.granted i) = true := by
      rw [c2, ← hsi.lc]; exact h2
    have h0 : g.ldr (s.term i) = none := by
      cases hl : g.ldr (s.term i) with
      | none => rfl
      | some c =>
        exfalso
        have := winner_unique gw c1 hq c4 hl
        subst this; exact c3 hl
    have x := elect_Ext (c := i) h0
    have gw' := elect_GW gw h0 c1 hq c4
    generalize hg : elect g (s.term i) i = g' at x gw'
    have eE : g'.E (s.term i) = s.log i := by rw [← hg, ← c2]; exact upd_eq _ _ _
    have eL : g'.L (s.term i) = s.log i := by rw [← hg, ← c2]; exact upd_eq _ _ _
    have el : g'.ldr (s.term i) = some i := by rw [← hg]; exact upd_eq _ _ _
    have nL : ∀ T, T ≠ s.term i → g'.L T = g.L T := by
      intro T hT; rw [← hg]; exact upd_ne _ _ hT
    have nl : ∀ T, T ≠ s.term i → g'.ldr T = g.ldr T := by
      intro T hT; rw [← hg]; exact upd_ne _ _ hT
    have eA : g'.A = g.A := by rw [← hg]; rfl
    have eV : g'.V = g.V := by rw [← hg]; rfl
    clear hg
    refine ⟨g', inv_record h x ⟨gw', h.core.npos, ?_, ?_⟩ rfl rfl rfl (fun _ => Nat.le_refl _)
      (fun _ _ _ _ _ hp => hp) ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj
        constructor
        · exact hsi.saved
        · exact hsi.lci
        · exact hsi.lc
        · exact hsi.prev_le
        · exact hsi.cci_le
        · exact WF_ext x hsi.wf
        · exact hsi.log_term
        · rw [eV]; exact hsi.vote_fut
        · rw [eV]; exact hsi.vote_now
        · intro b hb
          have := (hsi.pend b hb).1
          rw [h1] at this; cases this
        · intro hr
          simp only [set_eq] at hr; cases hr
        · intro _
          refine ⟨el, eL, ?_, ?_, ?_⟩
          · intro k; simp only [set_eq]; exact Nat.zero_le _
          · intro k; simp only [set_eq]; exact Nat.le_refl _
          · right
            show s.committedConfigIndex j ≤ (g'.E (s.term j)).length
            rw [eE]; exact Nat.le_trans hsi.cci_le (lci_le _)
        · rw [eA]; exact hsi.ack_fut
        · exact AckOK_ext gw x (fun T _ => by rw [eA]) hsi.ack_log
        · exact hsi.commit_le
        · exact Com_ext x hsi.com
      · have hsj := h.core.si j
        refine SI_frame gw x hsj ?_ (fun T => by rw [eV]) (fun T => by rw [eA]) ?_ ?_
        · constructor <;> simp [set, hj]
        · intro hr
          by_cases ht : s.term j = s.term i
          · rw [ht, el]; intro h'; exact hj (Option.some.inj h').symm
          · rw [nl _ ht]; exact (hsj.cand hr).2.2.1
        · intro hr
          have := (hsj.lead hr).1
          apply nL
          intro ht; rw [ht, h0] at this; cases this
    · intro m hm; exact MI_ext x (h.core.mi m hm)
    · intro j hj1 hj2
      by_cases hj : j = i
      · subst hj; exact ⟨el, eE⟩
      · simp only [set_ne _ _ hj] at hj2; exact absurd hj2 hj1

theorem step_persistVote {g : Ghost} {s : State} (h : Inv g s) (i : Server) :
    ∃ g', Inv g' (step s (.persistVote i)) := by
  have hsi := h.core.si i
  have gw := h.core.gw
  unfold step
  simp only [protocolStep]
  split
  case h_2 => rw [record_self]; exact ⟨g, h⟩
  case h_1 b hb =>
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hsi.pend b hb
    have hV := p3 b.term (Nat.le_refl _)
    have hcl : ∀ T' c', g.V T' c' = some c' → g.CL T' c' = g.CL T' c' := fun _ _ _ => rfl
    have x := cast_Ext (c := b.candidate) (l := s.log i) hV hcl
    have gw' := cast_GW (l := s.log i) gw hV hcl (gw.cand _ _ p5).1 hsi.wf p6 (Or.inr p5) p7
    generalize hg : castVote g b.term i b.candidate (s.log i) g.CL = g' at x gw'
    have eV : g'.V b.term i = some b.candidate := by rw [← hg]; exact upd2_eq _ _ _ _
    have nV : ∀ T j, ¬ (T = b.term ∧ j = i) → g'.V T j = g.V T j := by
      intro T j hj; rw [← hg]; exact upd2_ne _ _ hj
    have eA : g'.A = g.A := by rw [← hg]; rfl
    have el : g'.ldr = g.ldr := by rw [← hg]; rfl
    have eL : g'.L = g.L := by rw [← hg]; rfl
    clear hg
    refine ⟨g', inv_one i h x gw' ?_ ?_ rfl rfl rfl ?_ (Nat.le_refl _) (fun _ _ => rfl) rfl id
      (fun _ _ => rfl)⟩
    · constructor
      · exact hsi.saved
      · exact hsi.lci
      · exact hsi.lc
      · exact hsi.prev_le
      · exact hsi.cci_le
      · exact WF_ext x hsi.wf
      · exact hsi.log_term
      · intro T hT
        have hT2 : s.term i < T := hT
        rw [nV T i (by omega)]; exact hsi.vote_fut T hT
      · intro c hc
        have hc2 : g'.V (s.term i) i = some c := hc
        simp only [set_eq]
        by_cases ht : s.term i = b.term
        · rw [ht, eV] at hc2; cases hc2
          exact ⟨p4 ht.symm, ht.symm, rfl⟩
        · rw [nV _ i (by simp [ht]), p3 _ p2] at hc2; cases hc2
      · intro b' hb'
        simp only [set_eq] at hb'; cases hb'
      · intro hr
        have hr2 : s.role i = .candidate := hr
        rw [p1] at hr2; cases hr2
      · intro hr
        have hr2 : s.role i = .leader := hr
        rw [p1] at hr2; cases hr2
      · rw [eA]; exact hsi.ack_fut
      · exact AckOK_ext gw x (fun T _ => by rw [eA]) hsi.ack_log
      · exact hsi.commit_le
      · exact Com_ext x hsi.com
    · intro j hj
      refine SI_frame gw x (h.core.si j) ?_ (fun T => nV T j (by simp [hj])) (fun T => by rw [eA])
        (fun hr => by rw [el]; exact ((h.core.si j).cand hr).2.2.1) (fun _ => by rw [eL])
      constructor <;> simp [set, hj]
    · intro m hm
      rcases add_pos hm with rfl | hm
      · intro _; exact eV
      · exact MI_ext x (h.core.mi m hm)

/-! ## Leases, disks, crashes and commits -/

theorem step_checkLease {g : Ghost} {s : State} (h : Inv g s) (i : Server) :
    ∃ g', Inv g' (step s (.checkLease i)) := by
  have hsi := h.core.si i
  unfold step
  simp only [protocolStep]
  split
  case isFalse => rw [record_self]; exact ⟨g, h⟩
  case isTrue hen =>
    refine ⟨g, ?_⟩
    split
    · refine inv_same h (fun j => ?_) rfl rfl h.core.mi
      constructor <;> rfl
    · refine inv_one i h (Ext_refl g) h.core.gw ?_ ?_ rfl rfl rfl h.core.mi (Nat.le_refl _)
        (fun _ _ => rfl) rfl ?_ ?_
      · refine SI_down hsi rfl (Nat.le_refl _) hsi.saved (fun _ => rfl) ?_ rfl rfl rfl rfl rfl rfl
          rfl rfl
        simp only [set_eq]
      · intro j hj
        refine SI_same h.core.gw (h.core.si j) ?_
        constructor <;> simp [set, hj]
      · intro _; simp only [set_eq]; simp
      · intro j hj; simp only [set_ne _ _ hj]

theorem step_diskBlock {g : Ghost} {s : State} (h : Inv g s) (i : Server) :
    ∃ g', Inv g' (step s (.diskBlock i)) := by
  refine ⟨g, inv_same h (fun j => ?_) rfl rfl h.core.mi⟩
  constructor <;> rfl

theorem step_diskUnblock {g : Ghost} {s : State} (h : Inv g s) (i : Server) :
    ∃ g', Inv g' (step s (.diskUnblock i)) := by
  refine ⟨g, inv_same h (fun j => ?_) rfl rfl h.core.mi⟩
  constructor <;> rfl

theorem step_crash {g : Ghost} {s : State} (h : Inv g s) (i : Server) :
    ∃ g', Inv g' (step s (.crash i)) := by
  have hsi := h.core.si i
  have hsv := hsi.saved
  unfold step
  simp only [protocolStep]
  refine ⟨g, inv_one i h (Ext_refl g) h.core.gw ?_ ?_ rfl rfl rfl h.core.mi ?_ ?_ rfl ?_ ?_⟩
  · constructor
    · simp only [set_eq]
    · simp only [set_eq]
    · simp only [set_eq]; rfl
    · simp only [set_eq]; exact Nat.le_refl _
    · simp only [set_eq]; exact pci_le _
    · exact hsi.wf
    · simp only [set_eq, hsv]; exact hsi.log_term
    · simp only [set_eq, hsv]; exact hsi.vote_fut
    · simp only [set_eq, hsv]
      intro c hc
      obtain ⟨_, h2, h3⟩ := hsi.vote_now c hc
      exact ⟨by rw [if_pos h2]; exact h3, h2, h3⟩
    · intro b hb
      simp only [set_eq] at hb; cases hb
    · intro hr; simp only [set_eq] at hr; cases hr
    · intro hr; simp only [set_eq] at hr; cases hr
    · simp only [set_eq, hsv]; exact hsi.ack_fut
    · simp only [set_eq, hsv]; exact hsi.ack_log
    · simp only [set_eq]; exact Nat.zero_le _
    · simp only [set_eq]; left; simp
  · intro j hj
    refine SI_same h.core.gw (h.core.si j) ?_
    constructor <;> simp [set, hj]
  · simp only [set_eq, hsv]; exact Nat.le_refl _
  · intro j hj; simp only [set_ne _ _ hj]
  · intro _; simp only [set_eq]; simp
  · intro j hj; simp only [set_ne _ _ hj]

theorem agreed_spec (s : State) (i : Server) (b : Nat) : agreed s i b = 0 ∨
    (s.commit i < agreed s i b ∧ agreed s i b ≤ b ∧ termAt (s.log i) (agreed s i b) = s.term i ∧
      quorum (s.latestConfig i) (fun j => j == i || decide (agreed s i b ≤ s.matched i j)) =
        true) := by
  induction b with
  | zero => left; rfl
  | succ k ih =>
    unfold agreed
    split
    · next hc => right; exact ⟨hc.1, Nat.le_refl _, hc.2.1, hc.2.2⟩
    · rcases ih with ih | ⟨a1, a2, a3⟩
      · exact Or.inl ih
      · exact Or.inr ⟨a1, by omega, a3⟩

theorem step_advanceCommit {g : Ghost} {s : State} (h : Inv g s) (i : Server) :
    ∃ g', Inv g' (step s (.advanceCommit i)) := by
  have hsi := h.core.si i
  have gw := h.core.gw
  unfold step
  simp only [protocolStep]
  have hag := agreed_spec s i (s.log i).length
  generalize agreed s i (s.log i).length = k at hag
  split
  case isFalse => rw [record_self]; exact ⟨g, h⟩
  case isTrue hen =>
    obtain ⟨hr, hk⟩ := hen
    rcases hag with hag | ⟨k1, k2, k3, k4⟩
    · omega
    obtain ⟨l1, l2, l3, l4, l5⟩ := hsi.lead hr
    have hT : g.ldr (s.term i) ≠ none := by rw [l1]; simp
    have x : Ext g (ack g (s.term i) i (g.L (s.term i)).length) := ack_Ext
    have gw' := ack_GW (j := i) gw hT (Nat.le_refl _) (fun T hT => hsi.vote_fut T hT)
    generalize hg : ack g (s.term i) i (g.L (s.term i)).length = g' at x gw'
    have eA : g'.A (s.term i) i = max (g.A (s.term i) i) (g.L (s.term i)).length := by
      rw [← hg]; exact upd2_eq _ _ _ _
    have nA : ∀ T j, ¬ (T = s.term i ∧ j = i) → g'.A T j = g.A T j := by
      intro T j hj; rw [← hg]; exact upd2_ne _ _ hj
    have eV : g'.V = g.V := by rw [← hg]; rfl
    have el : g'.ldr = g.ldr := by rw [← hg]; rfl
    have eL : g'.L = g.L := by rw [← hg]; rfl
    have eE : g'.E = g.E := by rw [← hg]; rfl
    have eC : g'.CL = g.CL := by rw [← hg]; rfl
    clear hg
    have hE : (g.E (s.term i)).length < k := by
      apply Nat.lt_of_not_le
      intro hle
      have h1 := E_term gw hT k
      rw [termAt_pre (gw.E_L _ hT) hle, l2, k3] at h1
      omega
    have hrc : RC s.n g' (s.term i) k (g.L (s.term i)).length := by
      refine ⟨by rw [el]; exact hT, by rw [eE]; exact hE, by rw [l2]; exact k2,
        by rw [eL]; exact Nat.le_refl _, ?_⟩
      rw [eL, List.take_length, l2, ← hsi.lc]
      refine quorum_mono ?_ k4
      intro j hj
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hj ⊢
      by_cases hji : j = i
      · subst hji; rw [eA, l2]; omega
      · rcases hj with hj | hj
        · exact absurd hj hji
        · exact Nat.le_trans (Nat.le_trans hj (l3 j)) (x.A _ _)
    have hri : ∀ (c : Prop) [Decidable c],
        (if c then s.role else set s.role i .follower) i ≠ .candidate := by
      intro c _
      split
      · rw [hr]; simp
      · rw [set_eq]; simp
    have hrj : ∀ (c : Prop) [Decidable c] (j : Server), j ≠ i →
        (if c then s.role else set s.role i .follower) j = s.role j := by
      intro c _ j hj
      split
      · rfl
      · rw [set_ne _ _ hj]
    refine ⟨g', inv_one i h x gw' ?_ ?_ rfl rfl rfl
      (fun m hm => MI_ext x (h.core.mi m hm)) (Nat.le_refl _) (fun _ _ => rfl) rfl
      (fun hn => absurd hr hn) ?_⟩
    · constructor
      · exact hsi.saved
      · exact hsi.lci
      · exact hsi.lc
      · simp only [set_eq]
        split
        · rw [hsi.lci]; exact pci_le _
        · exact hsi.prev_le
      · simp only [set_eq]
        split
        · rw [hsi.lci]; exact Nat.le_refl _
        · exact hsi.cci_le
      · exact WF_ext x hsi.wf
      · exact hsi.log_term
      · rw [eV]; exact hsi.vote_fut
      · rw [eV]; exact hsi.vote_now
      · intro b hb
        have := (hsi.pend b hb).1
        rw [hr] at this; cases this
      · intro hr'
        exact absurd hr' (hri _)
      · intro _
        refine ⟨by rw [el]; exact l1, by rw [eL]; exact l2,
          fun j => Nat.le_trans (l3 j) (x.A _ _), l4, ?_⟩
        simp only [set_eq, eE]
        split
        · left; assumption
        · rcases l5 with l5 | l5
          · left; omega
          · right; exact l5
      · intro T hT'
        have hT2 : s.term i < T := hT'
        rw [nA T i (by omega)]; exact hsi.ack_fut T hT'
      · intro T k' h1 h2 h3
        by_cases ht : T = s.term i
        · left
          rw [ht, eL, l2]; exact List.take_prefix _ _
        · rw [nA T i (by simp [ht])] at h3
          rw [el] at h1
          rw [eL, el, eE]
          exact hsi.ack_log T k' h1 h2 h3
      · simp only [set_eq]; exact k2
      · simp only [set_eq]
        refine Or.inr ⟨s.term i, k, _, Nat.le_refl _, hrc, ?_⟩
        rw [eL, l2]; exact List.prefix_rfl
    · intro j hj
      refine SI_frame gw x (h.core.si j) ?_ (fun T => by rw [eV]) (fun T => nA T j (by simp [hj]))
        (fun hr => by rw [el]; exact ((h.core.si j).cand hr).2.2.1) (fun _ => by rw [eL])
      constructor <;> first | rfl | exact set_ne _ _ hj | exact hrj _ j hj
    · intro j hj; exact hrj _ j hj

/-! ## New entries and replication -/

/-- The leader `i` appends `e`. -/
theorem SI_append {g : Ghost} {s t : State} {i : Server} {e : Entry} (gw : GW s.n g) (h : SI g s i)
    (hr : s.role i = .leader) (gw' : GW s.n (append g (s.term i) e))
    (n : t.n = s.n) (term : t.term i = s.term i) (vote : t.vote i = s.vote i)
    (role : t.role i = s.role i) (log : t.log i = s.log i ++ [e]) (commit : t.commit i = s.commit i)
    (savedTerm : t.savedTerm i = s.savedTerm i) (savedVoteTerm : t.savedVoteTerm i = s.savedVoteTerm i)
    (savedVote : t.savedVote i = s.savedVote i) (pendingVote : t.pendingVote i = s.pendingVote i)
    (next : t.next i = s.next i) (cci : t.committedConfigIndex i = s.committedConfigIndex i)
    (lci : t.latestConfigIndex i = lastConfigIndex (s.log i ++ [e]))
    (lc : t.latestConfig i = cfg s.n (s.log i ++ [e]))
    (prev_le : previousConfigIndex (s.log i ++ [e]) ≤ s.committedConfigIndex i)
    (matched : ∀ j, t.matched i j ≤ s.matched i j) : SI (append g (s.term i) e) t i := by
  have x : Ext g (append g (s.term i) e) := append_Ext
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.lead hr
  have hT : g.ldr (s.term i) ≠ none := by rw [l1]; simp
  have eL : (append g (s.term i) e).L (s.term i) = s.log i ++ [e] := by
    rw [← l2]; exact upd_eq _ _ _
  have hp : s.log i <+: s.log i ++ [e] := List.prefix_append _ _
  constructor
  · rw [savedTerm, term]; exact h.saved
  · rw [lci, log]
  · rw [lc, log, n]
  · rw [log, cci]; exact prev_le
  · rw [log, cci]; exact Nat.le_trans h.cci_le (lci_mono hp)
  · rw [log, ← eL]; exact WF_L gw' hT
  · rw [log, ← eL, term]; exact L_term_le gw' hT
  · rw [term]; exact h.vote_fut
  · rw [term, vote, savedVoteTerm, savedVote]; exact h.vote_now
  · intro b hb
    rw [pendingVote] at hb
    have := (h.pend b hb).1
    rw [hr] at this; cases this
  · intro hr'; rw [role, hr] at hr'; cases hr'
  · intro _
    rw [term, log, cci, commit, next]
    refine ⟨l1, eL, fun j => Nat.le_trans (matched j) (l3 j), fun j => ?_, l5⟩
    have := l4 j
    simp; omega
  · rw [term]; exact h.ack_fut
  · rw [log, term]
    exact AckOK_log (AckOK_ext gw x (fun _ _ => rfl) h.ack_log) hp
  · rw [commit, log]; have := h.commit_le; simp; omega
  · rw [n, term, log, commit, List.take_append_of_le_length h.commit_le]; exact Com_ext x h.com

/-- What follows for the whole state when the leader `i` appends `e`. -/
theorem inv_append {g : Ghost} {s t : State} {i : Server} {e : Entry} (h : Inv g s)
    (hr : s.role i = .leader) (gw' : GW s.n (append g (s.term i) e))
    (hi : SI (append g (s.term i) e) t i) (hj : ∀ j, j ≠ i → Same s t j)
    (hn : t.n = s.n) (hc : t.committed = s.committed) (he : t.elected = s.elected)
    (hm : t.messages = s.messages) (ht : t.term = s.term) (hro : t.role = s.role)
    (hl : s.log i <+: t.log i) : Inv (append g (s.term i) e) (record s t) := by
  have x : Ext g (append g (s.term i) e) := append_Ext
  have l1 := ((h.core.si i).lead hr).1
  refine inv_record h x ⟨by rw [hn]; exact gw', by rw [hn]; exact h.core.npos, ?_, ?_⟩ hn hc he
    (fun _ => by rw [ht]; exact Nat.le_refl _) ?_ ?_
  · intro j
    by_cases hji : j = i
    · subst hji; exact hi
    · have hsj := h.core.si j
      refine SI_frame h.core.gw x hsj (hj j hji) (fun _ => rfl) (fun _ => rfl)
        (fun hr => (hsj.cand hr).2.2.1) ?_
      intro hrj
      have h1 := (hsj.lead hrj).1
      apply upd_ne
      intro h2
      rw [h2, l1] at h1
      exact hji (Option.some.inj h1).symm
  · intro m; rw [hm, hn]; intro hp; exact MI_ext x (h.core.mi m hp)
  · intro j p T _ _ hp
    by_cases hji : j = i
    · subst hji; exact hp.trans hl
    · rw [(hj j hji).log]; exact hp
  · intro j h1 h2; rw [hro] at h2; exact absurd h2 h1

theorem step_clientRequest {g : Ghost} {s : State} (h : Inv g s) (i : Server) (v : Nat) :
    ∃ g', Inv g' (step s (.clientRequest i v)) := by
  have hsi := h.core.si i
  have gw := h.core.gw
  unfold step
  simp only [protocolStep]
  split
  case isFalse => rw [record_self]; exact ⟨g, h⟩
  case isTrue hen =>
    have hr := hen.1
    obtain ⟨l1, l2, _⟩ := hsi.lead hr
    have hT : g.ldr (s.term i) ≠ none := by rw [l1]; simp
    have gw' := append_GW (e := ⟨s.term i, .value v⟩) gw hT rfl (by intro w hw; cases hw)
    refine ⟨append g (s.term i) ⟨s.term i, .value v⟩, inv_append h hr gw' ?_ ?_ rfl rfl rfl rfl rfl
      rfl ?_⟩
    · apply SI_append gw hsi hr gw' <;> try rfl
      · simp only [set_eq]
      · rw [lci_snoc_value]; exact hsi.lci
      · rw [cfg_snoc_value]; exact hsi.lc
      · rw [pci_snoc_value]; exact hsi.prev_le
      · intro j; exact Nat.le_refl _
    · intro j hj
      constructor <;> first | rfl | exact set_ne _ _ hj
    · simp only [set_eq]; exact List.prefix_append _ _

theorem step_changeConfig {g : Ghost} {s : State} (h : Inv g s) (i j : Server) :
    ∃ g', Inv g' (step s (.changeConfig i j)) := by
  have hsi := h.core.si i
  have gw := h.core.gw
  unfold step
  simp only [protocolStep]
  split
  case isFalse => rw [record_self]; exact ⟨g, h⟩
  case isTrue hen =>
    obtain ⟨hr, _, h2, h3, h4, _⟩ := hen
    obtain ⟨l1, l2, _, _, l5⟩ := hsi.lead hr
    have hT : g.ldr (s.term i) ≠ none := by rw [l1]; simp
    have hE : (g.E (s.term i)).length < s.commit i := by
      apply Nat.lt_of_not_le
      intro hle
      have h1 := E_term gw hT (s.commit i)
      rw [termAt_pre (gw.E_L _ hT) hle, l2, h4] at h1
      omega
    have hcl := hsi.commit_le
    have hrc : ∃ k m, RC s.n g (s.term i) k m ∧ s.commit i ≤ k := by
      rcases hsi.com with hc | ⟨t, k, m, c1, c2, c3⟩
      · have := congrArg List.length hc
        rw [List.length_take, List.length_nil] at this
        omega
      · have hlen := c3.length_le
        rw [List.length_take, List.length_take] at hlen
        have hck : s.commit i ≤ k := by omega
        have ht : termAt (g.L t) (s.commit i) = s.term i := by
          rw [← h4, ← termAt_take (l := s.log i) (Nat.le_refl (s.commit i)),
            termAt_pre c3 (by rw [List.length_take]; omega), termAt_take hck]
        have := L_term_le gw c2.1 (s.commit i)
        have hte : t = s.term i := by omega
        subst hte
        exact ⟨k, m, c2, hck⟩
    obtain ⟨k, m, r1, r2⟩ := hrc
    have gw' := append_GW (e := ⟨s.term i, .config (toggled s.n (s.latestConfig i) j)⟩) gw hT rfl
      (by
        intro w hw
        have hw2 : toggled s.n (s.latestConfig i) j = w := by simpa using hw
        subst hw2
        refine ⟨⟨k, m, r1, ?_⟩, j, by rw [hsi.lc, l2]⟩
        intro y y1 y2
        rw [l2]
        cases hy : configOf (s.log i) y with
        | none => rfl
        | some w =>
          exfalso
          have := lci_max (l := s.log i) (d := y) (by rw [hy]; simp)
          have h5 := hsi.lci
          omega)
    refine ⟨append g (s.term i) ⟨s.term i, .config (toggled s.n (s.latestConfig i) j)⟩,
      inv_append h hr gw' ?_ ?_ rfl rfl rfl rfl rfl rfl ?_⟩
    · apply SI_append gw hsi hr gw' <;> try rfl
      · simp only [set_eq]
      · rw [lci_snoc_config]; simp only [set_eq]
      · rw [cfg_snoc_config]; simp only [set_eq]
      · rw [pci_snoc_config, ← hsi.lci, h2]; exact Nat.le_refl _
      · intro k; simp only [set_eq]; split <;> omega
    · intro k hk
      constructor <;> first | rfl | exact set_ne _ _ hk
    · simp only [set_eq]; exact List.prefix_append _ _

theorem step_replicate {g : Ghost} {s : State} (h : Inv g s) (i j : Server) :
    ∃ g', Inv g' (step s (.replicate i j)) := by
  have hsi := h.core.si i
  unfold step
  simp only [protocolStep]
  split
  case isFalse => rw [record_self]; exact ⟨g, h⟩
  case isTrue hen =>
    obtain ⟨l1, l2, _, l4, _⟩ := hsi.lead hen.1
    refine ⟨g, inv_same h (fun j => by constructor <;> rfl) rfl rfl ?_⟩
    intro m hm
    rcases add_pos hm with rfl | hm
    · have h1 := l4 j
      have h2 : s.next i j - 1 + ((s.log i).drop (s.next i j - 1)).length = (s.log i).length := by
        rw [List.length_drop]; omega
      show g.ldr (s.term i) ≠ none ∧ _
      refine ⟨by rw [l1]; simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [l2, h2]; exact Nat.le_refl _
      · rw [l2, h2, List.take_length]
      · intro _; rw [l2]
      · rw [h2]; exact hsi.commit_le
      · rw [l2]; exact hsi.com
      · intro hk; cases hk
    · exact h.core.mi m hm

theorem step_heartbeat {g : Ghost} {s : State} (h : Inv g s) (i j : Server) :
    ∃ g', Inv g' (step s (.heartbeat i j)) := by
  have hsi := h.core.si i
  unfold step
  simp only [protocolStep]
  split
  case isFalse => rw [record_self]; exact ⟨g, h⟩
  case isTrue hen =>
    obtain ⟨l1, _⟩ := hsi.lead hen.1
    refine ⟨g, inv_same h (fun j => by constructor <;> rfl) rfl rfl ?_⟩
    intro m hm
    rcases add_pos hm with rfl | hm
    · show g.ldr (s.term i) ≠ none ∧ _
      refine ⟨by rw [l1]; simp, by simp, by simp, ?_, by simp, ?_, ?_⟩
      · intro h0; omega
      · left; simp
      · intro _; exact ⟨rfl, rfl, rfl⟩
    · exact h.core.mi m hm

/-! ## Vote messages -/

theorem raise_pos {s : State} {i : Server} {T : Nat} (h : s.term i < T) : raiseTerm s i T =
    { s with term := set s.term i T, vote := set s.vote i none, savedTerm := set s.savedTerm i T } := by
  unfold raiseTerm; rw [if_pos h]

theorem raise_neg {s : State} {i : Server} {T : Nat} (h : ¬ s.term i < T) : raiseTerm s i T = s := by
  unfold raiseTerm; rw [if_neg h]

theorem step_lose {g : Ghost} {s : State} (h : Inv g s) (m : Message) :
    ∃ g', Inv g' (step s (.lose m)) := by
  refine ⟨g, inv_same h (fun j => by constructor <;> rfl) rfl rfl ?_⟩
  intro m' hm; exact h.core.mi m' (remove_pos hm)

theorem step_refuse {g : Ghost} {s : State} (h : Inv g s) (m : Message) :
    ∃ g', Inv g' (step s (.refuseVote m)) := by
  unfold step
  simp only [protocolStep]
  split
  case isFalse => rw [record_self]; exact ⟨g, h⟩
  case isTrue _ =>
    refine ⟨g, ?_⟩
    unfold refuse
    split
    · split
      · refine inv_same h (fun j => by constructor <;> rfl) rfl rfl ?_
        intro m' hm
        rcases reply_pos hm with rfl | hm
        · intro hf; cases hf
        · exact h.core.mi m' hm
      · rw [record_self]; exact h
    · rw [record_self]; exact h

theorem receive_voteRequest {g : Ghost} {s : State} (h : Inv g s) (src i : Server) (T lt li : Nat)
    (hm0 : MI s.n g ⟨src, i, T, .voteRequest lt li⟩) :
    ∃ g', Inv g' (record s (receiveVoteRequest s ⟨src, i, T, .voteRequest lt li⟩ i lt li)) := by
  have hsi := h.core.si i
  have gw := h.core.gw
  obtain ⟨m1, m2, m3⟩ := hm0
  simp only at m1 m2 m3
  have hupd : upToDate s i lt li = true → Upd (s.log i) (g.CL T src) := by
    intro hu
    unfold upToDate at hu
    rw [m2, m3] at hu
    simpa [Upd] using hu
  unfold receiveVoteRequest
  split
  case isFalse => rw [record_self]; exact ⟨g, h⟩
  case isTrue hen =>
    obtain ⟨hp, _⟩ := hen
    split
    · next hc =>
      obtain ⟨c1, c2⟩ := hc
      simp only at c1
      refine ⟨g, inv_one i h (Ext_refl g) gw ?_ ?_ rfl rfl rfl
        (fun m hm => h.core.mi m (remove_pos hm)) ?_ ?_ rfl ?_ ?_⟩
      · have later : AckOK g i (s.log i) T T := AckOK_weak
          (AckOK_later (a' := T) hsi.ack_log (by omega) (fun T hT => hsi.ack_fut T (by omega)))
          (Nat.le_refl _) (Nat.le_refl _)
        constructor
        · simp only [set_eq]
        · exact hsi.lci
        · exact hsi.lc
        · exact hsi.prev_le
        · exact hsi.cci_le
        · exact hsi.wf
        · intro d; simp only [set_eq]; have := hsi.log_term d; omega
        · intro T' hT'
          simp only [set_eq] at hT'
          exact hsi.vote_fut T' (by omega)
        · intro c hc
          simp only [set_eq] at hc
          rw [hsi.vote_fut T c1] at hc; cases hc
        · intro b hb
          simp only [set_eq] at hb
          cases hb
          simp only [set_eq]
          refine ⟨trivial, Nat.le_refl _, fun T' hT' => hsi.vote_fut T' ?_, fun _ => trivial, m1,
            hupd c2, AckOK_weak later (Nat.le_refl _) (by omega)⟩
          have hT2 : T ≤ T' := hT'
          omega
        · intro hr; simp only [set_eq] at hr; cases hr
        · intro hr; simp only [set_eq] at hr; cases hr
        · intro T' hT'
          simp only [set_eq] at hT'
          exact hsi.ack_fut T' (by omega)
        · simp only [set_eq]
          exact AckOK_later later (by omega) (fun T' hT' => hsi.ack_fut T' (by omega))
        · exact hsi.commit_le
        · simp only [set_eq]; exact Com_le hsi.com (by omega)
      · intro j hj
        refine SI_same gw (h.core.si j) ?_
        constructor <;> first | rfl | exact set_ne _ _ hj
      · simp only [set_eq]; omega
      · intro j hj; exact set_ne _ _ hj
      · intro _; simp only [set_eq]; simp
      · intro j hj; exact set_ne _ _ hj
    · split
      · next hc =>
        obtain ⟨c1, c2, c3⟩ := hc
        simp only at c1 c3
        subst c1
        have hex : ∃ g', Ext g g' ∧ GW s.n g' ∧ g'.V (s.term i) i = some src ∧
            (∀ T j, ¬ (T = s.term i ∧ j = i) → g'.V T j = g.V T j) ∧ g'.A = g.A ∧ g'.ldr = g.ldr ∧
            g'.L = g.L := by
          cases hv : g.V (s.term i) i with
          | none =>
            have hcl : ∀ T' c', g.V T' c' = some c' → g.CL T' c' = g.CL T' c' := fun _ _ _ => rfl
            exact ⟨castVote g (s.term i) i src (s.log i) g.CL, cast_Ext hv hcl,
              cast_GW gw hv hcl (gw.cand _ _ m1).1 hsi.wf (hupd c2) (Or.inr m1)
                (AckOK_weak hsi.ack_log (by omega) (Nat.le_refl _)),
              upd2_eq _ _ _ _, fun T j hj => upd2_ne _ _ hj, rfl, rfl, rfl⟩
          | some c =>
            have hvc := (hsi.vote_now c hv).1
            have : c = src := by
              rcases c3 with c3 | c3
              · rw [hvc] at c3; cases c3
              · rw [hvc] at c3; exact Option.some.inj c3
            subst this
            exact ⟨g, Ext_refl g, gw, hv, fun _ _ _ => rfl, rfl, rfl, rfl⟩
        obtain ⟨g', x, gw', eV, nV, eA, el, eL⟩ := hex
        refine ⟨g', inv_one i h x gw' ?_ ?_ rfl rfl rfl ?_ (Nat.le_refl _) (fun _ _ => rfl) rfl id
          (fun _ _ => rfl)⟩
        · constructor
          · exact hsi.saved
          · exact hsi.lci
          · exact hsi.lc
          · exact hsi.prev_le
          · exact hsi.cci_le
          · exact WF_ext x hsi.wf
          · exact hsi.log_term
          · intro T' hT'
            have hT2 : s.term i < T' := hT'
            rw [nV T' i (by omega)]; exact hsi.vote_fut T' hT'
          · intro c hc
            have hc2 : g'.V (s.term i) i = some c := hc
            rw [eV] at hc2; cases hc2
            exact ⟨set_eq _ _ _, set_eq _ _ _, set_eq _ _ _⟩
          · intro b hb
            have hb2 : s.pendingVote i = some b := hb
            rw [hp] at hb2; cases hb2
          · intro hr
            obtain ⟨a1, a2, a3, a4⟩ := hsi.cand hr
            exact ⟨x.V _ _ _ a1, (x.CL _ _ a1).trans a2, by rw [el]; exact a3,
              fun j hj => x.V _ _ _ (a4 j hj)⟩
          · intro hr
            obtain ⟨a1, a2, a3, a4, a5⟩ := hsi.lead hr
            exact ⟨x.ldr _ _ a1, by rw [eL]; exact a2, by rw [eA]; exact a3, a4,
              by rw [x.E _ (by show g.ldr (s.term i) ≠ none; rw [a1]; simp)]; exact a5⟩
          · rw [eA]; exact hsi.ack_fut
          · exact AckOK_ext gw x (fun T _ => by rw [eA]) hsi.ack_log
          · exact hsi.commit_le
          · exact Com_ext x hsi.com
        · intro j hj
          refine SI_frame gw x (h.core.si j) ?_ (fun T => nV T j (by simp [hj]))
            (fun T => by rw [eA]) (fun hr => by rw [el]; exact ((h.core.si j).cand hr).2.2.1)
            (fun _ => by rw [eL])
          constructor <;> first | rfl | exact set_ne _ _ hj
        · intro m hm
          rcases reply_pos hm with rfl | hm
          · intro _; exact eV
          · exact MI_ext x (h.core.mi m hm)
      · refine ⟨g, ?_⟩
        by_cases hT : s.term i < T
        · simp only [raise_pos hT, if_pos hT]
          refine inv_one i h (Ext_refl g) gw ?_ ?_ rfl rfl rfl ?_ ?_ ?_ rfl ?_ ?_
          · refine SI_down hsi rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl rfl rfl
            · show _ ≤ set s.term i T i; rw [set_eq]; omega
            · show set s.savedTerm i T i = set s.term i T i; rw [set_eq, set_eq]
            · show set s.term i T i = _ → _; rw [set_eq]; intro h; omega
            · exact set_eq _ _ _
          · intro j hj
            refine SI_same gw (h.core.si j) ?_
            constructor <;> first | rfl | exact set_ne _ _ hj
          · intro m hm
            rcases reply_pos hm with rfl | hm
            · intro hf; cases hf
            · exact h.core.mi m hm
          · show _ ≤ set s.term i T i; rw [set_eq]; omega
          · intro j hj; exact set_ne _ _ hj
          · intro _; show set s.role i .follower i ≠ _; rw [set_eq]; simp
          · intro j hj; exact set_ne _ _ hj
        · simp only [raise_neg hT, if_neg hT]
          refine inv_same h (fun j => by constructor <;> rfl) rfl rfl ?_
          intro m hm
          rcases reply_pos hm with rfl | hm
          · intro hf; cases hf
          · exact h.core.mi m hm

theorem receive_voteResponse {g : Ghost} {s : State} (h : Inv g s) (src i : Server) (T : Nat)
    (gr : Bool) (hm0 : MI s.n g ⟨src, i, T, .voteResponse gr⟩) :
    ∃ g', Inv g' (record s (receiveVoteResponse s ⟨src, i, T, .voteResponse gr⟩ i gr)) := by
  have hsi := h.core.si i
  have gw := h.core.gw
  have m1 : gr = true → g.V T src = some i := hm0
  refine ⟨g, ?_⟩
  unfold receiveVoteResponse
  split
  case isFalse => rw [record_self]; exact h
  case isTrue hr =>
    split
    · next hT =>
      simp only at hT
      simp only [raise_pos hT]
      refine inv_one i h (Ext_refl g) gw ?_ ?_ rfl rfl rfl
        (fun m hm => h.core.mi m (remove_pos hm)) ?_ ?_ rfl ?_ ?_
      · refine SI_down hsi rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl rfl rfl
        · show _ ≤ set s.term i T i; rw [set_eq]; omega
        · show set s.savedTerm i T i = set s.term i T i; rw [set_eq, set_eq]
        · show set s.term i T i = _ → _; rw [set_eq]; intro h; omega
        · exact set_eq _ _ _
      · intro j hj
        refine SI_same gw (h.core.si j) ?_
        constructor <;> first | rfl | exact set_ne _ _ hj
      · show _ ≤ set s.term i T i; rw [set_eq]; omega
      · intro j hj; exact set_ne _ _ hj
      · intro _; show set s.role i .follower i ≠ _; rw [set_eq]; simp
      · intro j hj; exact set_ne _ _ hj
    · refine inv_one i h (Ext_refl g) gw ?_ ?_ rfl rfl rfl
        (fun m hm => h.core.mi m (remove_pos hm)) (Nat.le_refl _) (fun _ _ => rfl) rfl id
        (fun _ _ => rfl)
      · refine ⟨hsi.saved, hsi.lci, hsi.lc, hsi.prev_le, hsi.cci_le, hsi.wf, hsi.log_term,
          hsi.vote_fut, hsi.vote_now, hsi.pend, ?_, hsi.lead, hsi.ack_fut, hsi.ack_log,
          hsi.commit_le, hsi.com⟩
        intro _
        obtain ⟨a1, a2, a3, a4⟩ := hsi.cand hr
        refine ⟨a1, a2, a3, ?_⟩
        intro j
        show (if T = s.term i ∧ gr = true then _ else s.granted) i j = true → _
        split
        · next hc =>
          rw [set_eq]
          intro hj
          simp only [Bool.or_eq_true, beq_iff_eq] at hj
          rcases hj with rfl | hj
          · rw [← hc.1]; exact m1 hc.2
          · exact a4 j hj
        · exact a4 j
      · intro j hj
        refine SI_same gw (h.core.si j) ?_
        constructor <;> try rfl
        show (if T = s.term i ∧ gr = true then _ else s.granted) j = _
        split
        · exact set_ne _ _ hj
        · rfl

/-! ## Append requests -/

/-- Merging a piece of a leader's log keeps the log, or cuts it to the piece's end. -/
theorem merge_spec {g : Ghost} {M : List Entry} (wM : WF g M) {l : List Entry} (wl : WF g l)
    (e : Nat) (he : e ≤ M.length) (ents : List Entry) (prev : Nat) (h1 : prev + ents.length = e)
    (h2 : ents = (M.take e).drop prev) (h3 : prev ≤ l.length) (h4 : l.take prev = M.take prev) :
    (merge l prev ents = l ∧ M.take e <+: l) ∨
    (merge l prev ents = M.take e ∧ ∀ p, p <+: l → p <+: M → p <+: M.take e) := by
  induction ents generalizing prev with
  | nil =>
    left
    simp only [List.length_nil] at h1
    have : prev = e := by omega
    subst this
    exact ⟨rfl, by rw [← h4]; exact List.take_prefix _ _⟩
  | cons x rest ih =>
    simp only [List.length_cons] at h1
    have hx : M[prev]? = some x := by
      have a := congrArg (fun z => z[0]?) h2
      simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero] at a
      rw [List.getElem?_take_of_lt (by omega)] at a
      exact a.symm
    have hrest : rest = (M.take e).drop (prev + 1) := by
      have a := congrArg List.tail h2
      rw [List.tail_drop] at a
      exact a
    have hMt : termAt M (prev + 1) = x.term := by
      simp [termAt, hx]
    unfold merge
    split
    · next hc =>
      have hm := WF_match wl wM (d := prev + 1) (by omega) (by omega) (by rw [hc.2, hMt])
      exact ih (prev + 1) (by omega) hrest (by omega) hm
    · next hc =>
      right
      constructor
      · rw [h4, h2]
        have : M.take prev = (M.take e).take prev := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [this, List.take_append_drop]
      · intro p p1 p2
        apply pre_take_of p2
        apply Nat.le_of_not_lt
        intro hp
        apply hc
        have hl := p1.length_le
        refine ⟨by omega, ?_⟩
        rw [← termAt_pre p1 (by omega), termAt_pre p2 (by omega)]
        exact hMt

theorem receive_appendRequest {g : Ghost} {s : State} (h : Inv g s) (src i : Server) (T : Nat)
    (kind : Kind) (prev prevT : Nat) (ents : List Entry) (com : Nat)
    (hm0 : MI s.n g ⟨src, i, T, .appendRequest kind prev prevT ents com⟩) :
    ∃ g', Inv g' (record s (receiveAppendRequest s
      ⟨src, i, T, .appendRequest kind prev prevT ents com⟩ i kind prev prevT ents com)) := by
  have hsi := h.core.si i
  have gw := h.core.gw
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hm0
  simp only at m1 m2 m3 m4 m5 m6
  unfold receiveAppendRequest
  simp only
  split
  case isFalse => rw [record_self]; exact ⟨g, h⟩
  case isTrue hen =>
    split
    · refine ⟨g, inv_same h (fun j => by constructor <;> rfl) rfl rfl ?_⟩
      intro m hm
      rcases reply_pos hm with rfl | hm
      · intro _ hf; cases hf
      · exact h.core.mi m hm
    · next hT =>
      have hT2 : s.term i ≤ T := by omega
      -- the state after `raiseTerm`, on the fields that it touches
      have r1 : (raiseTerm s i T).term = set s.term i T := by
        by_cases hlt : s.term i < T
        · rw [raise_pos hlt]
        · have : T = s.term i := by omega
          subst this; rw [raise_neg hlt]; funext j
          by_cases hj : j = i
          · subst hj; exact (set_eq _ _ _).symm
          · exact (set_ne _ _ hj).symm
      have r2 : (raiseTerm s i T).savedTerm = set s.savedTerm i T := by
        by_cases hlt : s.term i < T
        · rw [raise_pos hlt]
        · have : T = s.term i := by omega
          subst this; rw [raise_neg hlt]; funext j
          by_cases hj : j = i
          · subst hj; rw [set_eq]; exact hsi.saved
          · exact (set_ne _ _ hj).symm
      have r3 : ∀ j, j ≠ i → (raiseTerm s i T).vote j = s.vote j := by
        intro j hj
        by_cases hlt : s.term i < T
        · rw [raise_pos hlt]; exact set_ne _ _ hj
        · rw [raise_neg hlt]
      have r4 : T = s.term i → (raiseTerm s i T).vote i = s.vote i := by
        intro hTe; rw [raise_neg (by omega)]
      have r5 : (raiseTerm s i T).n = s.n ∧ (raiseTerm s i T).messages = s.messages ∧
          (raiseTerm s i T).next = s.next ∧ (raiseTerm s i T).matched = s.matched ∧
          (raiseTerm s i T).granted = s.granted ∧ (raiseTerm s i T).savedVoteTerm = s.savedVoteTerm ∧
          (raiseTerm s i T).savedVote = s.savedVote ∧ (raiseTerm s i T).pendingVote = s.pendingVote ∧
          (raiseTerm s i T).committed = s.committed ∧ (raiseTerm s i T).elected = s.elected ∧
          (raiseTerm s i T).log = s.log ∧ (raiseTerm s i T).commit = s.commit ∧
          (raiseTerm s i T).latestConfig = s.latestConfig ∧
          (raiseTerm s i T).latestConfigIndex = s.latestConfigIndex ∧
          (raiseTerm s i T).committedConfigIndex = s.committedConfigIndex := by
        by_cases hlt : s.term i < T
        · rw [raise_pos hlt]; simp
        · rw [raise_neg hlt]; simp
      obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩ := r5
      generalize raiseTerm s i T = u at *
      split
      · next hok =>
        -- the log matches: merge it
        have wM := WF_L gw m1
        have hprev : prev ≤ (s.log i).length ∧ (s.log i).take prev = (g.L T).take prev := by
          by_cases h0 : prev = 0
          · subst h0; exact ⟨Nat.zero_le _, by simp⟩
          · rcases hok with hok | ⟨k1, k2⟩
            · exact absurd hok h0
            · refine ⟨k1, WF_match hsi.wf wM k1 (by omega) ?_⟩
              rw [k2]; exact m4 (by omega)
        have hmerge := merge_spec wM hsi.wf (prev + ents.length) m2 ents prev rfl m3 hprev.1 hprev.2
        have hhb : kind = .heartbeat → merge (s.log i) prev ents = s.log i := by
          intro hk; obtain ⟨_, b, _⟩ := m7 hk; rw [b]; rfl
        generalize merge (s.log i) prev ents = l' at hmerge hhb ⊢
        -- facts on the new log
        have f1 : ∀ p, p <+: s.log i → p <+: g.L T → p <+: l' := by
          intro p p1 p2
          rcases hmerge with ⟨a, _⟩ | ⟨a, b⟩
          · rw [a]; exact p1
          · rw [a]; exact b p p1 p2
        have f2 : (g.L T).take (prev + ents.length) <+: l' := by
          rcases hmerge with ⟨a, b⟩ | ⟨a, _⟩
          · rw [a]; exact b
          · rw [a]; exact List.prefix_rfl
        have f3 : WF g l' := by
          rcases hmerge with ⟨a, _⟩ | ⟨a, _⟩
          · rw [a]; exact hsi.wf
          · rw [a]; exact WF_take wM _
        have f4 : ∀ d, termAt l' d ≤ T := by
          intro d
          rcases hmerge with ⟨a, _⟩ | ⟨a, _⟩
          · rw [a]; exact Nat.le_trans (hsi.log_term d) hT2
          · rw [a]
            by_cases hd : d ≤ prev + ents.length
            · rw [termAt_take hd]; exact L_term_le gw m1 d
            · rw [termAt_gt (by have := List.length_take_le (prev + ents.length) (g.L T); omega)]
              omega
        have f5 : ∀ p T0, Com s.n g T0 p → T0 ≤ s.term i → p <+: s.log i → p <+: l' := by
          intro p T0 c1 c2 c3
          exact f1 p c3 (Com_leader gw c1 (Nat.le_trans c2 hT2) m1)
        have f6 : (s.log i).take (s.commit i) <+: l' :=
          f5 _ _ hsi.com (Nat.le_refl _) (List.take_prefix _ _)
        have f7 : s.commit i ≤ l'.length := by
          have := f6.length_le
          rw [List.length_take] at this
          have := hsi.commit_le
          omega
        have f8 : prev + ents.length ≤ l'.length := by
          have := f2.length_le
          rw [List.length_take] at this
          omega
        have f9 : l'.take (s.commit i) = (s.log i).take (s.commit i) := by
          have a := take_eq_of_pre f6 (a := s.commit i) (by
            rw [List.length_take]; have := hsi.commit_le; omega)
          rw [← a, List.take_take, Nat.min_self]
        have f10 : l'.take com = (g.L T).take com := by
          have a := take_eq_of_pre f2 (a := com) (by rw [List.length_take]; omega)
          rw [← a, List.take_take, Nat.min_eq_left m5]
        have x : Ext g (ack g T i (prev + ents.length)) := ack_Ext
        have hVT : ∀ T', T < T' → g.V T' i = none := fun T' h' => hsi.vote_fut T' (by omega)
        have gw' := ack_GW (j := i) gw m1 m2 hVT
        generalize hg : ack g T i (prev + ents.length) = g' at x gw'
        have eA : g'.A T i = max (g.A T i) (prev + ents.length) := by
          rw [← hg]; exact upd2_eq _ _ _ _
        have nA : ∀ T' j, ¬ (T' = T ∧ j = i) → g'.A T' j = g.A T' j := by
          intro T' j hj; rw [← hg]; exact upd2_ne _ _ hj
        have eV : g'.V = g.V := by rw [← hg]; rfl
        have el : g'.ldr = g.ldr := by rw [← hg]; rfl
        have eL : g'.L = g.L := by rw [← hg]; rfl
        have eE : g'.E = g.E := by rw [← hg]; rfl
        have eC : g'.CL = g.CL := by rw [← hg]; rfl
        clear hg
        have hcom : ∀ up, up = (if s.commit i < com then min com l'.length else s.commit i) →
            up ≤ l'.length ∧ Com s.n g T (l'.take up) := by
          intro up hup
          split at hup
          · have : up = com := by omega
            subst this
            exact ⟨by omega, by rw [f10]; exact m6⟩
          · subst hup
            exact ⟨f7, by rw [f9]; exact Com_le hsi.com hT2⟩
        generalize hup : (if s.commit i < com then min com l'.length else s.commit i) = up
        obtain ⟨u1, u2⟩ := hcom up hup.symm
        have hset : ∀ st, st = (if lastConfigIndex l' ≤ up then lastConfigIndex l' else
            max (previousConfigIndex l') (min (s.committedConfigIndex i) (lastConfigIndex l'))) →
            previousConfigIndex l' ≤ st ∧ st ≤ lastConfigIndex l' := by
          intro st hst
          have := pci_le l'
          split at hst <;> omega
        generalize hst : (if lastConfigIndex l' ≤ up then lastConfigIndex l' else
            max (previousConfigIndex l') (min (s.committedConfigIndex i) (lastConfigIndex l'))) = st
        obtain ⟨v1, v2⟩ := hset st hst.symm
        refine ⟨g', inv_record h x ⟨?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_⟩
        · show GW u.n g'; rw [q1]; exact gw'
        · show 0 < u.n; rw [q1]; exact h.core.npos
        · intro j
          by_cases hj : j = i
          · subst hj
            constructor
            · show u.savedTerm j = u.term j; rw [r1, r2, set_eq, set_eq]
            · show set _ j _ j = lastConfigIndex (set _ j _ j); rw [set_eq, set_eq]
            · show set _ j _ j = cfg u.n (set _ j _ j); rw [set_eq, set_eq, q1]; rfl
            · show previousConfigIndex (set _ j _ j) ≤ set _ j _ j; rw [set_eq, set_eq]; exact v1
            · show set _ j _ j ≤ lastConfigIndex (set _ j _ j); rw [set_eq, set_eq]; exact v2
            · show WF g' (set _ j _ j); rw [set_eq]; exact WF_ext x f3
            · show ∀ d, termAt (set _ j _ j) d ≤ u.term j; rw [set_eq, r1, set_eq]; exact f4
            · show ∀ T', u.term j < T' → g'.V T' j = none; rw [r1, set_eq, eV]; exact hVT
            · show ∀ c, g'.V (u.term j) j = some c → u.vote j = some c ∧
                u.savedVoteTerm j = u.term j ∧ u.savedVote j = some c
              rw [r1, set_eq, eV, q6, q7]
              intro c hc
              by_cases hTe : T = s.term j
              · rw [r4 hTe]; rw [hTe] at hc ⊢; exact hsi.vote_now c hc
              · rw [hsi.vote_fut T (by omega)] at hc; cases hc
            · intro b hb
              have hb2 : s.pendingVote j = some b := by rw [← q8]; exact hb
              obtain ⟨_, p2, p3, p4, p5, p6, p7⟩ := hsi.pend b hb2
              have hk : kind = .heartbeat := by
                rcases hen with hen | hen
                · rw [hen] at hb2; cases hb2
                · exact hen
              have hl' := hhb hk
              show set _ j _ j = _ ∧ b.term ≤ u.term j ∧ _ ∧ (b.term = u.term j → u.vote j = _) ∧
                _ ∧ Upd (set _ j _ j) _ ∧ AckOK _ _ (set _ j _ j) _ _
              rw [set_eq, set_eq, r1, set_eq, eV, eC, hl']
              refine ⟨rfl, by omega, p3, fun hbt => ?_, p5, p6, ?_⟩
              · rw [r4 (by omega)]; exact p4 (by omega)
              · apply AckOK_ext gw x _ (AckOK_weak p7 (Nat.le_refl _) (Nat.le_refl _))
                intro T' hT'; exact nA T' j (by omega)
            · intro hr
              have hr2 : set _ j Role.follower j = Role.candidate := hr
              rw [set_eq] at hr2; cases hr2
            · intro hr
              have hr2 : set _ j Role.follower j = Role.leader := hr
              rw [set_eq] at hr2; cases hr2
            · show ∀ T', u.term j < T' → g'.A T' j = 0
              rw [r1, set_eq]
              intro T' hT'
              rw [nA T' j (by omega)]; exact hsi.ack_fut T' (by omega)
            · show AckOK g' j (set _ j _ j) (u.term j + 1) (u.term j + 1)
              rw [set_eq, r1, set_eq]
              intro T0 k h1 h2 h3
              rw [el] at h1
              rw [eL, el, eE]
              by_cases hT0 : T0 = T
              · subst hT0
                rw [eA] at h3
                by_cases hke : k ≤ prev + ents.length
                · left; exact (take_pre hke).trans f2
                · rcases hsi.ack_log T0 k h1 (by
                    apply Classical.byContradiction; intro hn
                    rw [hsi.ack_fut T0 (by omega)] at h3; omega) (by omega) with h4 | ⟨T1, a1, a2, _⟩
                  · left; exact f1 _ h4 (List.take_prefix _ _)
                  · omega
              · rw [nA T0 j (by simp [hT0])] at h3
                by_cases hle : T0 ≤ s.term j
                · rcases hsi.ack_log T0 k h1 (by omega) h3 with h4 | ⟨T1, a1, a2, a3⟩
                  · by_cases h5 : (g.L T0).take k <+: g.E T
                    · left; exact f1 _ h4 (h5.trans (gw.E_L T m1))
                    · right; exact ⟨T, by omega, by omega, m1, h5⟩
                  · right; exact ⟨T1, a1, by omega, a3⟩
                · rw [hsi.ack_fut T0 (by omega)] at h3
                  have : k = 0 := by omega
                  subst this; left; simp
            · show set _ j _ j ≤ List.length (set _ j _ j); rw [set_eq, set_eq]; exact u1
            · show Com u.n g' (u.term j) (List.take (set _ j _ j) (set _ j _ j))
              rw [set_eq, set_eq, r1, set_eq, q1]; exact Com_ext x u2
          · refine SI_frame gw x (h.core.si j) ?_ (fun T => by rw [eV]) (fun T' => nA T' j (by simp [hj]))
              (fun hr => by rw [el]; exact ((h.core.si j).cand hr).2.2.1) (fun _ => by rw [eL])
            constructor
            · exact q1
            · show u.term j = _; rw [r1, set_ne _ _ hj]
            · exact r3 j hj
            · exact set_ne _ _ hj
            · exact set_ne _ _ hj
            · exact set_ne _ _ hj
            · show u.next j = _; rw [q3]
            · show u.matched j = _; rw [q4]
            · show u.granted j = _; rw [q5]
            · exact set_ne _ _ hj
            · exact set_ne _ _ hj
            · exact set_ne _ _ hj
            · show u.savedTerm j = _; rw [r2, set_ne _ _ hj]
            · show u.savedVoteTerm j = _; rw [q6]
            · show u.savedVote j = _; rw [q7]
            · show u.pendingVote j = _; rw [q8]
        · intro m hm
          show MI u.n g' m
          rw [q1]
          rcases reply_pos hm with rfl | hm
          · intro _ _
            show prev + ents.length ≤ g'.A T i
            rw [eA]; omega
          · rw [q2] at hm; exact MI_ext x (h.core.mi m hm)
        · exact q1
        · exact q9
        · exact q10
        · intro j
          show s.term j ≤ u.term j
          rw [r1]
          by_cases hj : j = i
          · subst hj; rw [set_eq]; exact hT2
          · rw [set_ne _ _ hj]; exact Nat.le_refl _
        · intro j p T0 c1 c2 c3
          show p <+: set _ i _ j
          by_cases hj : j = i
          · subst hj; rw [set_eq]; exact f5 p T0 c1 c2 c3
          · rw [set_ne _ _ hj]; exact c3
        · intro j h1 h2
          have h3 : set s.role i .follower j = .leader := h2
          by_cases hj : j = i
          · subst hj; rw [set_eq] at h3; cases h3
          · rw [set_ne _ _ hj] at h3; exact absurd h3 h1
      · -- the log does not match: only the term and the role change
        refine ⟨g, inv_one i h (Ext_refl g) gw ?_ ?_ q1 q9 q10 ?_ ?_ ?_ q11 ?_ ?_⟩
        · refine SI_down hsi q1 ?_ ?_ ?_ (set_eq _ _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · show _ ≤ u.term i; rw [r1, set_eq]; exact hT2
          · show u.savedTerm i = u.term i; rw [r1, r2, set_eq, set_eq]
          · show u.term i = _ → u.vote i = _; rw [r1, set_eq]; exact r4
          · show u.log i = _; rw [q11]
          · show u.commit i = _; rw [q12]
          · show u.latestConfig i = _; rw [q13]
          · show u.committedConfigIndex i = _; rw [q15]
          · show u.latestConfigIndex i = _; rw [q14]
          · show u.savedVoteTerm i = _; rw [q6]
          · show u.savedVote i = _; rw [q7]
          · show u.pendingVote i = _; rw [q8]
        · intro j hj
          refine SI_same gw (h.core.si j) ?_
          constructor
          · exact q1
          · show u.term j = _; rw [r1, set_ne _ _ hj]
          · exact r3 j hj
          · exact set_ne _ _ hj
          · show u.log j = _; rw [q11]
          · show u.commit j = _; rw [q12]
          · show u.next j = _; rw [q3]
          · show u.matched j = _; rw [q4]
          · show u.granted j = _; rw [q5]
          · show u.latestConfig j = _; rw [q13]
          · show u.committedConfigIndex j = _; rw [q15]
          · show u.latestConfigIndex j = _; rw [q14]
          · show u.savedTerm j = _; rw [r2, set_ne _ _ hj]
          · show u.savedVoteTerm j = _; rw [q6]
          · show u.savedVote j = _; rw [q7]
          · show u.pendingVote j = _; rw [q8]
        · intro m hm
          rcases reply_pos hm with rfl | hm
          · intro _ hf; cases hf
          · rw [q2] at hm; exact h.core.mi m hm
        · show _ ≤ u.term i; rw [r1, set_eq]; exact hT2
        · intro j hj; show u.term j = _; rw [r1, set_ne _ _ hj]
        · intro _; show set s.role i .follower i ≠ _; rw [set_eq]; simp
        · intro j hj; exact set_ne _ _ hj

/-! ## Append responses -/

theorem receive_appendResponse {g : Ghost} {s : State} (h : Inv g s) (src i : Server) (T : Nat)
    (kind : Kind) (ok : Bool) (index : Nat)
    (hm0 : MI s.n g ⟨src, i, T, .appendResponse kind ok index⟩) :
    ∃ g', Inv g' (record s (receiveAppendResponse s ⟨src, i, T, .appendResponse kind ok index⟩ i
      kind ok index)) := by
  have hsi := h.core.si i
  have gw := h.core.gw
  have m1 : kind = .replicate → ok = true → index ≤ g.A T src := hm0
  have hrm : ∀ m, 0 < remove ⟨src, i, T, .appendResponse kind ok index⟩ s.messages m → MI s.n g m :=
    fun m hm => h.core.mi m (remove_pos hm)
  refine ⟨g, ?_⟩
  unfold receiveAppendResponse
  simp only
  split
  case isFalse => rw [record_self]; exact h
  case isTrue hr =>
    obtain ⟨l1, l2, l3, l4, l5⟩ := hsi.lead hr
    have hup : ∀ (nx ma : Server → Nat), (∀ j, nx j ≤ (s.log i).length + 1) →
        (∀ j, ma j ≤ g.A (s.term i) j) → ∀ ct, Inv g (record s { s with
          next := set s.next i nx, matched := set s.matched i ma, contact := ct,
          messages := remove ⟨src, i, T, .appendResponse kind ok index⟩ s.messages }) := by
      intro nx ma hnx hma ct
      refine inv_one i h (Ext_refl g) gw ?_ ?_ rfl rfl rfl hrm (Nat.le_refl _) (fun _ _ => rfl) rfl
        id (fun _ _ => rfl)
      · refine ⟨hsi.saved, hsi.lci, hsi.lc, hsi.prev_le, hsi.cci_le, hsi.wf, hsi.log_term,
          hsi.vote_fut, hsi.vote_now, hsi.pend, hsi.cand, ?_, hsi.ack_fut, hsi.ack_log,
          hsi.commit_le, hsi.com⟩
        intro _
        exact ⟨l1, l2, by simp only [set_eq]; exact hma, by simp only [set_eq]; exact hnx, l5⟩
      · intro j hj
        refine SI_same gw (h.core.si j) ?_
        constructor <;> first | rfl | exact set_ne _ _ hj
    have self : ∀ {α : Type} (f : Server → α), set f i (f i) = f := by
      intro α f; funext j
      by_cases hj : j = i
      · subst hj; exact set_eq _ _ _
      · exact set_ne _ _ hj
    split
    · exact inv_same h (fun j => by constructor <;> rfl) rfl rfl hrm
    · next hk =>
      have hk2 : kind = .replicate := by cases kind <;> simp at hk ⊢
      split
      · next hT =>
        simp only [raise_pos hT]
        refine inv_one i h (Ext_refl g) gw ?_ ?_ rfl rfl rfl hrm ?_ ?_ rfl ?_ ?_
        · refine SI_down hsi rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl rfl rfl
          · show _ ≤ set s.term i T i; rw [set_eq]; omega
          · show set s.savedTerm i T i = set s.term i T i; rw [set_eq, set_eq]
          · show set s.term i T i = _ → _; rw [set_eq]; intro h; omega
          · exact set_eq _ _ _
        · intro j hj
          refine SI_same gw (h.core.si j) ?_
          constructor <;> first | rfl | exact set_ne _ _ hj
        · show _ ≤ set s.term i T i; rw [set_eq]; omega
        · intro j hj; exact set_ne _ _ hj
        · intro _; show set s.role i .follower i ≠ _; rw [set_eq]; simp
        · intro j hj; exact set_ne _ _ hj
      · next hT =>
        split
        · exact inv_same h (fun j => by constructor <;> rfl) rfl rfl hrm
        · next hT2 =>
          have hTe : T = s.term i := by omega
          subst hTe
          split
          · next hok =>
            have h1 := m1 hk2 hok
            have h2 := gw.ack_le (s.term i) src
            rw [l2] at h2
            apply hup
            · intro j
              by_cases hj : j = src
              · subst hj; rw [set_eq]; have := l4 j; omega
              · rw [set_ne _ _ hj]; exact l4 j
            · intro j
              by_cases hj : j = src
              · subst hj; rw [set_eq]; have := l3 j; omega
              · rw [set_ne _ _ hj]; exact l3 j
          · have := hup (set (s.next i) src (max 1 (s.next i src - 1))) (s.matched i) (by
              intro j
              by_cases hj : j = src
              · subst hj; rw [set_eq]; have := l4 j; omega
              · rw [set_ne _ _ hj]; exact l4 j) l3 s.contact
            rw [self] at this
            exact this

/-! ## Every run keeps the invariants -/

theorem step_receive {g : Ghost} {s : State} (h : Inv g s) (m : Message) :
    ∃ g', Inv g' (step s (.receive m)) := by
  unfold step
  simp only [protocolStep]
  split
  case isFalse => rw [record_self]; exact ⟨g, h⟩
  case isTrue hc =>
    have hm := h.core.mi m hc
    obtain ⟨src, i, T, body⟩ := m
    cases body with
    | voteRequest lt li => exact receive_voteRequest h src i T lt li hm
    | voteResponse gr => exact receive_voteResponse h src i T gr hm
    | appendRequest kind prev prevT ents com =>
      exact receive_appendRequest h src i T kind prev prevT ents com hm
    | appendResponse kind ok index => exact receive_appendResponse h src i T kind ok index hm

theorem step_inv {g : Ghost} {s : State} (h : Inv g s) (a : Action) :
    ∃ g', Inv g' (step s a) := by
  cases a with
  | start n =>
    have h0 := h.core.npos
    have : protocolStep s (.start n) = s := by
      simp only [protocolStep]; rw [if_neg (by omega)]
    unfold step
    rw [this, record_self]; exact ⟨g, h⟩
  | timeout i => exact step_timeout h i
  | becomeLeader i => exact step_becomeLeader h i
  | persistVote i => exact step_persistVote h i
  | checkLease i => exact step_checkLease h i
  | diskBlock i => exact step_diskBlock h i
  | diskUnblock i => exact step_diskUnblock h i
  | crash i => exact step_crash h i
  | advanceCommit i => exact step_advanceCommit h i
  | clientRequest i v => exact step_clientRequest h i v
  | replicate i j => exact step_replicate h i j
  | heartbeat i j => exact step_heartbeat h i j
  | changeConfig i j => exact step_changeConfig h i j
  | receive m => exact step_receive h m
  | refuseVote m => exact step_refuse h m
  | lose m => exact step_lose h m

def idleAt (b : Server → Bool) : State := { init with blocked := b }

def started (b : Server → Bool) (n : Nat) : State :=
  { init with
    blocked := b
    n := n
    committedConfig := fun _ => List.range n
    latestConfig := fun _ => List.range n }

/-- Before `start`, only the disks can change. -/
def Pre (s : State) : Prop := ∃ b, s = idleAt b

def ghost0 : Ghost :=
  { ldr := fun _ => none, E := fun _ => [], L := fun _ => [], A := fun _ _ => 0
    V := fun _ _ => none, VL := fun _ _ => [], CL := fun _ _ => [] }

theorem ghost0_GW (n : Nat) : GW n ghost0 := by
  constructor
  · intro T h; exact absurd rfl h
  · intro T c h; cases h
  · intro T c h; cases h
  · intro T h; exact absurd rfl h
  · intro T h; exact absurd rfl h
  · intro T h; exact absurd rfl h
  · intro T j c h; cases h
  · intro T c h; cases h
  · intro T j; exact Nat.le_refl _
  · intro T j _; rfl

theorem start_inv (b : Server → Bool) {n : Nat} (hn : 0 < n) :
    Inv ghost0 (started b n) := by
  have lc0 : lastConfigIndex [] = 0 := by decide
  have pc0 : previousConfigIndex [] = 0 := by decide
  refine ⟨⟨ghost0_GW n, hn, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    constructor
    · rfl
    · exact lc0.symm
    · exact (cfg_of_none (l := []) (fun d => by cases h : configOf [] d with | none => rfl | some v => have := configOf_le (l := []) (d := d) (by rw [h]; simp); simp at this; omega)).symm
    · show previousConfigIndex [] ≤ 0; rw [pc0]; exact Nat.le_refl _
    · exact Nat.zero_le _
    · intro d h0 h1
      have h2 : d ≤ 0 := h1
      omega
    · intro d
      show termAt [] d ≤ 0
      by_cases hd : d = 0
      · subst hd; exact Nat.le_refl _
      · rw [termAt_gt (by show 0 < d; omega)]; exact Nat.le_refl _
    · intro T _; rfl
    · intro c hc; cases hc
    · intro b hb; cases hb
    · intro hr; cases hr
    · intro hr; cases hr
    · intro T _; rfl
    · intro T k h; exact absurd rfl h
    · exact Nat.le_refl _
    · exact Or.inl rfl
  · intro m hm; exact absurd hm (Nat.lt_irrefl _)
  · intro e he; cases he
  · intro e he; cases he

theorem set_const {α : Type} (a : α) (i : Server) : set (fun _ => a) i a = fun _ => a := by
  funext j; unfold set; split <;> rfl

theorem pre_step {s : State} (h : Pre s) (a : Action) :
    Pre (step s a) ∨ ∃ g, Inv g (step s a) := by
  obtain ⟨b, rfl⟩ := h
  have stay : ∀ t : State, t = idleAt b → Pre (record (idleAt b) t) := by
    rintro t rfl; rw [record_self]; exact ⟨b, rfl⟩
  have move : ∀ (b' : Server → Bool), Pre (record (idleAt b) (idleAt b')) := by
    intro b'
    refine ⟨b', ?_⟩
    simp [record, idleAt, init]
  unfold step
  cases a with
  | start n =>
    by_cases hn : 0 < n
    · right
      refine ⟨ghost0, ?_⟩
      have h2 : record (idleAt b) (protocolStep (idleAt b) (.start n)) = started b n := by
        simp [protocolStep, record, idleAt, started, init]
      rw [h2]; exact start_inv b hn
    · left
      have : n = 0 := by omega
      subst this
      apply stay
      simp [protocolStep, idleAt, init]
  | diskBlock i => left; exact move (set b i true)
  | diskUnblock i => left; exact move (set b i false)
  | crash i =>
    left
    have : protocolStep (idleAt b) (.crash i) = idleAt (set b i false) := by
      have h1 : lastConfigIndex [] = 0 := by decide
      have h2 : previousConfigIndex [] = 0 := by decide
      simp [protocolStep, idleAt, init, h1, h2, configAt, set_const]
    rw [this]; exact move _
  | lose m =>
    left; apply stay
    have : remove m (fun _ => 0) = fun _ => 0 := by
      funext x; simp [remove]
    simp [protocolStep, idleAt, init, this]
  | _ => left; apply stay; simp [protocolStep, idleAt, init, count]

theorem fold_inv (as : List Action) (s : State) (h : Pre s ∨ ∃ g, Inv g s) :
    Pre (as.foldl step s) ∨ ∃ g, Inv g (as.foldl step s) := by
  induction as generalizing s with
  | nil => exact h
  | cons a as ih =>
    rw [List.foldl_cons]
    apply ih
    rcases h with h | ⟨g, h⟩
    · exact pre_step h a
    · exact Or.inr (step_inv h a)

theorem good_all (as : List Action) :
    (∃ b, run as = idleAt b) ∨ ∃ g, Inv g (run as) := by
  exact fold_inv as init (Or.inl ⟨_, rfl⟩)

/-! ## The properties -/

theorem election_safety.always.holds : election_safety.always := by
  intro as a b ha hb hab
  rcases good_all as with ⟨d, h⟩ | ⟨g, h⟩
  · rw [h] at ha; cases ha
  · have h1 := (h.el a ha).1
    have h2 := (h.el b hb).1
    rw [hab, h2] at h1
    exact (Option.some.inj h1).symm

theorem log_matching.always.holds : log_matching.always := by
  intro as i j k _ h2 h3 h4
  rcases good_all as with ⟨d, h⟩ | ⟨g, h⟩
  · rw [h]; rfl
  · exact WF_match (h.core.si i).wf (h.core.si j).wf h2 h3 h4

theorem leader_completeness.always.holds : leader_completeness.always := by
  intro as c e hc he hlt
  rcases good_all as with ⟨d, h⟩ | ⟨g, h⟩
  · rw [h] at hc; cases hc
  · obtain ⟨h1, h2⟩ := h.el e he
    rw [← h2]
    exact Com_elected h.core.gw (h.com c hc).1 hlt (by rw [h1]; simp)

theorem state_machine_safety.always.holds : state_machine_safety.always := by
  intro as a b ha hb
  rcases good_all as with ⟨d, h⟩ | ⟨g, h⟩
  · rw [h] at ha; cases ha
  · exact Com_total h.core.gw (h.com a ha).1 (h.com b hb).1

theorem committed_entries_preserved.always.holds : committed_entries_preserved.always := by
  intro as c hc
  rcases good_all as with ⟨d, h⟩ | ⟨g, h⟩
  · rw [h] at hc; cases hc
  · exact (h.com c hc).2.2

theorem configuration_safety.always.holds : configuration_safety.always := by
  intro as i hr
  rcases good_all as with ⟨d, h⟩ | ⟨g, h⟩
  · rw [h] at hr; cases hr
  · have := (h.core.si i).prev_le
    exact filter_config_le_one (by omega)

end HashicorpRaft
