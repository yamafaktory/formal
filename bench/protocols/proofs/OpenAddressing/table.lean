namespace OpenAddressing.TableProof

theorem always_of_step {P : State → Prop} (h0 : P init) (hs : ∀ s a, P s → P (step s a))
    (l : List Action) : P (run l) := by
  have key : ∀ (l : List Action) (s : State), P s → P (l.foldl step s) := by
    intro l
    induction l with
    | nil => intro s h; exact h
    | cons a l ih => intro s h; exact ih _ (hs s a h)
  exact key l init h0

/-! Positions of the table -/

theorem wrap_of_pos {i n : Int} (h1 : 1 ≤ i) (h2 : i ≤ n) : wrap i n = i := by
  unfold wrap
  rcases Int.lt_or_eq_of_le h2 with h | h
  · rw [Int.emod_eq_of_lt (by omega) h]
    split <;> omega
  · subst h
    simp

theorem wrap_zero (n : Int) : wrap 0 n = n := by simp [wrap]

theorem wrap_add (i n : Int) : wrap (i + n) n = wrap i n := by simp [wrap]

theorem wrap_sub (i n : Int) : wrap (i - n) n = wrap i n := by
  have := wrap_add (i - n) n
  rw [Int.sub_add_cancel] at this
  exact this.symm

theorem wrap_range {n : Int} (i : Int) (h : 0 < n) : 1 ≤ wrap i n ∧ wrap i n ≤ n := by
  unfold wrap
  have h1 := Int.emod_nonneg i (by omega : n ≠ 0)
  have h2 := Int.emod_lt_of_pos i h
  split <;> omega

theorem wrap_wrap {n : Int} (i : Int) (h : 0 < n) : wrap (wrap i n) n = wrap i n :=
  wrap_of_pos (wrap_range i h).1 (wrap_range i h).2

theorem wrap_inj {i j n : Int} (hn : 0 < n) (h : wrap i n = wrap j n) (h1 : i - j < n)
    (h2 : j - i < n) : i = j := by
  have e : i % n = j % n := by
    have a1 := Int.emod_nonneg i (by omega : n ≠ 0)
    have a2 := Int.emod_lt_of_pos i hn
    have a3 := Int.emod_nonneg j (by omega : n ≠ 0)
    have a4 := Int.emod_lt_of_pos j hn
    unfold wrap at h
    split at h <;> split at h <;> omega
  have d1 := Int.mul_ediv_add_emod i n
  have d2 := Int.mul_ediv_add_emod j n
  have d3 : n * (i / n - j / n) = i - j := by rw [Int.mul_sub]; omega
  rcases Int.lt_trichotomy (i / n - j / n) 0 with q | q | q
  · have := Int.mul_le_mul_of_nonneg_left (show i / n - j / n ≤ -1 by omega) (Int.le_of_lt hn)
    omega
  · rw [q] at d3; omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ i / n - j / n by omega) (Int.le_of_lt hn)
    omega

/-! The two kinds of constants: every fingerprint has the same home, or each has its own -/

theorem flat_or_apart {c : Constants} (h : c.valid) :
    (∀ f i, c.idx f i = wrap i c.size) ∨
      ∀ f ∈ c.fps, ∀ g ∈ c.fps, c.idx f 0 = c.idx g 0 → f = g := by
  obtain ⟨hn, _, _, _, hlt, _, _, hr⟩ := h
  have hd : (0 : Int) < c.highest - c.lowest := Int.sub_pos_of_lt hlt
  have hq : 0 ≤ (c.size - 1) / (c.highest - c.lowest) :=
    Int.ediv_nonneg (by omega) (Int.le_of_lt hd)
  rcases Int.lt_or_eq_of_le hq with hq | hq
  · right
    intro f hf g hg e
    have b := Int.ediv_mul_le (c.size - 1) (Int.ne_of_gt hd)
    unfold Constants.idx at e
    generalize (c.size - 1) / (c.highest - c.lowest) = r at *
    have rf := hr f hf
    have rg := hr g hg
    have m1 := Int.mul_le_mul_of_nonneg_left
      (show f - g ≤ c.highest - c.lowest from Int.sub_le_sub rf.2 rg.1) (Int.le_of_lt hq)
    have m2 := Int.mul_le_mul_of_nonneg_left
      (show g - f ≤ c.highest - c.lowest from Int.sub_le_sub rg.2 rf.1) (Int.le_of_lt hq)
    have e1 : r * (f - c.lowest + 1) - r * (g - c.lowest + 1) = r * (f - g) := by
      rw [← Int.mul_sub]; congr 1; omega
    have e2 : r * (g - c.lowest + 1) - r * (f - c.lowest + 1) = r * (g - f) := by
      rw [← Int.mul_sub]; congr 1; omega
    have key := wrap_inj hn e (by omega) (by omega)
    have z : r * (f - g) = 0 := by omega
    rcases Int.mul_eq_zero.1 z with z | z
    · omega
    · exact Int.eq_of_sub_eq_zero z
  · left
    intro f i
    unfold Constants.idx
    rw [← hq]
    simp

theorem fps_pos {c : Constants} (h : c.valid) {f : Int} (hf : f ∈ c.fps) : 0 < f :=
  Int.lt_of_lt_of_le h.2.2.2.1 (h.2.2.2.2.2.2.2 f hf).1

@[simp] theorem update_self {α β : Type} [DecidableEq α] (f : α → β) (i : α) (v : β) :
    update f i v i = v := by simp [update]

theorem update_ne {α β : Type} [DecidableEq α] (f : α → β) {i j : α} (v : β) (h : j ≠ i) :
    update f i v j = f j := by simp [update, h]

/-! Each fingerprint has its own home: nothing collides, so no writer evicts -/

def SparseWriter (c : Constants) (t : Int → Cell) (l : Location) (f i : Int) (e : Cell) : Prop :=
  match l with
  | .pick | .done => True
  | .put => f ∈ c.fps
  | .chkSnc | .insrt => f ∈ c.fps ∧ i = 0
  | .isMth => f ∈ c.fps ∧ i = 0 ∧ t (c.idx f 0) = some f
  | .cas => f ∈ c.fps ∧ i = 0 ∧ e = none
  | _ => False

structure Sparse (s : State) : Prop where
  started : s.started = true
  valid : s.const.valid
  limit : 0 < s.const.limit
  apart : ∀ f ∈ s.const.fps, ∀ g ∈ s.const.fps, s.const.idx f 0 = s.const.idx g 0 → f = g
  calm : s.evict = false
  ext : s.external = []
  cell : ∀ i g, s.table i = some g → s.history g = true ∧ i = s.const.idx g 0
  hist : ∀ f, s.history f = true → f ∈ s.const.fps ∧ s.table (s.const.idx f 0) = some f
  writer : ∀ p, SparseWriter s.const s.table (s.pc p) (s.fp p) (s.index p) (s.expected p)

theorem Sparse.begun {c : Constants} (h : c.valid) (hl : 0 < c.limit)
    (ha : ∀ f ∈ c.fps, ∀ g ∈ c.fps, c.idx f 0 = c.idx g 0 → f = g) : Sparse (begun c) := by
  constructor
  case apart => exact ha
  all_goals simp_all [OpenAddressing.begun, SparseWriter]

/-- A step that changes only the variables of one writer. -/
theorem Sparse.own {s s' : State} (h : Sparse s) (p : Writer)
    (e1 : s'.started = s.started) (e2 : s'.const = s.const) (e3 : s'.table = s.table)
    (e4 : s'.external = s.external) (e5 : s'.evict = s.evict) (e6 : s'.history = s.history)
    (hq : ∀ q, q ≠ p → s'.pc q = s.pc q ∧ s'.fp q = s.fp q ∧ s'.index q = s.index q ∧
      s'.expected q = s.expected q)
    (hp : SparseWriter s.const s.table (s'.pc p) (s'.fp p) (s'.index p) (s'.expected p)) :
    Sparse s' := by
  constructor
  · rw [e1]; exact h.started
  · rw [e2]; exact h.valid
  · rw [e2]; exact h.limit
  · rw [e2]; exact h.apart
  · rw [e5]; exact h.calm
  · rw [e4]; exact h.ext
  · rw [e2, e3, e6]; exact h.cell
  · rw [e2, e3, e6]; exact h.hist
  · intro q
    rw [e2, e3]
    by_cases hqp : q = p
    · subst hqp; exact hp
    · obtain ⟨a, b, c, d⟩ := hq q hqp
      rw [a, b, c, d]; exact h.writer q

theorem Sparse.move {s : State} (h : Sparse s) (p : Writer) (a : Action) :
    Sparse (move s p a) := by
  have hw := h.writer p
  cases a with
  | start c => exact h
  | pick q f =>
    simp only [OpenAddressing.move]
    split
    · next g =>
      refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_
      · intro q hq; simp [goto, update, hq]
      · simpa [goto, SparseWriter] using g.2.1
    · exact h
  | finish q =>
    simp only [OpenAddressing.move]
    split
    · refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_
      · intro q hq; simp [goto, update, hq]
      · simp [goto, SparseWriter]
    · exact h
  | put q =>
    simp only [OpenAddressing.move, h.calm]
    split
    · next g =>
      refine h.own p rfl rfl rfl rfl ?_ rfl ?_ ?_
      · simp [goto]
      · intro q hq; simp [goto, update, hq]
      · rw [g] at hw
        simpa [goto, SparseWriter] using hw
    · exact h
  | waitEv q =>
    simp only [OpenAddressing.move]
    split
    · next g => rw [g.1] at hw; exact hw.elim
    · exact h
  | endWEv q =>
    simp only [OpenAddressing.move]
    split
    · next g => rw [g] at hw; exact hw.elim
    · exact h
  | chkSnc q =>
    simp only [OpenAddressing.move, h.ext]
    split
    · next g =>
      refine h.own p rfl rfl rfl ?_ rfl rfl ?_ ?_
      · simp [goto]
      · intro q hq; simp [goto, update, hq]
      · rw [g] at hw
        simpa [goto, SparseWriter] using hw
    · exact h
  | cntns q =>
    simp only [OpenAddressing.move]
    split
    · next g => rw [g] at hw; exact hw.elim
    · exact h
  | onSnc q =>
    simp only [OpenAddressing.move]
    split
    · next g => rw [g] at hw; exact hw.elim
    · exact h
  | insrt q =>
    simp only [OpenAddressing.move]
    split
    · next g =>
      rw [g] at hw
      obtain ⟨hf, hi⟩ := hw
      rw [if_pos (by rw [hi]; exact h.limit)]
      have hpr : probe s p = s.const.idx (s.fp p) 0 := by rw [probe, hi]
      refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_
      · intro q hq; simp [goto, update, hq]
      · simp only [goto, update_self]
        rcases hc : s.table (probe s p) with _ | v
        · simp [SparseWriter, hf, hi]
        · have hv := h.cell _ _ hc
          have hv1 := (h.hist v hv.1).1
          have hv2 : v = s.fp p := h.apart v hv1 _ hf (by rw [← hv.2, hpr])
          have hv3 := fps_pos h.valid hf
          rw [hv2] at hc
          rw [hpr] at hc
          have : ¬ s.fp p < 0 := by exact Int.not_lt.2 (Int.le_of_lt hv3)
          subst hv2
          simp [SparseWriter, isMarked, hf, hi, hc, this]
    · exact h
  | isMth q =>
    simp only [OpenAddressing.move]
    split
    · next g =>
      rw [g] at hw
      obtain ⟨hf, hi, ht⟩ := hw
      have hpr : probe s p = s.const.idx (s.fp p) 0 := by rw [probe, hi]
      rw [if_pos (by rw [hpr, ht]; exact Or.inl rfl)]
      refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_
      · intro q hq; simp [goto, update, hq]
      · simp [goto, SparseWriter]
    · exact h
  | cas q =>
    simp only [OpenAddressing.move]
    split
    · next g =>
      rw [g] at hw
      obtain ⟨hf, hi, he⟩ := hw
      have hpr : probe s p = s.const.idx (s.fp p) 0 := by rw [probe, hi]
      split
      · next hc =>
        rw [he, hpr] at hc
        rw [hpr]
        constructor
        · exact h.started
        · exact h.valid
        · exact h.limit
        · exact h.apart
        · exact h.calm
        · exact h.ext
        · intro i v
          have := h.cell i v
          simp only [goto, update]
          grind
        · intro f
          have := h.hist f
          have := h.apart f
          simp only [goto, update]
          grind
        · intro r
          have hr := h.writer r
          by_cases hrp : r = p
          · subst hrp; simp [goto, SparseWriter]
          · simp only [goto, update_ne _ _ hrp]
            revert hr
            cases s.pc r <;> simp only [SparseWriter, imp_self]
            simp only [update]
            grind
      · refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_
        · intro q hq; simp [goto, update, hq]
        · simp [goto, SparseWriter, hf, hi]
    · exact h
  | tryEv q =>
    simp only [OpenAddressing.move]
    split
    · next g => rw [g] at hw; exact hw.elim
    · exact h
  | waitIns q =>
    simp only [OpenAddressing.move]
    split
    · next g => rw [g.1] at hw; exact hw.elim
    · exact h
  | endEv q =>
    simp only [OpenAddressing.move]
    split
    · next g => rw [g] at hw; exact hw.elim
    · exact h
  | strIns q =>
    simp only [OpenAddressing.move]
    split
    · next g => rw [g] at hw; exact hw.elim
    · exact h
  | nestedIns q =>
    simp only [OpenAddressing.move]
    split
    · next g => rw [g] at hw; exact hw.elim
    · exact h
  | set q =>
    simp only [OpenAddressing.move]
    split
    · next g => rw [g] at hw; exact hw.elim
    · exact h
  | flush q =>
    simp only [OpenAddressing.move]
    split
    · next g => rw [g] at hw; exact hw.elim
    · exact h
  | rtrn q =>
    simp only [OpenAddressing.move]
    split
    · next g _ => rw [g] at hw; exact hw.elim
    · exact h

theorem Sparse.contains {s : State} (h : Sparse s) : contains s := by
  constructor
  · intro f hf
    refine Or.inl ⟨0, Int.le_refl _, Int.le_of_lt h.limit, Or.inl (h.hist f hf).2⟩
  · intro f hf hn hh
    have hpos := fps_pos h.valid hf
    rcases hh with ⟨i, _, _, hm⟩ | hx | ⟨_, he⟩
    · rcases hm with hm | hm
      · have := (h.cell _ _ hm).1
        simp [this] at hn
      · have := fps_pos h.valid (h.hist _ (h.cell _ _ hm).1).1
        omega
    · rw [h.ext] at hx; simp at hx
    · rw [h.calm] at he; simp at he

theorem Sparse.duplicates {s : State} (h : Sparse s) : duplicates s := by
  intro _ i j f g _ hij _ hi hj
  have hi' := h.cell _ _ hi
  have hj' := h.cell _ _ hj
  have hf := fps_pos h.valid (h.hist _ hi'.1).1
  have hg := fps_pos h.valid (h.hist _ hj'.1).1
  constructor
  · intro e; subst e; omega
  · intro e; rw [e] at hf; omega

theorem Sparse.consistent {s : State} (h : Sparse s) : consistent s := by
  intro _ f hf
  have hh := h.hist f hf
  have hpos := fps_pos h.valid hh.1
  refine ⟨?_, ?_, ?_⟩
  · intro _ hx; rw [h.ext] at hx; simp at hx
  · rintro ⟨i, _, _, hm⟩
    have := fps_pos h.valid (h.hist _ (h.cell _ _ hm).1).1
    omega
  · intro hn
    exact absurd ⟨0, Int.le_refl _, Int.le_of_lt h.limit, hh.2⟩ hn

/-! Control: at most one writer evicts, and while it sorts, the others rest -/

def evicting : Location → Bool
  | .waitIns | .strIns | .nestedIns | .set | .flush | .rtrn | .endEv => true
  | _ => false

def sorting : Location → Bool
  | .strIns | .nestedIns | .set | .flush => true
  | _ => false

def resting : Location → Bool
  | .pick | .put | .waitEv | .endWEv | .done => true
  | _ => false

def counted : Location → Int
  | .waitEv | .endWEv => 1
  | _ => 0

def waiting (pc : Nat → Location) : Nat → Int
  | 0 => 0
  | n + 1 => waiting pc n + counted (pc n)

theorem counted_range (l : Location) : 0 ≤ counted l ∧ counted l ≤ 1 := by
  cases l <;> simp [counted]

theorem waiting_le (pc : Nat → Location) (w : Nat) : waiting pc w ≤ w := by
  induction w with
  | zero => simp [waiting]
  | succ n ih => have := counted_range (pc n); simp only [waiting]; omega

theorem waiting_all {pc : Nat → Location} {w : Nat} (h : waiting pc w = w) :
    ∀ q, q < w → counted (pc q) = 1 := by
  induction w with
  | zero => intro q hq; omega
  | succ n ih =>
    have h1 := counted_range (pc n)
    have h2 := waiting_le pc n
    simp only [waiting] at h
    intro q hq
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hq | hq
    · exact ih (by omega) q hq
    · subst hq; omega

theorem waiting_update_ge {pc : Nat → Location} {p : Nat} {l : Location} {w : Nat} (h : w ≤ p) :
    waiting (update pc p l) w = waiting pc w := by
  induction w with
  | zero => rfl
  | succ n ih =>
    simp only [waiting]
    rw [ih (by omega), update_ne _ _ (by omega)]

theorem waiting_update {pc : Nat → Location} {p : Nat} {l : Location} {w : Nat} (h : p < w) :
    waiting (update pc p l) w = waiting pc w + counted l - counted (pc p) := by
  induction w with
  | zero => omega
  | succ n ih =>
    simp only [waiting]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | h
    · rw [ih h, update_ne _ _ (by omega)]; omega
    · subst h
      rw [waiting_update_ge (Nat.le_refl _), update_self]; omega

structure Ctrl (w : Nat) (ev : Bool) (cnt : Int) (pc : Nat → Location) : Prop where
  idle : ∀ p, w ≤ p → pc p = .pick
  count : cnt = waiting pc w
  calm : ev = false → ∀ p, evicting (pc p) = false
  one : ∀ p q, evicting (pc p) = true → evicting (pc q) = true → p = q
  busy : ∀ p q, sorting (pc p) = true → q ≠ p → resting (pc q) = true

theorem sorting_evicting {l : Location} (h : sorting l = true) : evicting l = true := by
  cases l <;> simp_all [sorting, evicting]

/-- A step that neither starts nor ends an eviction. -/
theorem Ctrl.go {w : Nat} {ev : Bool} {cnt cnt' : Int} {pc : Nat → Location}
    (h : Ctrl w ev cnt pc) {p : Nat} {l : Location} (hp : p < w)
    (h1 : evicting l = evicting (pc p)) (h2 : sorting l = true → sorting (pc p) = true)
    (h3 : resting l = true ∨ resting (pc p) = false ∨ ev = false)
    (h4 : cnt' = cnt + counted l - counted (pc p)) : Ctrl w ev cnt' (update pc p l) := by
  have hi := h.idle; have hc := h.calm; have ho := h.one; have hb := h.busy
  constructor
  · intro q hq; rw [update_ne _ _ (by omega)]; exact hi q hq
  · rw [waiting_update hp, h4, h.count]
  · intro he q
    have := hc he q; have := hc he p
    simp only [update]; split
    · rw [h1]; assumption
    · assumption
  · intro q r
    have := ho q r; have := ho p r; have := ho q p
    simp only [update]
    split <;> split <;> grind
  · intro q r
    have a1 := hb q r; have a2 := hb p r; have a3 := hb q p
    have a4 := hc
    simp only [update]
    split
    · next e => subst e; intro s1 s2; rw [if_neg s2]; exact a2 (h2 s1) s2
    · next e =>
      split
      · next e' =>
        intro s1 _
        rcases h3 with h3 | h3 | h3
        · exact h3
        · have := a3 s1 (by omega); rw [h3] at this; cases this
        · have := a4 h3 q; rw [sorting_evicting s1] at this; cases this
      · exact a1

/-- The writer that finds no eviction starts one. -/
theorem Ctrl.grab {w : Nat} {cnt : Int} {pc : Nat → Location} (h : Ctrl w false cnt pc) {p : Nat}
    (hp : p < w) (hl : pc p = .tryEv) : Ctrl w true cnt (update pc p .waitIns) := by
  have hc := h.calm rfl
  constructor
  · intro q hq; rw [update_ne _ _ (by omega)]; exact h.idle q hq
  · rw [waiting_update hp, hl, h.count]; simp [counted]
  · intro e; cases e
  · intro q r
    have := hc q; have := hc r
    simp only [update]
    split <;> split <;> simp_all
  · intro q r
    have a := hc q
    simp only [update]
    split
    · intro s; cases s
    · intro s; rw [sorting_evicting s] at a; cases a

/-- The evicting writer lets the others go. -/
theorem Ctrl.release {w : Nat} {ev : Bool} {cnt : Int} {pc : Nat → Location}
    (h : Ctrl w ev cnt pc) {p : Nat} (hp : p < w) (hl : pc p = .endEv) :
    Ctrl w false cnt (update pc p .put) := by
  have ho : ∀ q, q ≠ p → evicting (pc q) = false := by
    intro q hq
    rcases he : evicting (pc q) with _ | _
    · rfl
    · exact absurd (h.one q p he (by rw [hl]; rfl)) hq
  have key : ∀ q, evicting (update pc p .put q) = false := by
    intro q
    simp only [update]
    split
    · rfl
    · next e => exact ho q e
  constructor
  · intro q hq; rw [update_ne _ _ (by omega)]; exact h.idle q hq
  · rw [waiting_update hp, hl, h.count]; simp [counted]
  · intro _; exact key
  · intro q r hq; rw [key q] at hq; cases hq
  · intro q r hq; have := sorting_evicting hq; rw [key q] at this; cases this

/-- Every other writer waits, so the evicting writer can sort. -/
theorem Ctrl.enter {w r : Nat} {ev : Bool} {cnt : Int} {pc : Nat → Location}
    (h : Ctrl w ev cnt pc) {p : Nat} (hp : p < w) (hl : pc p = .waitIns)
    (hc : cnt = w - 1 + r) : Ctrl w ev cnt (update pc p .strIns) := by
  have hall : ∀ q, q < w → q ≠ p → counted (pc q) = 1 := by
    have h1 : waiting (update pc p .waitEv) w = waiting pc w + 1 := by
      rw [waiting_update hp, hl]; simp [counted]
    have h2 := waiting_le (update pc p .waitEv) w
    have h3 := h.count
    have h4 := waiting_all (pc := update pc p .waitEv) (w := w) (by omega)
    intro q hq hqp
    have := h4 q hq
    rwa [update_ne _ _ hqp] at this
  have hrest : ∀ q, q ≠ p → resting (pc q) = true := by
    intro q hqp
    rcases Nat.lt_or_ge q w with hq | hq
    · have := hall q hq hqp
      revert this
      cases pc q <;> simp [counted, resting]
    · rw [h.idle q hq]; rfl
  have hcalm := h.calm
  constructor
  · intro q hq; rw [update_ne _ _ (by omega)]; exact h.idle q hq
  · rw [waiting_update hp, hl, h.count]; simp [counted]
  · intro he
    have := hcalm he p
    rw [hl] at this; cases this
  · intro q r hq hr
    have ho := h.one
    have hpe : evicting (pc p) = true := by rw [hl]; rfl
    simp only [update] at hq hr
    split at hq <;> split at hr
    · omega
    · next e _ => rw [e]; exact ho p r hpe hr
    · next e => rw [e]; exact ho q p hq hpe
    · exact ho q r hq hr
  · intro q r hq hr
    have hqp : q = p := by
      simp only [update] at hq
      split at hq
      · assumption
      · next e => exact h.one q p (sorting_evicting hq) (by rw [hl]; rfl)
    rw [update_ne _ _ (by omega)]
    exact hrest r (by omega)

/-! The table when every fingerprint has the same home. Slot `k` is the cell at `wrap k n`, and
fingerprints only use the slots `0` to `m - 1`. -/

/-- No eviction sorts the table: positive cells come first, no fingerprint occurs twice, and the
marked ones are on disk. -/
structure Quiet (n m : Int) (ex : List Int) (h : Int → Bool) (t : Int → Option Int) : Prop where
  dom : ∀ i, t i ≠ none → ∃ k, 0 ≤ k ∧ k < m ∧ i = wrap k n
  inj : ∀ i j f g, t i = some f → t j = some g → f = g ∨ f = -g → i = j
  val : ∀ i g, t i = some g → (h g = true ∧ g ∉ ex) ∨ (g < 0 ∧ -g ∈ ex)
  pre : ∀ j k g, 0 ≤ j → j < k → k < m → t (wrap k n) = some g → 0 < g →
    ∃ f, t (wrap j n) = some f ∧ 0 < f
  all : ∀ f, h f = true → f ∈ ex ∨ ∃ i, t i = some f

/-- Every slot holds a fingerprint that is not on disk, and none occurs twice. -/
structure Full (n m : Int) (ex : List Int) (h : Int → Bool) (t : Int → Option Int) : Prop where
  dom : ∀ i, t i ≠ none ↔ ∃ k, 0 ≤ k ∧ k < m ∧ i = wrap k n
  val : ∀ i g, t i = some g → h g = true ∧ g ∉ ex
  inj : ∀ i j g, t i = some g → t j = some g → i = j
  all : ∀ f, h f = true → f ∈ ex ∨ ∃ i, t i = some f

/-- The slots `0` to `u` ascend. -/
def Ascend (n m : Int) (t : Int → Option Int) (u : Int) : Prop :=
  ∀ j k f g, 0 ≤ j → j < k → k < m → k ≤ u → t (wrap j n) = some f → t (wrap k n) = some g → f < g

/-- The slots `0` to `u` ascend except for slot `o`, which is less than the ones after it. -/
def Around (n m : Int) (t : Int → Option Int) (u o : Int) : Prop :=
  (∀ j k f g, 0 ≤ j → j < k → k < m → k ≤ u → j ≠ o → k ≠ o →
    t (wrap j n) = some f → t (wrap k n) = some g → f < g) ∧
  ∀ k f g, 0 ≤ o → o < k → k < m → k ≤ u → t (wrap o n) = some f → t (wrap k n) = some g → f < g

/-- The slots before `e - n` are flushed, and the ones from there on ascend above the flushed. -/
structure Flushing (n m : Int) (ex new : List Int) (h : Int → Bool) (t : Int → Option Int)
    (e : Int) : Prop where
  range : 1 ≤ e ∧ e ≤ n + m + 1
  dom : ∀ i, t i ≠ none → ∃ k, 0 ≤ k ∧ k < m ∧ i = wrap k n
  inj : ∀ i j f g, t i = some f → t j = some g → f = g ∨ f = -g → i = j
  out : ∀ k g, 0 ≤ k → k < m → k < e - n → t (wrap k n) = some g → g < 0 ∧ -g ∈ new
  left : ∀ k g, 0 ≤ k → k < m → e - n ≤ k → t (wrap k n) = some g →
    h g = true ∧ g ∉ ex ∧ largest new < g
  asc : ∀ j k f g, 0 ≤ j → j < k → k < m → e - n ≤ j → t (wrap j n) = some f →
    t (wrap k n) = some g → f < g
  hist : ∀ f ∈ new, h f = true
  top : ∀ f ∈ new, f ≤ largest new
  old : ∀ f ∈ ex, f ≤ largest new → f ∈ new
  all : ∀ f, h f = true → f ∈ ex ∨ (∃ i, t i = some f) ∨ ∃ i, t i = some (-f)

theorem Full.swap {n m : Int} {ex : List Int} {h : Int → Bool} {t : Int → Option Int}
    (H : Full n m ex h t) {a b : Int} (hab : a ≠ b) (ha : t a ≠ none) (hb : t b ≠ none) :
    Full n m ex h (update (update t a (t b)) b (t a)) := by
  have hd := H.dom; have hv := H.val; have hi := H.inj; have hl := H.all
  have key : ∀ i, update (update t a (t b)) b (t a) i =
      if i = a then t b else if i = b then t a else t i := by
    intro i; simp only [update]; grind
  constructor
  · intro i; rw [key, ← hd i]; split
    · next e => subst e; simp [ha, hb]
    · split
      · next e => subst e; simp [ha, hb]
      · rfl
  · intro i g; rw [key]; split
    · exact hv b g
    · split
      · exact hv a g
      · exact hv i g
  · intro i j g; rw [key, key]
    have := hi a b g; have := hi a j g; have := hi b j g
    have := hi i a g; have := hi i b g; have := hi i j g; have := hi b a g
    grind
  · intro f hf
    rcases hl f hf with h1 | ⟨i, h1⟩
    · exact Or.inl h1
    · right
      by_cases e1 : i = a
      · refine ⟨b, ?_⟩; rw [key]; subst e1; simp [Ne.symm hab, h1]
      · by_cases e2 : i = b
        · refine ⟨a, ?_⟩; rw [key]; subst e2; simp [h1]
        · refine ⟨i, ?_⟩; rw [key]; simp [e1, e2, h1]

/-! The comparison of the sort -/

theorem compare_some {c : Constants} {a b : Cell} {i j : Int} (h : c.compare a i b j ≤ -1) :
    ∃ f g, a = some f ∧ b = some g := by
  unfold Constants.compare at h
  split at h
  · exact ⟨_, _, rfl, rfl⟩
  · omega

theorem compare_slots {c : Constants} (hn : 0 < c.size)
    (hx : ∀ f i, c.idx f i = wrap i c.size) {f g x y : Int} (hf : f ∈ c.fps) (hg : g ∈ c.fps)
    (h0 : 0 ≤ y) (h1 : y < x) (h2 : x < c.size) :
    c.compare (some f) (wrap x c.size) (some g) (wrap y c.size) ≤ -1 ↔ f < g := by
  have e1 : wrap x c.size = x := wrap_of_pos (by omega) (by omega)
  have w1 : c.wrapped f x := by
    unfold Constants.wrapped
    rw [hx, wrap_zero, e1]; exact h2
  rcases Int.lt_or_eq_of_le h0 with hy | hy
  · have e2 : wrap y c.size = y := wrap_of_pos (by omega) (by omega)
    have w2 : c.wrapped g y := by
      unfold Constants.wrapped
      rw [hx, wrap_zero, e2]; omega
    rw [e1, e2]
    simp only [Constants.compare, if_pos (And.intro hf hg), w1, w2, h1, true_and, if_true]
    by_cases hfg : f < g <;> simp [hfg]
  · subst hy
    have e2 : wrap c.size c.size = c.size := wrap_of_pos (by omega) (by omega)
    have w2 : ¬ c.wrapped g c.size := by
      unfold Constants.wrapped
      rw [hx, wrap_zero, e2]; omega
    have n1 : ¬ c.size < x := by omega
    rw [e1, wrap_zero]
    simp only [Constants.compare, if_pos (And.intro hf hg), w1, w2, h2, n1, true_and, false_and,
      iff_false, not_true, if_false]
    by_cases hfg : f < g <;> simp [hfg]

/-! One step of the inner loop of the sort: `t` is the table, `x` the value in hand and `d + 1`
the hole it goes to -/

def fill (n : Int) (t : Int → Option Int) (d : Int) (x : Option Int) : Int → Option Int :=
  update t (wrap (d + 1) n) x

structure Inner (c : Constants) (ex : List Int) (h : Int → Bool) (t : Int → Option Int)
    (e d : Int) (x : Option Int) : Prop where
  outer : 1 ≤ e ∧ e ≤ c.size + c.limit
  range : 0 ≤ d ∧ d ≤ e
  full : Full c.size c.limit ex h (fill c.size t d x)
  sorted : c.size ≤ e → c.size ≤ d + 1 ∧
    Around c.size c.limit (fill c.size t d x) (e + 1 - c.size) (d + 1 - c.size)

/-- The constants of this part. -/
structure Flat (c : Constants) : Prop where
  size : 0 < c.size
  limit : 0 ≤ c.limit
  half : 2 * c.limit ≤ c.size
  idx : c.limit = 0 ∨ ∀ f i, c.idx f i = wrap i c.size

theorem Inner.start {c : Constants} (hc : Flat c) {ex : List Int} {h : Int → Bool}
    {t : Int → Option Int} {e : Int} (h1 : 1 ≤ e) (h2 : e ≤ c.size + c.limit)
    (hf : Full c.size c.limit ex h t) (ha : Ascend c.size c.limit t (e - c.size)) :
    Inner c ex h t e e (t (wrap (e + 1) c.size)) := by
  have hfill : fill c.size t e (t (wrap (e + 1) c.size)) = t := by
    funext i; simp only [fill, update]; grind
  constructor
  · exact ⟨h1, h2⟩
  · omega
  · rw [hfill]; exact hf
  · intro hn
    rw [hfill]
    refine ⟨by omega, ?_, ?_⟩
    · intro j k f g a1 a2 a3 a4 _ a6
      exact ha j k f g a1 a2 a3 (by omega)
    · intro k f g _ a2 _ a4; omega

theorem wrap_succ_ne {n : Int} (hn : 2 ≤ n) (d : Int) : wrap d n ≠ wrap (d + 1) n := by
  intro h
  have := wrap_inj (by omega) h (by omega) (by omega)
  omega

/-- The cell below the hole is in the window, so it is above the start in the second pass. -/
theorem Inner.below {c : Constants} (hc : Flat c) {ex : List Int} {h : Int → Bool}
    {t : Int → Option Int} {e d g : Int} {x : Option Int} (H : Inner c ex h t e d x)
    (hg : t (wrap d c.size) = some g) (hx : x ≠ none) :
    2 ≤ c.size ∧ fill c.size t d x (wrap d c.size) = some g ∧
      (c.size ≤ e → c.size ≤ d ∧ d < c.size + c.limit) := by
  have h1 := hc.size; have h2 := hc.half; have h3 := hc.limit
  have hh : fill c.size t d x (wrap (d + 1) c.size) = x := by simp [fill]
  obtain ⟨k, k1, k2, _⟩ := (H.full.dom (wrap (d + 1) c.size)).1 (by rw [hh]; exact hx)
  have hn : 2 ≤ c.size := by omega
  have hv : fill c.size t d x (wrap d c.size) = some g := by
    rw [fill, update_ne _ _ (wrap_succ_ne hn d)]; exact hg
  refine ⟨hn, hv, ?_⟩
  intro he
  have hd := (H.sorted he).1
  have ho := H.outer; have hr := H.range
  obtain ⟨j, j1, j2, j3⟩ := (H.full.dom (wrap d c.size)).1 (by rw [hv]; simp)
  rcases Int.lt_or_eq_of_le hd with hd | hd
  · rw [← wrap_sub] at j3
    have := wrap_inj h1 j3 (by omega) (by omega)
    omega
  · have := wrap_inj h1 j3 (by omega) (by omega)
    omega

theorem Inner.shift {c : Constants} (hc : Flat c) {ex : List Int} {h : Int → Bool}
    (hh : ∀ f, h f = true → f ∈ c.fps) {t : Int → Option Int} {e d : Int} {x : Option Int}
    (H : Inner c ex h t e d x)
    (hle : c.compare x (wrap (e + 1) c.size) (t (wrap d c.size)) (wrap d c.size) ≤ -1) :
    Full c.size c.limit ex h
        (fill c.size (update t (wrap (d + 1) c.size) (t (wrap d c.size))) (d - 1) x) ∧
      (c.size ≤ e → c.size ≤ d ∧
        Around c.size c.limit
          (fill c.size (update t (wrap (d + 1) c.size) (t (wrap d c.size))) (d - 1) x)
          (e + 1 - c.size) (d - c.size)) := by
  obtain ⟨f, g, hx, hg⟩ := compare_some hle
  obtain ⟨hn, hv, hd⟩ := H.below hc hg (by rw [hx]; simp)
  have hne := wrap_succ_ne hn d
  have ho : fill c.size t d x (wrap (d + 1) c.size) = x := by simp [fill]
  have hnew : fill c.size (update t (wrap (d + 1) c.size) (t (wrap d c.size))) (d - 1) x =
      update (update (fill c.size t d x) (wrap (d + 1) c.size)
        (fill c.size t d x (wrap d c.size))) (wrap d c.size)
        (fill c.size t d x (wrap (d + 1) c.size)) := by
    rw [ho, hv, ← hg]
    have : d - 1 + 1 = d := by omega
    simp only [fill, this]
    funext i; simp only [update]; grind
  have hs := H.full.swap (Ne.symm hne) (by rw [ho, hx]; simp) (by rw [hv]; simp)
  rw [hnew]
  refine ⟨hs, ?_⟩
  intro he
  obtain ⟨hdn, hdm⟩ := hd he
  refine ⟨hdn, ?_⟩
  have h1 := hc.size; have h2 := hc.half; have h3 := hc.limit
  have r1 := H.outer; have r2 := H.range
  obtain ⟨_, s1, s2⟩ := H.sorted he
  have hfull := H.full
  generalize hV : fill c.size t d x = V at *
  have p1 : wrap (d + 1) c.size = wrap (d + 1 - c.size) c.size := (wrap_sub _ _).symm
  have p2 : wrap d c.size = wrap (d - c.size) c.size := (wrap_sub _ _).symm
  have p3 : wrap (e + 1) c.size = wrap (e + 1 - c.size) c.size := (wrap_sub _ _).symm
  have hlt : 2 ≤ c.limit → f < g := by
    intro hl
    have hidx := hc.idx.resolve_left (by omega)
    rw [hx, hg, p3, p2] at hle
    refine (compare_slots h1 hidx (hh f ?_) (hh g ?_) ?_ ?_ ?_).1 hle
    · exact (hfull.val _ f (by rw [ho, hx])).1
    · exact (hfull.val _ g hv).1
    · omega
    · omega
    · omega
  have look : ∀ k, 0 ≤ k → k < c.limit →
      update (update V (wrap (d + 1) c.size) (V (wrap d c.size))) (wrap d c.size)
        (V (wrap (d + 1) c.size)) (wrap k c.size) =
      if k = d - c.size then some f else if k = d + 1 - c.size then some g
        else V (wrap k c.size) := by
    intro k k1 k2
    have q1 : wrap k c.size = wrap d c.size ↔ k = d - c.size := by
      constructor
      · intro q; rw [p2] at q; exact wrap_inj h1 q (by omega) (by omega)
      · intro q; rw [q, ← p2]
    have q2 : wrap k c.size = wrap (d + 1) c.size ↔ k = d + 1 - c.size := by
      constructor
      · intro q; rw [p1] at q; exact wrap_inj h1 q (by omega) (by omega)
      · intro q; rw [q, ← p1]
    simp only [update, q1, q2, ho, hx, hv]
  constructor
  · intro j k f' g' a1 a2 a3 a4 a5 a6
    rw [look j a1 (by omega), look k (by omega) a3, if_neg a5, if_neg a6]
    have b1 := s1 j k f' g' a1 a2 a3 a4
    have b2 := s1 j (d - c.size) f' g a1
    have b3 := s1 (d - c.size) k g g' (by omega)
    rw [← p2, hv] at b2 b3
    split <;> split <;> intro c1 c2
    · omega
    · cases c1; exact b3 (by omega) a3 a4 (by omega) (by omega) rfl c2
    · cases c2; exact b2 (by omega) (by omega) (by omega) (by omega) (by omega) c1 rfl
    · exact b1 (by omega) (by omega) c1 c2
  · intro k f' g' a1 a2 a3 a4
    rw [look _ a1 (by omega), look k (by omega) a3, if_pos rfl, if_neg (by omega)]
    have b := s2 k f g' (by omega)
    rw [← p1, ho, hx] at b
    intro c1 c2
    cases c1
    split at c2
    · cases c2; exact hlt (by omega)
    · exact b (by omega) a3 a4 rfl c2

theorem Inner.stop {c : Constants} (hc : Flat c) {ex : List Int} {h : Int → Bool}
    (hh : ∀ f, h f = true → f ∈ c.fps) {t : Int → Option Int} {e d : Int} {x : Option Int}
    (H : Inner c ex h t e d x)
    (hle : ¬ c.compare x (wrap (e + 1) c.size) (t (wrap d c.size)) (wrap d c.size) ≤ -1) :
    Ascend c.size c.limit (fill c.size t d x) (e + 1 - c.size) := by
  intro j k f g a1 a2 a3 a4 c1 c2
  have h1 := hc.size; have h2 := hc.half; have h3 := hc.limit
  have r1 := H.outer; have r2 := H.range
  have he : c.size ≤ e := by omega
  obtain ⟨hd, s1, s2⟩ := H.sorted he
  have p1 : wrap (d + 1) c.size = wrap (d + 1 - c.size) c.size := (wrap_sub _ _).symm
  have p2 : wrap d c.size = wrap (d - c.size) c.size := (wrap_sub _ _).symm
  have p3 : wrap (e + 1) c.size = wrap (e + 1 - c.size) c.size := (wrap_sub _ _).symm
  by_cases q1 : j = d + 1 - c.size
  · subst q1; exact s2 k f g a1 a2 a3 a4 c1 c2
  · by_cases q2 : k = d + 1 - c.size
    · subst q2
      have ho : fill c.size t d x (wrap (d + 1 - c.size) c.size) = x := by
        rw [← p1]; simp [fill]
      have hxg : x = some g := by rw [← ho]; exact c2
      have hw : fill c.size t d x (wrap (d - c.size) c.size) ≠ none :=
        (H.full.dom _).2 ⟨d - c.size, by omega, by omega, rfl⟩
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hw
      have hne := wrap_succ_ne (show 2 ≤ c.size by omega) d
      have ht : t (wrap d c.size) = some v := by
        rw [← hv, ← p2, fill, update_ne _ _ hne]
      have hidx := hc.idx.resolve_left (by omega)
      have hvg : ¬ g < v := by
        intro hlt
        apply hle
        rw [hxg, ht, p3, p2]
        refine (compare_slots h1 hidx (hh g ?_) (hh v ?_) ?_ ?_ ?_).2 hlt
        · exact (H.full.val _ g c2).1
        · exact (H.full.val _ v hv).1
        · omega
        · omega
        · omega
      have hvn : v ≠ g := by
        intro q; subst q
        have := wrap_inj h1 (H.full.inj _ _ v hv c2) (by omega) (by omega)
        omega
      by_cases q3 : j = d - c.size
      · subst q3; rw [hv] at c1; cases c1; omega
      · have := s1 j (d - c.size) f v a1 (by omega) (by omega) (by omega) q1 (by omega) c1 hv
        omega
    · exact s1 j k f g a1 a2 a3 a4 q1 q2 c1 c2

/-! The lists on disk -/

theorem int_lt_or_ge (a b : Int) : a < b ∨ b ≤ a := by omega

theorem largest_append (l : List Int) (f : Int) : largest (l ++ [f]) = f := by simp [largest]

theorem mem_smaller {old new : List Int} {f g : Int} :
    g ∈ smaller old new f ↔ g ∈ old ∧ g < f ∧ largest new < g := by
  simp [smaller]

theorem mem_merge {old new : List Int} {g : Int} (h : ∀ f ∈ old, f ≤ largest new → f ∈ new) :
    g ∈ new ++ larger old new ↔ g ∈ new ∨ g ∈ old := by
  unfold larger
  split
  · next e => subst e; simp
  · simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (a | a)
      · exact Or.inl a
      · exact Or.inr a.1
    · rintro (a | a)
      · exact Or.inl a
      · rcases int_lt_or_ge (largest new) g with b | b
        · exact Or.inr ⟨a, b⟩
        · exact Or.inl (h g a b)

/-! From one phase of the table to the next -/

theorem Quiet.toFull {n m : Int} {ex : List Int} {h : Int → Bool} {t : Int → Option Int}
    (H : Quiet n m ex h t)
    (hp : ∀ k, 0 ≤ k → k < m → ∃ g, t (wrap k n) = some g ∧ 0 < g) : Full n m ex h t := by
  constructor
  · intro i
    refine ⟨H.dom i, ?_⟩
    rintro ⟨k, k1, k2, rfl⟩
    obtain ⟨g, hg, _⟩ := hp k k1 k2
    rw [hg]; simp
  · intro i g hg
    obtain ⟨k, k1, k2, rfl⟩ := H.dom i (by rw [hg]; simp)
    obtain ⟨g', hg', hpos⟩ := hp k k1 k2
    rw [hg] at hg'; cases hg'
    rcases H.val _ g hg with a | a
    · exact a
    · omega
  · intro i j g hi hj
    exact H.inj i j g g hi hj (Or.inl rfl)
  · exact H.all

/-- A writer puts its fingerprint in the first slot that no other fingerprint holds. -/
theorem Quiet.insert {n m : Int} (hn : 0 < n) (hmn : m ≤ n) {ex : List Int} {h : Int → Bool}
    {t : Int → Option Int} (hh : ∀ f, h f = true → 0 < f) (H : Quiet n m ex h t) {i f : Int}
    (i0 : 0 ≤ i) (i1 : i < m) (hf : 0 < f) (hx : f ∉ ex)
    (hfree : ∀ g, t (wrap i n) = some g → g < 0)
    (hbelow : ∀ k, 0 ≤ k → k < i → ∃ g, t (wrap k n) = some g ∧ 0 < g ∧ g ≠ f) :
    Quiet n m ex (update h f true) (update t (wrap i n) (some f)) := by
  have hslot : ∀ k, 0 ≤ k → k < m → wrap k n = wrap i n → k = i := by
    intro k k0 k1 e; exact wrap_inj hn e (by omega) (by omega)
  have hnew : ∀ j g, t j = some g → g = f ∨ g = -f → False := by
    intro j g hj hg
    obtain ⟨k, k0, k1, rfl⟩ := H.dom j (by rw [hj]; simp)
    rcases hg with hg | hg
    · subst hg
      rcases Int.lt_trichotomy k i with a | a | a
      · obtain ⟨g', b1, _, b3⟩ := hbelow k k0 a
        rw [hj] at b1; cases b1; exact b3 rfl
      · subst a; have := hfree _ hj; omega
      · obtain ⟨g', b1, b2⟩ := H.pre i k _ i0 a k1 hj hf
        have := hfree _ b1; omega
    · rcases H.val _ g hj with a | a
      · have := hh g a.1; omega
      · rw [hg, Int.neg_neg] at a; exact hx a.2
  constructor
  · intro j hj
    simp only [update] at hj
    split at hj
    · next e => exact ⟨i, i0, i1, e⟩
    · exact H.dom j hj
  · intro a b x y ha hb hxy
    have hold := H.inj a b x y
    simp only [update] at ha hb
    split at ha <;> split at hb
    · omega
    · cases ha
      exact (hnew b y hb (by omega)).elim
    · cases hb
      exact (hnew a x ha (by omega)).elim
    · exact hold ha hb hxy
  · intro j g hj
    simp only [update] at hj ⊢
    split at hj
    · cases hj; left; simp [hx]
    · rcases H.val j g hj with a | a
      · left; refine ⟨?_, a.2⟩; split
        · rfl
        · exact a.1
      · exact Or.inr a
  · intro j k g j0 jk km hk hg
    simp only [update] at hk ⊢
    split at hk
    · next e =>
      have := hslot k (by omega) km e
      subst this
      obtain ⟨g', b1, b2, _⟩ := hbelow j j0 jk
      rw [if_neg (by intro e'; have := hslot j j0 (by omega) e'; omega)]
      exact ⟨g', b1, b2⟩
    · split
      · exact ⟨f, rfl, hf⟩
      · exact H.pre j k g j0 jk km hk hg
  · intro g hg
    simp only [update] at hg
    split at hg
    · next e => subst e; right; exact ⟨wrap i n, by simp⟩
    · rcases H.all g hg with a | ⟨j, a⟩
      · exact Or.inl a
      · right
        refine ⟨j, ?_⟩
        rw [update_ne]
        · exact a
        · intro e; subst e
          have := hfree _ a; have := hh g hg; omega

theorem Flushing.start {n m : Int} (hn : 0 < n) (hm : 0 ≤ m) {ex : List Int} {h : Int → Bool}
    {t : Int → Option Int} (hh : ∀ f, h f = true → 0 < f) (hx : ∀ f ∈ ex, h f = true)
    (H : Full n m ex h t) {u : Int} (hu : m ≤ u + 1) (ha : Ascend n m t u) :
    Flushing n m ex [] h t 1 := by
  constructor
  · omega
  · intro i; exact (H.dom i).1
  · intro i j f g hi hj hfg
    have a := hh f (H.val _ _ hi).1
    have b := hh g (H.val _ _ hj).1
    have : f = g := by omega
    subst this
    exact H.inj i j f hi hj
  · intro k g _ _ _; omega
  · intro k g _ _ _ hg
    have a := H.val _ _ hg
    exact ⟨a.1, a.2, hh g a.1⟩
  · intro j k f g j0 jk km _ hj hk
    exact ha j k f g j0 jk km (by omega) hj hk
  · simp
  · simp
  · intro f hf hl
    have a := hh f (hx f hf)
    have : @Eq Int (largest []) 0 := rfl
    omega
  · intro f hf
    rcases H.all f hf with a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)

/-- The pass goes over a cell that it leaves as it is. -/
theorem Flushing.skip {n m : Int} {ex new : List Int} {h : Int → Bool} {t : Int → Option Int}
    {e : Int} (H : Flushing n m ex new h t e) (he : e ≤ n + m)
    (hc : e < n ∨ t (wrap e n) = none) : Flushing n m ex new h t (e + 1) := by
  have hr := H.range
  constructor
  · omega
  · exact H.dom
  · exact H.inj
  · intro k g k0 k1 k2 hk
    rcases int_lt_or_ge k (e - n) with a | a
    · exact H.out k g k0 k1 a hk
    · have : k = e - n := by omega
      subst this
      rw [wrap_sub] at hk
      rcases hc with hc | hc
      · omega
      · rw [hc] at hk; cases hk
  · intro k g k0 k1 k2 hk; exact H.left k g k0 k1 (by omega) hk
  · intro j k f g j0 jk km je hj hk; exact H.asc j k f g j0 jk km (by omega) hj hk
  · exact H.hist
  · exact H.top
  · exact H.old
  · exact H.all

/-- The pass marks a cell and moves its fingerprint to the new file. -/
theorem Flushing.mark {n m : Int} (hn : 0 < n) (hmn : m < n) {ex new : List Int}
    {h : Int → Bool} {t : Int → Option Int} (hh : ∀ f, h f = true → 0 < f)
    (hx : ∀ f ∈ ex, h f = true) {e g : Int} (H : Flushing n m ex new h t e) (he : e ≤ n + m)
    (hne : n ≤ e) (hg : t (wrap e n) = some g) :
    Flushing n m ex (new ++ smaller ex new g ++ [g]) h (update t (wrap e n) (some (-g)))
      (e + 1) := by
  have hr := H.range
  have he' : wrap (e - n) n = wrap e n := wrap_sub _ _
  have hem : e - n < m := by
    obtain ⟨k, k0, k1, k2⟩ := H.dom _ (by rw [hg]; simp)
    rw [← he'] at k2
    have := wrap_inj hn k2 (by omega) (by omega)
    omega
  have hslot : ∀ k, 0 ≤ k → k < m → wrap k n = wrap e n → k = e - n := by
    intro k k0 k1 q; rw [← he'] at q; exact wrap_inj hn q (by omega) (by omega)
  have hg0 := H.left (e - n) g (by omega) hem (Int.le_refl _) (by rw [he']; exact hg)
  have hgp := hh g hg0.1
  have hgl : @LT.lt Int _ (largest new) g := hg0.2.2
  have hmem : ∀ f, f ∈ new ++ smaller ex new g ++ [g] ↔
      f ∈ new ∨ (f ∈ ex ∧ f < g ∧ largest new < f) ∨ f = g := by
    intro f
    rw [List.mem_append, List.mem_append, mem_smaller, List.mem_singleton, or_assoc]
  constructor
  · omega
  · intro i hi
    simp only [update] at hi
    split at hi
    · next q => subst q; exact H.dom _ (by rw [hg]; simp)
    · exact H.dom i hi
  · intro i j a b hi hj hab
    have o1 := H.inj i j a b
    have o2 := H.inj (wrap e n) j g b hg
    have o3 := H.inj i (wrap e n) a g
    simp only [update] at hi hj
    split at hi <;> split at hj
    · omega
    · next q _ => cases hi; rw [q]; exact o2 hj (by omega)
    · next q => cases hj; rw [q]; exact o3 hi hg (by omega)
    · exact o1 hi hj hab
  · intro k a k0 k1 k2 hk
    simp only [update] at hk
    rw [hmem]
    split at hk
    · cases hk
      refine ⟨by omega, Or.inr (Or.inr (Int.neg_neg g))⟩
    · next q =>
      have hke : k ≠ e - n := by intro r; subst r; exact q he'
      have := H.out k a k0 k1 (by omega) hk
      exact ⟨this.1, Or.inl this.2⟩
  · intro k a k0 k1 k2 hk
    rw [update_ne _ _ (by intro q; have := hslot k k0 k1 q; omega)] at hk
    have b := H.left k a k0 k1 (by omega) hk
    rw [largest_append]
    exact ⟨b.1, b.2.1, H.asc (e - n) k g a (by omega) (by omega) k1 (Int.le_refl _)
      (by rw [he']; exact hg) hk⟩
  · intro j k a b j0 jk km je hj hk
    rw [update_ne _ _ (by intro q; have := hslot j j0 (by omega) q; omega)] at hj
    rw [update_ne _ _ (by intro q; have := hslot k (by omega) km q; omega)] at hk
    exact H.asc j k a b j0 jk km (by omega) hj hk
  · intro f hf
    rcases (hmem f).1 hf with a | a | a
    · exact H.hist f a
    · exact hx f a.1
    · subst a; exact hg0.1
  · intro f hf
    rw [largest_append]
    rcases (hmem f).1 hf with a | a | a
    · have := H.top f a; omega
    · omega
    · omega
  · intro f hf hl
    rw [largest_append] at hl
    rw [hmem]
    rcases int_lt_or_ge (largest new) f with a | a
    · by_cases q : f = g
      · exact Or.inr (Or.inr q)
      · exact Or.inr (Or.inl ⟨hf, by omega, a⟩)
    · exact Or.inl (H.old f hf a)
  · intro f hf
    have hfp := hh f hf
    rcases H.all f hf with a | ⟨i, a⟩ | ⟨i, a⟩
    · exact Or.inl a
    · by_cases q : i = wrap e n
      · subst q; rw [hg] at a; cases a
        exact Or.inr (Or.inr ⟨wrap e n, by simp⟩)
      · exact Or.inr (Or.inl ⟨i, by rw [update_ne _ _ q]; exact a⟩)
    · by_cases q : i = wrap e n
      · subst q; rw [hg] at a; cases a; omega
      · exact Or.inr (Or.inr ⟨i, by rw [update_ne _ _ q]; exact a⟩)

/-- After the pass, every fingerprint of the table is on disk. -/
theorem Flushing.finish {n m : Int} {ex new : List Int} {h : Int → Bool} {t : Int → Option Int}
    (hh : ∀ f, h f = true → 0 < f) (hx : ∀ f ∈ ex, h f = true) {e : Int}
    (H : Flushing n m ex new h t e) (he : n + m < e) :
    Quiet n m (new ++ larger ex new) h t ∧ ∀ f ∈ new ++ larger ex new, h f = true := by
  have hmem := fun g => mem_merge (g := g) H.old
  have hneg : ∀ i g, t i = some g → g < 0 ∧ -g ∈ new := by
    intro i g hg
    obtain ⟨k, k0, k1, rfl⟩ := H.dom i (by rw [hg]; simp)
    exact H.out k g k0 k1 (by omega) hg
  constructor
  · constructor
    · exact H.dom
    · exact H.inj
    · intro i g hg
      have := hneg i g hg
      exact Or.inr ⟨this.1, (hmem _).2 (Or.inl this.2)⟩
    · intro j k g _ _ _ hg hpos
      have := hneg _ g hg; omega
    · intro f hf
      left
      rw [hmem]
      rcases H.all f hf with a | ⟨i, a⟩ | ⟨i, a⟩
      · exact Or.inr a
      · have := hneg i f a; have := hh f hf; omega
      · have := hneg i _ a; rw [Int.neg_neg] at this; exact Or.inl this.2
  · intro f hf
    rcases (hmem f).1 hf with a | a
    · exact H.hist f a
    · exact hx f a

/-! Every fingerprint has the same home: the invariant of the whole machine -/

def Taken (n : Int) (t : Int → Option Int) (f k : Int) : Prop :=
  ∃ g, t (wrap k n) = some g ∧ 0 < g ∧ g ≠ f

/-- What a writer at location `l` knows. -/
def Working (c : Constants) (t : Int → Option Int) (ex new : List Int) (h : Int → Bool)
    (l : Location) (f i : Int) (x : Option Int) (e d : Int) (lo : Option Int) : Prop :=
  match l with
  | .chkSnc => i = 0 ∧ x = some c.limit
  | .cntns => 0 ≤ i ∧ i ≤ c.limit ∧ ∃ m, x = some m ∧ 0 ≤ m ∧ m ≤ c.limit ∧
      (m < i ∨ m = c.limit) ∧ ∀ k, 0 ≤ k → k < m → k < i → Taken c.size t f k
  | .onSnc => ∃ m, x = some m ∧ 0 ≤ m ∧ m ≤ c.limit ∧
      ∀ k, 0 ≤ k → k < m → Taken c.size t f k
  | .insrt => f ∉ ex ∧ 0 ≤ i ∧ i ≤ c.limit ∧ ∀ k, 0 ≤ k → k < i → Taken c.size t f k
  | .isMth => f ∉ ex ∧ 0 ≤ i ∧ i < c.limit ∧ (∀ k, 0 ≤ k → k < i → Taken c.size t f k) ∧
      ∃ g, t (wrap i c.size) = some g ∧ 0 < g
  | .cas => f ∉ ex ∧ 0 ≤ i ∧ i < c.limit ∧ (∀ k, 0 ≤ k → k < i → Taken c.size t f k) ∧
      ∀ g, x = some g → g < 0
  | .tryEv | .waitIns => ∀ k, 0 ≤ k → k < c.limit → ∃ g, t (wrap k c.size) = some g ∧ 0 < g
  | .strIns => new = [] ∧ d = e ∧ 1 ≤ e ∧ e ≤ c.size + c.limit + 1 ∧
      Full c.size c.limit ex h t ∧ Ascend c.size c.limit t (e - c.size)
  | .nestedIns => new = [] ∧ Inner c ex h t e d lo
  | .set => new = [] ∧ 1 ≤ e ∧ e ≤ c.size + c.limit ∧
      Full c.size c.limit ex h (fill c.size t d lo) ∧
      Ascend c.size c.limit (fill c.size t d lo) (e + 1 - c.size)
  | .flush => Flushing c.size c.limit ex new h t e
  | _ => True

theorem working_resting {c : Constants} {t : Int → Option Int} {ex new : List Int}
    {h : Int → Bool} {l : Location} {f i : Int} {x : Option Int} {e d : Int} {lo : Option Int}
    (hl : resting l = true) : Working c t ex new h l f i x e d lo := by
  cases l <;> first | trivial | cases hl

theorem Taken.put {n : Int} {t : Int → Option Int} {f k a : Int} {v : Option Int}
    (hfree : ∀ g, t a = some g → g < 0) (H : Taken n t f k) : Taken n (update t a v) f k := by
  obtain ⟨g, hg, h1, h2⟩ := H
  refine ⟨g, ?_, h1, h2⟩
  rw [update_ne]
  · exact hg
  · intro e; rw [e] at hg; have := hfree g hg; omega

/-- A write to a cell without a positive value keeps what the other writers know. -/
theorem working_put {c : Constants} {t : Int → Option Int} {ex new : List Int}
    {h h' : Int → Bool} {l : Location} {f i : Int} {x : Option Int} {e d : Int} {lo : Option Int}
    {a : Int} {v : Option Int} (hfree : ∀ g, t a = some g → g < 0) (hs : sorting l = false)
    (H : Working c t ex new h l f i x e d lo) :
    Working c (update t a v) ex new h' l f i x e d lo := by
  have keep : ∀ k g, t (wrap k c.size) = some g ∧ 0 < g →
      update t a v (wrap k c.size) = some g ∧ 0 < g := by
    rintro k g ⟨hg, h1⟩
    refine ⟨?_, h1⟩
    rw [update_ne]
    · exact hg
    · intro e; rw [e] at hg; have := hfree g hg; omega
  cases l with
  | chkSnc => exact H
  | cntns =>
    obtain ⟨i0, i1, m, hx, m0, m1, hm, hk⟩ := H
    exact ⟨i0, i1, m, hx, m0, m1, hm, fun k a1 a2 a3 => (hk k a1 a2 a3).put hfree⟩
  | onSnc =>
    obtain ⟨m, hx, m0, m1, hk⟩ := H
    exact ⟨m, hx, m0, m1, fun k a1 a2 => (hk k a1 a2).put hfree⟩
  | insrt =>
    obtain ⟨hx, i0, i1, hk⟩ := H
    exact ⟨hx, i0, i1, fun k a1 a2 => (hk k a1 a2).put hfree⟩
  | isMth =>
    obtain ⟨hx, i0, i1, hk, g, hg⟩ := H
    exact ⟨hx, i0, i1, fun k a1 a2 => (hk k a1 a2).put hfree, g, keep i g hg⟩
  | cas =>
    obtain ⟨hx, i0, i1, hk, hg⟩ := H
    exact ⟨hx, i0, i1, fun k a1 a2 => (hk k a1 a2).put hfree, hg⟩
  | tryEv => intro k k0 k1; obtain ⟨g, hg⟩ := H k k0 k1; exact ⟨g, keep k g hg⟩
  | waitIns => intro k k0 k1; obtain ⟨g, hg⟩ := H k k0 k1; exact ⟨g, keep k g hg⟩
  | _ => first | trivial | cases hs

structure Dense (s : State) : Prop where
  started : s.started = true
  valid : s.const.valid
  flat : Flat s.const
  ctrl : Ctrl s.const.writers s.evict s.waitCnt s.pc
  fps : ∀ f : Int, s.history f = true → f ∈ s.const.fps
  cell : ∀ i g : Int, s.table i = some g → s.history g = true ∨ s.history (-g) = true
  ext : ∀ f ∈ s.external, s.history f = true
  busy : ∀ p, s.pc p ≠ .pick → s.pc p ≠ .done → s.fp p ∈ s.const.fps
  low : ∀ (p : Nat) (f : Int), s.lo p = some f → f ∈ s.const.fps → s.history f = true
  frame : ∀ (p : Nat), ∀ r ∈ s.stack p, ∀ f : Int, r.lo = some f → f ∈ s.const.fps →
    s.history f = true
  quiet : (∀ p, sorting (s.pc p) = false) → s.newexternal = [] ∧
    Quiet s.const.size s.const.limit s.external s.history s.table
  writer : ∀ p, Working s.const s.table s.external s.newexternal s.history (s.pc p) (s.fp p)
    (s.index p) (s.expected p) (s.ei p) (s.ej p) (s.lo p)

theorem flat_of_valid {c : Constants} (h : c.valid)
    (hx : c.limit = 0 ∨ ∀ f i, c.idx f i = wrap i c.size) : Flat c :=
  ⟨h.1, h.2.1, h.2.2.1, hx⟩

theorem waiting_pick (w : Nat) : waiting (fun _ => .pick) w = 0 := by
  induction w with
  | zero => rfl
  | succ n ih => simp [waiting, ih, counted]

theorem Dense.begun {c : Constants} (h : c.valid)
    (hx : c.limit = 0 ∨ ∀ f i, c.idx f i = wrap i c.size) : Dense (begun c) := by
  constructor
  · rfl
  · exact h
  · exact flat_of_valid h hx
  · constructor
    · intro _ _; rfl
    · exact (waiting_pick _).symm
    · intro _ _; rfl
    · intro _ _ e; cases e
    · intro _ _ e; cases e
  · intro f e; cases e
  · intro i g e; cases e
  · intro f e; cases e
  · intro p e; exact absurd rfl e
  · intro p f e hf
    cases e
    have := fps_pos h hf; omega
  · intro p r e; cases e
  · intro _
    refine ⟨rfl, ?_⟩
    constructor
    · intro i e; exact absurd rfl e
    · intro i j f g e; cases e
    · intro i g e; cases e
    · intro j k g _ _ _ e; cases e
    · intro f e; cases e
  · intro p; trivial

theorem Dense.pos {s : State} (h : Dense s) (f : Int) (hf : s.history f = true) : 0 < f :=
  fps_pos h.valid (h.fps f hf)

theorem Dense.cell_fps {s : State} (h : Dense s) {i f : Int} (hc : s.table i = some f)
    (hf : f ∈ s.const.fps) : s.history f = true := by
  rcases h.cell i f hc with a | a
  · exact a
  · have := h.pos _ a; have := fps_pos h.valid hf; omega

/-- While a writer is busy with the table and does not sort, no writer sorts. -/
theorem Dense.still {s : State} (h : Dense s) {p : Nat} (h1 : resting (s.pc p) = false)
    (h2 : sorting (s.pc p) = false) : ∀ q, sorting (s.pc q) = false := by
  intro q
  rcases hq : sorting (s.pc q) with _ | _
  · rfl
  · have hne : p ≠ q := by intro e; subst e; rw [h2] at hq; cases hq
    rw [h.ctrl.busy q p hq hne] at h1; cases h1

theorem Dense.probe {s : State} (h : Dense s) {p : Nat} (hl : 0 < s.const.limit) :
    probe s p = wrap (s.index p) s.const.size :=
  (h.flat.idx.resolve_left (by omega)) _ _

/-- A step that only changes the variables of one writer. -/
theorem Dense.own {s s' : State} (h : Dense s) (p : Nat) (e1 : s'.started = s.started)
    (e2 : s'.const = s.const) (e3 : s'.table = s.table) (e4 : s'.external = s.external)
    (e5 : s'.newexternal = s.newexternal) (e6 : s'.history = s.history)
    (hq : ∀ q, q ≠ p → s'.pc q = s.pc q ∧ s'.fp q = s.fp q ∧ s'.index q = s.index q ∧
      s'.expected q = s.expected q ∧ s'.ei q = s.ei q ∧ s'.ej q = s.ej q ∧ s'.lo q = s.lo q ∧
      s'.stack q = s.stack q)
    (hc : Ctrl s.const.writers s'.evict s'.waitCnt s'.pc)
    (hb : s'.pc p ≠ .pick → s'.pc p ≠ .done → s'.fp p ∈ s.const.fps)
    (hl : ∀ f : Int, s'.lo p = some f → f ∈ s.const.fps → s.history f = true)
    (hr : ∀ r ∈ s'.stack p, ∀ f : Int, r.lo = some f → f ∈ s.const.fps → s.history f = true)
    (hs : sorting (s'.pc p) = false → sorting (s.pc p) = false)
    (hw : Working s.const s.table s.external s.newexternal s.history (s'.pc p) (s'.fp p)
      (s'.index p) (s'.expected p) (s'.ei p) (s'.ej p) (s'.lo p)) : Dense s' := by
  constructor
  · rw [e1]; exact h.started
  · rw [e2]; exact h.valid
  · rw [e2]; exact h.flat
  · rw [e2]; exact hc
  · rw [e2, e6]; exact h.fps
  · rw [e3, e6]; exact h.cell
  · rw [e4, e6]; exact h.ext
  · intro q
    rw [e2]
    by_cases hqp : q = p
    · subst hqp; exact hb
    · rw [(hq q hqp).1, (hq q hqp).2.1]; exact h.busy q
  · intro q
    rw [e2, e6]
    by_cases hqp : q = p
    · subst hqp; exact hl
    · rw [(hq q hqp).2.2.2.2.2.2.1]; exact h.low q
  · intro q
    rw [e2, e6]
    by_cases hqp : q = p
    · subst hqp; exact hr
    · rw [(hq q hqp).2.2.2.2.2.2.2]; exact h.frame q
  · intro hall
    rw [e2, e3, e4, e5, e6]
    refine h.quiet ?_
    intro q
    by_cases hqp : q = p
    · subst hqp; exact hs (hall q)
    · rw [← (hq q hqp).1]; exact hall q
  · intro q
    rw [e2, e3, e4, e5, e6]
    by_cases hqp : q = p
    · subst hqp; exact hw
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, _⟩ := hq q hqp
      rw [a1, a2, a3, a4, a5, a6, a7]; exact h.writer q

/-- A step of the writer that sorts and flushes the table. -/
theorem Dense.evictor {s s' : State} (h : Dense s) {p : Nat} (hp : sorting (s.pc p) = true)
    (e1 : s'.started = s.started) (e2 : s'.const = s.const) (e6 : s'.history = s.history)
    (hq : ∀ q, q ≠ p → s'.pc q = s.pc q ∧ s'.lo q = s.lo q)
    (hfp : s'.fp = s.fp) (hst : s'.stack = s.stack)
    (hc : Ctrl s.const.writers s'.evict s'.waitCnt s'.pc)
    (hcell : ∀ i g : Int, s'.table i = some g → s.history g = true ∨ s.history (-g) = true)
    (hext : ∀ f ∈ s'.external, s.history f = true)
    (hl : ∀ f : Int, s'.lo p = some f → f ∈ s.const.fps → s.history f = true)
    (hqt : sorting (s'.pc p) = false → s'.newexternal = [] ∧
      Quiet s.const.size s.const.limit s'.external s.history s'.table)
    (hw : Working s.const s'.table s'.external s'.newexternal s.history (s'.pc p) (s'.fp p)
      (s'.index p) (s'.expected p) (s'.ei p) (s'.ej p) (s'.lo p)) : Dense s' := by
  constructor
  · rw [e1]; exact h.started
  · rw [e2]; exact h.valid
  · rw [e2]; exact h.flat
  · rw [e2]; exact hc
  · rw [e2, e6]; exact h.fps
  · rw [e6]; exact hcell
  · rw [e6]; exact hext
  · intro q
    rw [e2, hfp]
    by_cases hqp : q = p
    · intro _ _
      subst hqp
      refine h.busy q ?_ ?_ <;> (intro e; rw [e] at hp; cases hp)
    · rw [(hq q hqp).1]; exact h.busy q
  · intro q
    rw [e2, e6]
    by_cases hqp : q = p
    · subst hqp; exact hl
    · rw [(hq q hqp).2]; exact h.low q
  · rw [e2, e6, hst]; exact h.frame
  · intro hall
    rw [e2, e6]
    exact hqt (hall p)
  · intro q
    rw [e2, e6]
    by_cases hqp : q = p
    · subst hqp; exact hw
    · refine working_resting ?_
      rw [(hq q hqp).1]; exact h.ctrl.busy p q hp hqp

/-! Each action keeps the invariant -/

theorem dense_pick {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat)
    (f : Int) : Dense (move s p (.pick q f)) := by
  simp only [OpenAddressing.move]
  split
  · next g =>
    refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
    · intro r hr; simp [goto, update, hr]
    · refine h.ctrl.go hp ?_ ?_ (Or.inl rfl) ?_
      · rw [g.1]; rfl
      · intro e; cases e
      · rw [g.1]; simp [goto, counted]
    · intro _ _; simpa [goto] using g.2.1
    · intro _; rw [g.1]; rfl
    · simp only [goto, update_self]; trivial
  · exact h

theorem dense_finish {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat) :
    Dense (move s p (.finish q)) := by
  simp only [OpenAddressing.move]
  split
  · next g =>
    refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
    · intro r hr; simp [goto, update, hr]
    · refine h.ctrl.go hp ?_ ?_ (Or.inl rfl) ?_
      · rw [g.1]; rfl
      · intro e; cases e
      · rw [g.1]; simp [goto, counted]
    · intro _ e; simp [goto] at e
    · intro _; rw [g.1]; rfl
    · simp only [goto, update_self]; trivial
  · exact h

theorem dense_put {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat) :
    Dense (move s p (.put q)) := by
  simp only [OpenAddressing.move]
  split
  · next g =>
    have hb := h.busy p (by rw [g]; simp) (by rw [g]; simp)
    refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
    · intro r hr; simp [goto, update, hr]
    · simp only [goto]
      rcases he : s.evict with _ | _
      · refine (he ▸ h.ctrl).go hp ?_ ?_ (Or.inr (Or.inr rfl)) ?_
        · rw [g]; rfl
        · intro e; cases e
        · rw [g]; simp [counted]
      · refine (he ▸ h.ctrl).go hp ?_ ?_ (Or.inl rfl) ?_
        · rw [g]; rfl
        · intro e; cases e
        · rw [g]; simp [counted]
    · intro _ _; exact hb
    · intro _; rw [g]; rfl
    · simp only [goto, update_self]
      rcases s.evict with _ | _
      · exact ⟨rfl, rfl⟩
      · trivial
  · exact h

theorem dense_waitEv {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat) :
    Dense (move s p (.waitEv q)) := by
  simp only [OpenAddressing.move]
  split
  · next g =>
    have hb := h.busy p (by rw [g.1]; simp) (by rw [g.1]; simp)
    refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
    · intro r hr; simp [goto, update, hr]
    · refine h.ctrl.go hp ?_ ?_ (Or.inl rfl) ?_
      · rw [g.1]; rfl
      · intro e; cases e
      · rw [g.1]; simp [goto, counted]
    · intro _ _; exact hb
    · intro _; rw [g.1]; rfl
    · simp only [goto, update_self]; trivial
  · exact h

theorem dense_endWEv {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat) :
    Dense (move s p (.endWEv q)) := by
  simp only [OpenAddressing.move]
  split
  · next g =>
    have hb := h.busy p (by rw [g]; simp) (by rw [g]; simp)
    refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
    · intro r hr; simp [goto, update, hr]
    · refine h.ctrl.go hp ?_ ?_ (Or.inl rfl) ?_
      · rw [g]; rfl
      · intro e; cases e
      · rw [g]; simp [goto, counted]
    · intro _ _; exact hb
    · intro _; rw [g]; rfl
    · simp only [goto, update_self]; trivial
  · exact h

theorem dense_chkSnc {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat) :
    Dense (move s p (.chkSnc q)) := by
  have hw := h.writer p
  simp only [OpenAddressing.move]
  split
  · next g =>
    have hb := h.busy p (by rw [g]; simp) (by rw [g]; simp)
    rw [g] at hw
    obtain ⟨hi, hx⟩ := hw
    have hl := h.flat.limit
    refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
    · intro r hr; simp [goto, update, hr]
    · simp only [goto]
      split
      · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
        · rw [g]; rfl
        · intro e; cases e
        · rw [g]; rfl
        · rw [g]; simp [counted]
      · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
        · rw [g]; rfl
        · intro e; cases e
        · rw [g]; rfl
        · rw [g]; simp [counted]
    · intro _ _; exact hb
    · intro _; rw [g]; rfl
    · simp only [goto, update_self]
      split
      · next he =>
        refine ⟨by rw [he]; simp, by omega, by omega, ?_⟩
        intro k k0 k1; omega
      · refine ⟨by omega, by omega, s.const.limit, hx, hl, Int.le_refl _, Or.inr rfl, ?_⟩
        intro k k0 _ k1; omega
  · exact h

theorem lower_some (m i : Int) : lower (some m) i = some (if m < i then m else i) := rfl

theorem dense_cntns {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat) :
    Dense (move s p (.cntns q)) := by
  have hw := h.writer p
  simp only [OpenAddressing.move]
  split
  · next g =>
    have hb := h.busy p (by rw [g]; simp) (by rw [g]; simp)
    have hquiet := (h.quiet (h.still (p := p) (by rw [g]; rfl) (by rw [g]; rfl))).2
    rw [g] at hw
    obtain ⟨i0, i1, m, hx, m0, m1, hm, hk⟩ := hw
    have low : ∀ i, lower (s.expected p) i = some (if m < i then m else i) := by
      intro i; rw [hx]; rfl
    split
    · next hi =>
      have hpr := h.probe (p := p) (by have : s.index p < s.const.limit := hi; omega)
      rw [hpr]
      split
      · refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
        · intro r hr; simp [goto, update, hr]
        · refine h.ctrl.go hp ?_ ?_ (Or.inl rfl) ?_
          · rw [g]; rfl
          · intro e; cases e
          · rw [g]; simp [goto, counted]
        · intro e; simp [goto] at e
        · intro _; rw [g]; rfl
        · simp only [goto, update_self]; trivial
      · next hnm =>
        split
        · refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
          · intro r hr; simp [goto, update, hr]
          · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
            · rw [g]; rfl
            · intro e; cases e
            · rw [g]; rfl
            · rw [g]; simp [goto, counted]
          · intro _ _; exact hb
          · intro _; rw [g]; rfl
          · simp only [goto, update_self]
            refine ⟨_, low _, ?_, ?_, ?_⟩
            · split <;> omega
            · split <;> omega
            · intro k k0 k1
              refine hk k k0 ?_ ?_ <;> (split at k1 <;> omega)
        · next hne =>
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hne
          have hvf : v ≠ s.fp p := by
            intro e; apply hnm; rw [hv, e]; exact Or.inl rfl
          refine h.own p rfl rfl rfl rfl rfl rfl ?_ h.ctrl ?_ (h.low p) (h.frame p) (fun e => e) ?_
          · intro r hr
            simp only [update_ne _ _ hr, true_and, and_true]
            split
            · rw [update_ne _ _ hr]
            · rfl
          · intro _ _; exact hb
          · simp only [update_self]
            rw [g]
            by_cases hmark : isMarked (s.table (wrap (s.index p) s.const.size))
            · rw [if_pos hmark]
              refine ⟨by omega, by omega, _, by rw [update_self, low], ?_, ?_, ?_, ?_⟩
              · split <;> omega
              · split <;> omega
              · split <;> omega
              · intro k k0 k1 _
                refine hk k k0 ?_ ?_ <;> (split at k1 <;> omega)
            · rw [if_neg hmark]
              refine ⟨by omega, by omega, m, hx, m0, m1, by omega, ?_⟩
              intro k k0 k1 k2
              rcases int_lt_or_ge k (s.index p) with a | a
              · exact hk k k0 k1 a
              · have : k = s.index p := by omega
                subst this
                refine ⟨v, hv, ?_, hvf⟩
                rcases hquiet.val _ v hv with b | b
                · exact h.pos v b.1
                · exfalso; apply hmark; rw [hv]; simp [isMarked]; exact b.1
    · next hi =>
      have hi' : ¬ @LT.lt Int _ (s.index p) s.const.limit := hi
      refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
      · intro r hr; simp [goto, update, hr]
      · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
        · rw [g]; rfl
        · intro e; cases e
        · rw [g]; rfl
        · rw [g]; simp [goto, counted]
      · intro _ _; exact hb
      · intro _; rw [g]; rfl
      · simp only [goto, update_self]
        exact ⟨m, hx, m0, m1, fun k k0 k1 => hk k k0 k1 (by omega)⟩
  · exact h

theorem dense_onSnc {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat) :
    Dense (move s p (.onSnc q)) := by
  have hw := h.writer p
  simp only [OpenAddressing.move]
  split
  · next g =>
    have hb := h.busy p (by rw [g]; simp) (by rw [g]; simp)
    rw [g] at hw
    obtain ⟨m, hx, m0, m1, hk⟩ := hw
    split
    · refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
      · intro r hr; simp [goto, update, hr]
      · refine h.ctrl.go hp ?_ ?_ (Or.inl rfl) ?_
        · rw [g]; rfl
        · intro e; cases e
        · rw [g]; simp [goto, counted]
      · intro e; simp [goto] at e
      · intro _; rw [g]; rfl
      · simp only [goto, update_self]; trivial
    · next hn =>
      refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
      · intro r hr; simp [goto, update, hr]
      · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
        · rw [g]; rfl
        · intro e; cases e
        · rw [g]; rfl
        · rw [g]; simp [goto, counted]
      · intro _ _; exact hb
      · intro _; rw [g]; rfl
      · simp only [goto, update_self]
        rw [hx]
        exact ⟨hn, m0, m1, hk⟩
  · exact h

theorem dense_insrt {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat) :
    Dense (move s p (.insrt q)) := by
  have hw := h.writer p
  simp only [OpenAddressing.move]
  split
  · next g =>
    have hb := h.busy p (by rw [g]; simp) (by rw [g]; simp)
    have hquiet := (h.quiet (h.still (p := p) (by rw [g]; rfl) (by rw [g]; rfl))).2
    rw [g] at hw
    obtain ⟨hx, i0, i1, hk⟩ := hw
    split
    · next hi =>
      have hi' : @LT.lt Int _ (s.index p) s.const.limit := hi
      have hpr := h.probe (p := p) (by omega)
      rw [hpr]
      by_cases hc : s.table (wrap (s.index p) s.const.size) = none ∨
          (isMarked (s.table (wrap (s.index p) s.const.size)) ∧
            s.table (wrap (s.index p) s.const.size) ≠ some (-s.fp p))
      · rw [if_pos hc]
        refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
        · intro r hr; simp [goto, update, hr]
        · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
          · rw [g]; rfl
          · intro e; cases e
          · rw [g]; rfl
          · rw [g]; simp [goto, counted]
        · intro _ _; exact hb
        · intro _; rw [g]; rfl
        · simp only [goto, update_self]
          refine ⟨hx, i0, hi', hk, ?_⟩
          intro v hv
          rcases hc with hc | hc
          · rw [hc] at hv; cases hv
          · have hm := hc.1
            rw [hv] at hm
            simpa [isMarked] using hm
      · rw [if_neg hc]
        have hne : s.table (wrap (s.index p) s.const.size) ≠ none := fun e => hc (Or.inl e)
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hne
        have hpos : 0 < v := by
          rcases hquiet.val _ v hv with b | b
          · exact h.pos v b.1
          · exfalso
            apply hc; right
            rw [hv]
            refine ⟨by simp [isMarked]; exact b.1, ?_⟩
            intro e
            cases e
            apply hx
            have := b.2
            rwa [Int.neg_neg] at this
        refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
        · intro r hr; simp [goto, update, hr]
        · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
          · rw [g]; rfl
          · intro e; cases e
          · rw [g]; rfl
          · rw [g]; simp [goto, counted]
        · intro _ _; exact hb
        · intro _; rw [g]; rfl
        · simp only [goto, update_self]
          exact ⟨hx, i0, hi', hk, v, hv, hpos⟩
    · next hi =>
      have hi' : ¬ @LT.lt Int _ (s.index p) s.const.limit := hi
      refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
      · intro r hr; simp [goto, update, hr]
      · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
        · rw [g]; rfl
        · intro e; cases e
        · rw [g]; rfl
        · rw [g]; simp [goto, counted]
      · intro _ _; exact hb
      · intro _; rw [g]; rfl
      · simp only [goto, update_self]
        intro k k0 k1
        obtain ⟨v, a1, a2, _⟩ := hk k k0 (by omega)
        exact ⟨v, a1, a2⟩
  · exact h

theorem dense_isMth {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat) :
    Dense (move s p (.isMth q)) := by
  have hw := h.writer p
  simp only [OpenAddressing.move]
  split
  · next g =>
    have hb := h.busy p (by rw [g]; simp) (by rw [g]; simp)
    rw [g] at hw
    obtain ⟨hx, i0, i1, hk, v, hv, hpos⟩ := hw
    rw [h.probe (p := p) (by omega)]
    split
    · refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
      · intro r hr; simp [goto, update, hr]
      · refine h.ctrl.go hp ?_ ?_ (Or.inl rfl) ?_
        · rw [g]; rfl
        · intro e; cases e
        · rw [g]; simp [goto, counted]
      · intro e; simp [goto] at e
      · intro _; rw [g]; rfl
      · simp only [goto, update_self]; trivial
    · next hnm =>
      refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
      · intro r hr; simp [goto, update, hr]
      · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
        · rw [g]; rfl
        · intro e; cases e
        · rw [g]; rfl
        · rw [g]; simp [goto, counted]
      · intro _ _; exact hb
      · intro _; rw [g]; rfl
      · simp only [goto, update_self]
        refine ⟨hx, by omega, by omega, ?_⟩
        intro k k0 k1
        rcases int_lt_or_ge k (s.index p) with a | a
        · exact hk k k0 a
        · have : k = s.index p := by omega
          subst this
          refine ⟨v, hv, hpos, ?_⟩
          intro e; apply hnm; rw [hv, e]; exact Or.inl rfl
  · exact h

theorem dense_cas {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat) :
    Dense (move s p (.cas q)) := by
  have hw := h.writer p
  simp only [OpenAddressing.move]
  split
  · next g =>
    have hb := h.busy p (by rw [g]; simp) (by rw [g]; simp)
    have hstill := h.still (p := p) (by rw [g]; rfl) (by rw [g]; rfl)
    have hquiet := h.quiet hstill
    rw [g] at hw
    obtain ⟨hx, i0, i1, hk, hfree⟩ := hw
    rw [h.probe (p := p) (by omega)]
    split
    · next hc =>
      rw [← hc] at hfree
      have hmono : ∀ f : Int, s.history f = true →
          update s.history (s.fp p) true f = true := by
        intro f hf; simp only [update]; split
        · rfl
        · exact hf
      constructor
      · exact h.started
      · exact h.valid
      · exact h.flat
      · refine h.ctrl.go hp ?_ ?_ (Or.inl rfl) ?_
        · rw [g]; rfl
        · intro e; cases e
        · rw [g]; simp [goto, counted]
      · intro f hf
        simp only [goto, update] at hf ⊢
        split at hf
        · next e => rw [e]; exact hb
        · exact h.fps f hf
      · intro i v hv
        simp only [goto] at hv ⊢
        simp only [update] at hv
        split at hv
        · cases hv; left; simp
        · rcases h.cell i v hv with a | a
          · exact Or.inl (hmono _ a)
          · exact Or.inr (hmono _ a)
      · intro f hf; exact hmono f (h.ext f hf)
      · intro r
        simp only [goto, update]
        split
        · intro e; exact absurd rfl e
        · exact h.busy r
      · intro r f a b; exact hmono f (h.low r f a b)
      · intro r a b f d e; exact hmono f (h.frame r a b f d e)
      · intro _
        refine ⟨hquiet.1, ?_⟩
        have hf := h.flat
        exact hquiet.2.insert hf.size (by have := hf.half; have := hf.limit; omega) h.pos i0 i1
          (fps_pos h.valid hb) hx hfree hk
      · intro r
        by_cases hr : r = p
        · subst hr
          simp only [goto, update_self]; trivial
        · simp only [goto, update_ne _ _ hr]
          exact working_put hfree (hstill r) (h.writer r)
    · refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
      · intro r hr; simp [goto, update, hr]
      · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
        · rw [g]; rfl
        · intro e; cases e
        · rw [g]; rfl
        · rw [g]; simp [goto, counted]
      · intro _ _; exact hb
      · intro _; rw [g]; rfl
      · simp only [goto, update_self]
        exact ⟨hx, i0, by omega, hk⟩
  · exact h

theorem dense_tryEv {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat) :
    Dense (move s p (.tryEv q)) := by
  have hw := h.writer p
  simp only [OpenAddressing.move]
  split
  · next g =>
    have hb := h.busy p (by rw [g]; simp) (by rw [g]; simp)
    rw [g] at hw
    refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
    · intro r hr; simp [goto, update, hr]
    · simp only [goto]
      have hc := h.ctrl
      rcases he : s.evict with _ | _
      · rw [he] at hc
        exact hc.grab hp g
      · rw [he] at hc
        refine hc.go hp ?_ ?_ (Or.inl rfl) ?_
        · rw [g]; rfl
        · intro e; cases e
        · rw [g]; simp [counted]
    · intro _ _; exact hb
    · intro _; rw [g]; rfl
    · simp only [goto, update_self]
      rcases s.evict with _ | _
      · exact hw
      · trivial
  · exact h

theorem dense_waitIns {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat) :
    Dense (move s p (.waitIns q)) := by
  have hw := h.writer p
  simp only [OpenAddressing.move]
  split
  · next g =>
    obtain ⟨g, hcnt⟩ := g
    have hb := h.busy p (by rw [g]; simp) (by rw [g]; simp)
    have hquiet := h.quiet (h.still (p := p) (by rw [g]; rfl) (by rw [g]; rfl))
    rw [g] at hw
    have hf := h.flat
    have f1 := hf.size; have f2 := hf.limit
    refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro r hr; simp [goto, update, hr]
    · exact h.ctrl.enter hp g hcnt
    · intro _ _; exact hb
    · intro f e hmem
      simp only [goto, update_self] at e
      cases e
      have := fps_pos h.valid hmem; omega
    · intro r hr f e hmem
      simp only [goto, update_self, List.mem_cons] at hr
      rcases hr with hr | hr
      · subst hr; exact h.low p f e hmem
      · exact h.frame p r hr f e hmem
    · intro e; simp only [goto, update_self] at e; cases e
    · simp only [goto, update_self]
      refine ⟨hquiet.1, rfl, by omega, by omega, hquiet.2.toFull hw, ?_⟩
      intro j k f g j0 jk km ku; omega
  · exact h

theorem dense_endEv {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat) :
    Dense (move s p (.endEv q)) := by
  simp only [OpenAddressing.move]
  split
  · next g =>
    have hb := h.busy p (by rw [g]; simp) (by rw [g]; simp)
    refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
    · intro r hr; simp [goto, update, hr]
    · exact h.ctrl.release hp g
    · intro _ _; exact hb
    · intro _; rw [g]; rfl
    · simp only [goto, update_self]; trivial
  · exact h

theorem dense_strIns {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat) :
    Dense (move s p (.strIns q)) := by
  have hw := h.writer p
  simp only [OpenAddressing.move]
  split
  · next g =>
    have hb := h.busy p (by rw [g]; simp) (by rw [g]; simp)
    rw [g] at hw
    obtain ⟨hnew, hd, e1, e2, hfull, hasc⟩ := hw
    have hf := h.flat
    split
    · next hi =>
      have hi' : @LE.le Int _ (s.ei p) (s.const.size + s.const.limit) := hi
      refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ (h.frame p) ?_ ?_
      · intro r hr; simp [goto, update, hr]
      · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
        · rw [g]; rfl
        · intro _; rw [g]; rfl
        · rw [g]; rfl
        · rw [g]; simp [goto, counted]
      · intro _ _; exact hb
      · intro f e hmem
        simp only [goto, update_self] at e
        exact h.cell_fps e hmem
      · intro e; simp only [goto, update_self] at e; cases e
      · simp only [goto, update_self]
        refine ⟨hnew, ?_⟩
        rw [hd]
        exact Inner.start hf e1 hi' hfull hasc
    · next hi =>
      have hi' : ¬ @LE.le Int _ (s.ei p) (s.const.size + s.const.limit) := hi
      refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
      · intro r hr; simp [goto, update, hr]
      · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
        · rw [g]; rfl
        · intro _; rw [g]; rfl
        · rw [g]; rfl
        · rw [g]; simp [goto, counted]
      · intro _ _; exact hb
      · intro e; simp only [goto, update_self] at e; cases e
      · simp only [goto, update_self]
        rw [hnew]
        exact Flushing.start hf.size hf.limit h.pos h.ext hfull (by omega) hasc
  · exact h

theorem dense_nestedIns {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers)
    (q : Nat) : Dense (move s p (.nestedIns q)) := by
  have hw := h.writer p
  simp only [OpenAddressing.move]
  split
  · next g =>
    have hb := h.busy p (by rw [g]; simp) (by rw [g]; simp)
    rw [g] at hw
    obtain ⟨hnew, H⟩ := hw
    have hf := h.flat
    split
    · next hle =>
      obtain ⟨hs1, hs2⟩ := H.shift hf h.fps hle
      have r1 := H.outer; have r2 := H.range; have r3 := hf.size
      refine h.evictor (p := p) (by rw [g]; rfl) rfl rfl rfl ?_ rfl rfl ?_ ?_ h.ext (h.low p)
        ?_ ?_
      · intro r hr; simp [goto, update, hr]
      · simp only [goto]
        split
        · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
          · rw [g]; rfl
          · intro _; rw [g]; rfl
          · rw [g]; rfl
          · rw [g]; simp [counted]
        · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
          · rw [g]
          · intro _; rw [g]; rfl
          · rw [g]; rfl
          · rw [g]; simp [counted]
      · intro i v hv
        simp only [goto, update] at hv
        split at hv
        · exact h.cell _ v hv
        · exact h.cell i v hv
      · simp only [goto, update_self]
        split <;> (intro e; cases e)
      · simp only [goto, update_self]
        split
        · next hj =>
          have hj' : @Eq Int (s.ej p) 0 := hj
          refine ⟨hnew, r1.1, r1.2, hs1, ?_⟩
          intro j k f v j0 jk km ku
          have := fun x => (hs2 x).1
          omega
        · next hj =>
          have hj' : ¬ @Eq Int (s.ej p) 0 := hj
          refine ⟨hnew, r1, by omega, hs1, ?_⟩
          intro hn
          have := hs2 hn
          rw [show s.ej p - 1 + 1 = s.ej p by omega]
          exact this
    · next hle =>
      have r1 := H.outer
      refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ (h.low p) (h.frame p) ?_ ?_
      · intro r hr; simp [goto, update, hr]
      · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
        · rw [g]; rfl
        · intro _; rw [g]; rfl
        · rw [g]; rfl
        · rw [g]; simp [goto, counted]
      · intro _ _; exact hb
      · intro e; simp only [goto, update_self] at e; cases e
      · simp only [goto, update_self]
        exact ⟨hnew, r1.1, r1.2, H.full, H.stop hf h.fps hle⟩
  · exact h

theorem dense_set {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat) :
    Dense (move s p (.set q)) := by
  have hw := h.writer p
  simp only [OpenAddressing.move]
  split
  · next g =>
    rw [g] at hw
    obtain ⟨hnew, e1, e2, hfull, hasc⟩ := hw
    refine h.evictor (p := p) (by rw [g]; rfl) rfl rfl rfl ?_ rfl rfl ?_ ?_ h.ext (h.low p) ?_ ?_
    · intro r hr; simp [goto, update, hr]
    · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
      · rw [g]; rfl
      · intro _; rw [g]; rfl
      · rw [g]; rfl
      · rw [g]; simp [goto, counted]
    · intro i v hv
      exact Or.inl (hfull.val i v hv).1
    · intro e; simp only [goto, update_self] at e; cases e
    · simp only [goto, update_self]
      exact ⟨hnew, rfl, by omega, by omega, hfull, hasc⟩
  · exact h

theorem flushes_iff {s : State} {p : Nat} {g : Int} (hf : Flat s.const)
    (hidx : ∀ f i, s.const.idx f i = wrap i s.const.size) (hm : s.const.limit < s.const.size)
    (e1 : 1 ≤ s.ei p) (hw : s.const.size ≤ s.ei p → s.ei p - s.const.size < s.const.limit)
    (hl : largest s.newexternal < g) : flushes s p g ↔ s.const.size ≤ s.ei p := by
  have hn := hf.size
  have key : s.const.wrapped g (s.ei p) ↔ s.ei p ≠ s.const.size := by
    unfold Constants.wrapped
    rw [hidx, wrap_zero]
    rcases Int.lt_trichotomy (s.ei p) s.const.size with a | a | a
    · rw [wrap_of_pos e1 (by omega)]; omega
    · rw [a, wrap_of_pos (by omega) (by omega)]; omega
    · have := hw (by omega)
      rw [← wrap_sub, wrap_of_pos (by omega) (by omega)]; omega
  unfold flushes
  rw [key]
  constructor
  · rintro ⟨_, a | a⟩ <;> omega
  · intro a
    refine ⟨hl, ?_⟩
    omega

theorem dense_flush {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat) :
    Dense (move s p (.flush q)) := by
  have hw := h.writer p
  simp only [OpenAddressing.move]
  split
  · next g =>
    rw [g] at hw
    have H : Flushing _ _ _ _ _ _ _ := hw
    have hf := h.flat
    have f1 := hf.size; have f2 := hf.limit; have f3 := hf.half
    have hr := H.range
    split
    · next hi =>
      have hi' : @LE.le Int _ (s.ei p) (s.const.size + s.const.limit) := hi
      have hlow : ∀ f : Int, s.table (wrap (s.ei p) s.const.size) = some f →
          f ∈ s.const.fps → s.history f = true := fun f a b => h.cell_fps a b
      unfold flushed place
      dsimp only
      split
      · next hc =>
        refine h.evictor (p := p) (by rw [g]; rfl) rfl rfl rfl ?_ rfl rfl h.ctrl h.cell h.ext
          ?_ ?_ ?_
        · intro r hr; simp [update, hr]
        · intro f e; simp only [update_self] at e; exact hlow f e
        · intro e; rw [show ({ s with lo := _, ei := _ } : State).pc p = s.pc p from rfl, g] at e
          cases e
        · simp only [update_self]
          rw [g]
          exact H.skip hi' (Or.inr hc)
      · next v hc =>
        have hc' : s.table (wrap (s.ei p) s.const.size) = some v := hc
        obtain ⟨k, k0, k1, k2⟩ := H.dom _ (by rw [hc']; simp)
        have hidx := hf.idx.resolve_left (by omega)
        have hslot : s.const.size ≤ s.ei p → s.ei p - s.const.size = k := by
          intro a
          rw [← wrap_sub] at k2
          exact wrap_inj f1 k2 (by omega) (by omega)
        have hleft : largest s.newexternal < v := by
          have : s.ei p - s.const.size ≤ k := by
            rcases int_lt_or_ge (s.ei p) s.const.size with a | a
            · omega
            · have := hslot a; omega
          exact (H.left k v k0 k1 this (by rw [← k2]; exact hc')).2.2
        have hiff := flushes_iff (p := p) (g := v) hf hidx (by omega) hr.1
          (by intro a; have := hslot a; omega) hleft
        split
        · next hfl =>
          have hne := hiff.1 hfl
          have hmark := H.mark f1 (by omega) h.pos h.ext hi' hne hc'
          refine h.evictor (p := p) (by rw [g]; rfl) rfl rfl rfl ?_ rfl rfl h.ctrl ?_ h.ext
            ?_ ?_ ?_
          · intro r hr; simp [update, hr]
          · intro i a ha
            simp only [update] at ha
            split at ha
            · cases ha
              rw [Int.neg_neg]
              exact (h.cell _ v hc').symm
            · exact h.cell i a ha
          · intro f e; simp only [update_self] at e; exact hlow f e
          · intro e
            have e' : sorting (s.pc p) = false := e
            rw [g] at e'; cases e'
          · simp only [update_self]
            rw [g]
            exact hmark
        · next hfl =>
          have hne : ¬ s.const.size ≤ s.ei p := fun a => hfl (hiff.2 a)
          refine h.evictor (p := p) (by rw [g]; rfl) rfl rfl rfl ?_ rfl rfl h.ctrl h.cell h.ext
            ?_ ?_ ?_
          · intro r hr; simp [update, hr]
          · intro f e; simp only [update_self] at e; exact hlow f e
          · intro e
            have e' : sorting (s.pc p) = false := e
            rw [g] at e'; cases e'
          · simp only [update_self]
            rw [g]
            exact H.skip hi' (Or.inl (by omega))
    · next hi =>
      have hi' : ¬ @LE.le Int _ (s.ei p) (s.const.size + s.const.limit) := hi
      obtain ⟨hq1, hq2⟩ := H.finish h.pos h.ext (by omega)
      refine h.evictor (p := p) (by rw [g]; rfl) rfl rfl rfl ?_ rfl rfl ?_ h.cell hq2 (h.low p)
        ?_ ?_
      · intro r hr; simp [goto, update, hr]
      · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
        · rw [g]; rfl
        · intro e; cases e
        · rw [g]; rfl
        · rw [g]; simp [goto, counted]
      · intro _; exact ⟨rfl, hq1⟩
      · simp only [goto, update_self]; trivial
  · exact h

theorem dense_rtrn {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (q : Nat) :
    Dense (move s p (.rtrn q)) := by
  simp only [OpenAddressing.move]
  split
  · next frame rest g hst =>
    have hb := h.busy p (by rw [g]; simp) (by rw [g]; simp)
    refine h.own p rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro r hr; simp [goto, update, hr]
    · refine h.ctrl.go hp ?_ ?_ (Or.inr (Or.inl ?_)) ?_
      · rw [g]; rfl
      · intro e; cases e
      · rw [g]; rfl
      · rw [g]; simp [goto, counted]
    · intro _ _; exact hb
    · intro f e
      simp only [goto, update_self] at e
      exact h.frame p frame (by rw [hst]; simp) f e
    · intro r hr
      simp only [goto, update_self] at hr
      exact h.frame p r (by rw [hst]; simp [hr])
    · intro _; rw [g]; rfl
    · simp only [goto, update_self]; trivial
  · exact h

theorem dense_move {s : State} (h : Dense s) {p : Nat} (hp : p < s.const.writers) (a : Action) :
    Dense (move s p a) := by
  cases a with
  | start c => exact h
  | pick q f => exact dense_pick h hp q f
  | finish q => exact dense_finish h hp q
  | put q => exact dense_put h hp q
  | waitEv q => exact dense_waitEv h hp q
  | endWEv q => exact dense_endWEv h hp q
  | chkSnc q => exact dense_chkSnc h hp q
  | cntns q => exact dense_cntns h hp q
  | onSnc q => exact dense_onSnc h hp q
  | insrt q => exact dense_insrt h hp q
  | isMth q => exact dense_isMth h hp q
  | cas q => exact dense_cas h hp q
  | tryEv q => exact dense_tryEv h hp q
  | waitIns q => exact dense_waitIns h hp q
  | endEv q => exact dense_endEv h hp q
  | strIns q => exact dense_strIns h hp q
  | nestedIns q => exact dense_nestedIns h hp q
  | set q => exact dense_set h hp q
  | flush q => exact dense_flush h hp q
  | rtrn q => exact dense_rtrn h hp q

/-! The properties follow from the invariant -/

/-- Where the fingerprints of the history are in each phase. -/
theorem Dense.found {s : State} (h : Dense s) {f : Int} (hf : s.history f = true) :
    f ∈ s.external ∨
      (∃ k, 0 ≤ k ∧ k < s.const.limit ∧ isMatch f (s.table (wrap k s.const.size))) ∨
      (∃ p, p < s.const.writers ∧ s.lo p = some f) ∧ s.evict = true := by
  by_cases hall : ∀ p, sorting (s.pc p) = false
  · have H := (h.quiet hall).2
    rcases H.all f hf with a | ⟨i, a⟩
    · exact Or.inl a
    · obtain ⟨k, k0, k1, k2⟩ := H.dom i (by rw [a]; simp)
      exact Or.inr (Or.inl ⟨k, k0, k1, Or.inl (by rw [← k2]; exact a)⟩)
  · obtain ⟨p, hp⟩ := Classical.not_forall.1 hall
    have hp : sorting (s.pc p) = true := by simpa using hp
    have hw := h.writer p
    have hlt : p < s.const.writers := by
      rcases Nat.lt_or_ge p s.const.writers with a | a
      · exact a
      · rw [h.ctrl.idle p a] at hp; cases hp
    have hev : s.evict = true := by
      rcases he : s.evict with _ | _
      · have := h.ctrl.calm he p
        rw [sorting_evicting hp] at this; cases this
      · rfl
    have hfill : Full s.const.size s.const.limit s.external s.history
        (fill s.const.size s.table (s.ej p) (s.lo p)) →
        f ∈ s.external ∨
          (∃ k, 0 ≤ k ∧ k < s.const.limit ∧ isMatch f (s.table (wrap k s.const.size))) ∨
          (∃ p, p < s.const.writers ∧ s.lo p = some f) ∧ s.evict = true := by
      intro H
      rcases H.all f hf with a | ⟨i, a⟩
      · exact Or.inl a
      · obtain ⟨k, k0, k1, k2⟩ := (H.dom i).1 (by rw [a]; simp)
        simp only [fill, update] at a
        split at a
        · exact Or.inr (Or.inr ⟨⟨p, hlt, a⟩, hev⟩)
        · exact Or.inr (Or.inl ⟨k, k0, k1, Or.inl (by rw [← k2]; exact a)⟩)
    rcases hl : s.pc p with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    case strIns =>
      rw [hl] at hw
      obtain ⟨_, _, _, _, H, _⟩ := hw
      rcases H.all f hf with a | ⟨i, a⟩
      · exact Or.inl a
      · obtain ⟨k, k0, k1, k2⟩ := (H.dom i).1 (by rw [a]; simp)
        exact Or.inr (Or.inl ⟨k, k0, k1, Or.inl (by rw [← k2]; exact a)⟩)
    case nestedIns =>
      rw [hl] at hw
      exact hfill hw.2.full
    case set =>
      rw [hl] at hw
      exact hfill hw.2.2.2.1
    case flush =>
      rw [hl] at hw
      have H : Flushing _ _ _ _ _ _ _ := hw
      rcases H.all f hf with a | ⟨i, a⟩ | ⟨i, a⟩
      · exact Or.inl a
      · obtain ⟨k, k0, k1, k2⟩ := H.dom i (by rw [a]; simp)
        exact Or.inr (Or.inl ⟨k, k0, k1, Or.inl (by rw [← k2]; exact a)⟩)
      · obtain ⟨k, k0, k1, k2⟩ := H.dom i (by rw [a]; simp)
        exact Or.inr (Or.inl ⟨k, k0, k1, Or.inr (by rw [← k2]; exact a)⟩)
    all_goals (rw [hl] at hp; cases hp)

theorem Dense.contains {s : State} (h : Dense s) : contains s := by
  constructor
  · intro f hf
    rcases h.found hf with a | ⟨k, k0, k1, a⟩ | ⟨a, b⟩
    · exact Or.inr (Or.inl a)
    · refine Or.inl ⟨k, k0, Int.le_of_lt k1, ?_⟩
      rw [h.flat.idx.resolve_left (by omega)]; exact a
    · exact Or.inr (Or.inr ⟨a, b⟩)
  · intro f hf hn hh
    have hn' : s.history f = false := by simpa using hn
    have hpos := fps_pos h.valid hf
    rcases hh with ⟨i, _, _, hm⟩ | hx | ⟨⟨p, _, hp⟩, _⟩
    · have : s.history f = true ∨ s.history (-f) = true := by
        rcases hm with hm | hm
        · exact h.cell _ f hm
        · have := h.cell _ _ hm
          rw [Int.neg_neg] at this
          exact this.symm
      rcases this with a | a
      · rw [hn'] at a; cases a
      · have := h.pos _ a; omega
    · have := h.ext f hx
      rw [hn'] at this; cases this
    · have := h.low p f hp hf
      rw [hn'] at this; cases this

theorem Dense.calm {s : State} (h : Dense s) (he : s.evict = false) :
    Quiet s.const.size s.const.limit s.external s.history s.table := by
  refine (h.quiet ?_).2
  intro p
  have := h.ctrl.calm he p
  rcases hs : sorting (s.pc p) with _ | _
  · rfl
  · rw [sorting_evicting hs] at this; cases this

theorem Dense.duplicates {s : State} (h : Dense s) : duplicates s := by
  intro he i j f g _ hij _ hi hj
  have H := h.calm (by simpa using he)
  constructor
  · intro e
    have := H.inj i j f g hi hj (Or.inl e); omega
  · intro e
    have := H.inj i j f g hi hj (Or.inr e); omega

theorem Dense.consistent {s : State} (h : Dense s) : consistent s := by
  intro he f hf
  have H := h.calm (by simpa using he)
  have hpos := h.pos f hf
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, _, _, hi⟩ hx
    rcases H.val _ f hi with a | a
    · exact a.2 hx
    · omega
  · rintro ⟨i, _, _, hi⟩
    rcases H.val _ (-f) hi with a | a
    · have := h.pos _ a.1; omega
    · have := a.2; rwa [Int.neg_neg] at this
  · intro hn
    rcases H.all f hf with a | ⟨i, a⟩
    · exact a
    · exfalso
      apply hn
      obtain ⟨k, k0, k1, k2⟩ := H.dom i (by rw [a]; simp)
      refine ⟨k, k0, Int.le_of_lt k1, ?_⟩
      rw [h.flat.idx.resolve_left (by omega), ← k2]; exact a

/-! The two kinds of runs -/

def Good (s : State) : Prop := s = init ∨ Sparse s ∨ Dense s

theorem good_begun {c : Constants} (h : c.valid) : Good (begun c) := by
  have hl : @LE.le Int _ 0 c.limit := h.2.1
  rcases Int.lt_or_eq_of_le hl with hl | hl
  · rcases flat_or_apart h with hx | hx
    · exact Or.inr (Or.inr (Dense.begun h (Or.inr hx)))
    · exact Or.inr (Or.inl (Sparse.begun h hl hx))
  · exact Or.inr (Or.inr (Dense.begun h (Or.inl hl.symm)))

theorem good_act {s : State} (h : Good s) (p : Nat) (a : Action) :
    Good (if s.started ∧ p < s.const.writers then move s p a else s) := by
  split
  · next g =>
    rcases h with h | h | h
    · subst h; exact absurd g.1 (by simp [init])
    · exact Or.inr (Or.inl (h.move p a))
    · exact Or.inr (Or.inr (dense_move h g.2 a))
  · exact h

theorem good_step (s : State) (a : Action) (h : Good s) : Good (step s a) := by
  cases a with
  | start c =>
    show Good (if s.started ∨ ¬ c.valid then s else begun c)
    split
    · exact h
    · next g => exact good_begun (Classical.byContradiction fun n => g (Or.inr n))
  | _ => exact good_act h _ _

theorem good_always (l : List Action) : Good (run l) := always_of_step (Or.inl rfl) good_step l

theorem contains_init : contains init := by
  constructor
  · intro f e; cases e
  · intro f e; cases e

theorem duplicates_init : duplicates init := by
  intro _ i j f g _ _ _ e; cases e

theorem consistent_init : consistent init := by
  intro _ f e; cases e

end OpenAddressing.TableProof

theorem OpenAddressing.contains.always.holds : OpenAddressing.contains.always := by
  intro l
  rcases OpenAddressing.TableProof.good_always l with h | h | h
  · rw [h]; exact OpenAddressing.TableProof.contains_init
  · exact h.contains
  · exact h.contains

theorem OpenAddressing.duplicates.always.holds : OpenAddressing.duplicates.always := by
  intro l
  rcases OpenAddressing.TableProof.good_always l with h | h | h
  · rw [h]; exact OpenAddressing.TableProof.duplicates_init
  · exact h.duplicates
  · exact h.duplicates

theorem OpenAddressing.consistent.always.holds : OpenAddressing.consistent.always := by
  intro l
  rcases OpenAddressing.TableProof.good_always l with h | h | h
  · rw [h]; exact OpenAddressing.TableProof.consistent_init
  · exact h.consistent
  · exact h.consistent
