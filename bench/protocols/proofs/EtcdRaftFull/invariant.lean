/-!
Safety of `EtcdRaftFull`: one inductive invariant proves the eight properties.

* `Ghost` adds history to a state: for each term its leader, the log of the leader at the election and
  its longest log, and for each server its votes and acknowledgements, once as the volatile state has
  them and once as the disk has them. `restart` goes back to the second, `ready` copies the first.
* `Inv` is the invariant. `inv_step` shows that each action keeps it for some new ghost state.
* `LC` is leader completeness, the main argument: a majority that acknowledged an entry and a majority
  that elected a later leader share a server. It follows from `Inv` in a single state.
* The last section derives each property from `Inv`.
-/

namespace EtcdRaftFull

/-! ### Functions and lists -/

theorem set_same {α : Type} (f : Server → α) (i : Server) (a : α) : set f i a i = a := by
  simp [set]

theorem set_ne {α : Type} (f : Server → α) {i j : Server} (a : α) (h : j ≠ i) :
    set f i a j = f j := by
  simp [set, h]

theorem termAt_succ (A : List Entry) (k : Nat) :
    termAt A (k + 1) = ((A[k]?).map Entry.term).getD 0 := by
  simp [termAt]

theorem termAt_prefix {A B : List Entry} (h : A <+: B) {k : Nat} (hk : k ≤ A.length) :
    termAt A k = termAt B k := by
  obtain ⟨r, rfl⟩ := h
  cases k with
  | zero => simp [termAt]
  | succ k => rw [termAt_succ, termAt_succ, List.getElem?_append_left (by omega)]

theorem termAt_take {A : List Entry} {k m : Nat} (h : k ≤ m) :
    termAt (A.take m) k = termAt A k := by
  cases k with
  | zero => simp [termAt]
  | succ k =>
    have : k < m := by omega
    simp [termAt_succ, List.getElem?_take, this]

theorem termAt_mem {A : List Entry} {k : Nat} (h0 : 0 < k) (hk : k ≤ A.length) :
    ∃ e, e ∈ A ∧ e.term = termAt A k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk' : k < A.length := by omega
  refine ⟨A[k], List.getElem_mem _, ?_⟩
  simp [termAt_succ, List.getElem?_eq_getElem hk']

theorem take_eq_of_prefix {A B : List Entry} (h : A <+: B) {k : Nat} (hk : k ≤ A.length) :
    B.take k = A.take k := by
  obtain ⟨r, rfl⟩ := h
  rw [List.take_append_of_le_length hk]

theorem take_take_le (A : List Entry) {k m : Nat} (h : k ≤ m) : (A.take m).take k = A.take k := by
  rw [List.take_take, Nat.min_eq_left h]

theorem take_prefix_of_take_eq {A B : List Entry} {k : Nat} (h : A.take k = B.take k) :
    A.take k <+: B := by
  rw [h]; exact List.take_prefix _ _

/-! ### Majorities -/

theorem filter_inter (p q : Nat → Bool) (l : List Nat) :
    (l.filter p).length + (l.filter q).length ≤
      l.length + (l.filter fun x => p x && q x).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem majority_inter {n : Nat} {p q : Server → Bool} (hp : majority n p = true)
    (hq : majority n q = true) : ∃ j, j < n ∧ p j = true ∧ q j = true := by
  simp only [majority, decide_eq_true_eq] at hp hq
  have h := filter_inter p q (List.range n)
  rw [List.length_range] at h
  cases hl : (List.range n).filter fun x => p x && q x with
  | nil => rw [hl] at h; simp only [List.length_nil] at h; omega
  | cons j l =>
    have hj : j ∈ (List.range n).filter fun x => p x && q x := by rw [hl]; simp
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true] at hj
    exact ⟨j, hj.1, hj.2.1, hj.2.2⟩

theorem filter_len_mono {p q : Nat → Bool} (h : ∀ j, p j = true → q j = true) (l : List Nat) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a
    · simpa using ih
    · simp; omega
    · have := h a hp; simp [hq] at this
    · simpa using ih

theorem majority_mono {n : Nat} {p q : Server → Bool} (h : ∀ j, p j = true → q j = true)
    (hp : majority n p = true) : majority n q = true := by
  simp only [majority, decide_eq_true_eq] at hp ⊢
  have := filter_len_mono h (List.range n)
  omega

theorem majority_zero (q : Server → Bool) : majority 0 q = false := by
  simp [majority]

/-! ### Ghost state

`lead T`, `elog T` and `llog T` are the leader elected in term `T`, its log at the election and its
longest log. `da j T` is the largest index that `j` durably acknowledged in term `T`, `va` the same
for its volatile state. `dv j T` and `vv j T` are its durable and volatile votes. -/

structure Core where
  lead : Nat → Option Server
  elog : Nat → List Entry
  llog : Nat → List Entry
  da : Server → Nat → Nat

structure Ghost where
  K : Core
  vv : Server → Nat → Option Server
  dv : Server → Nat → Option Server
  va : Server → Nat → Nat

/-- Each prefix of `A` is a prefix of the log of the leader that created its last entry. -/
def Good (K : Core) (A : List Entry) : Prop :=
  ∀ k, 0 < k → k ≤ A.length → A.take k <+: K.llog (termAt A k)

/-- Each leader after `T` and before `t` started with the first `k` entries of the log of `T`. -/
def Hyp (K : Core) (T k t : Nat) : Prop :=
  ∀ T', T < T' → T' < t → K.lead T' ≠ none → (K.llog T).take k <+: K.elog T'

/-- A majority durably acknowledged index `k` in term `T`. -/
def QA (n : Nat) (K : Core) (T k : Nat) : Prop :=
  majority n (fun j => decide (k ≤ K.da j T)) = true

/-- `C` is a prefix of a log that a leader of a term at most `t` may commit. -/
def Com (n : Nat) (K : Core) (C : List Entry) (t : Nat) : Prop :=
  C = [] ∨ ∃ T k, T ≤ t ∧ 0 < k ∧ k ≤ (K.llog T).length ∧ termAt (K.llog T) k = T ∧ QA n K T k ∧
    C <+: (K.llog T).take k

/-- What the vote of a server with acknowledgements `a` says about a log `A` it voted for. -/
def VoteOK (K : Core) (a : Nat → Nat) (T u : Nat) (A : List Entry) : Prop :=
  ∀ T0 k, T0 < T → k ≤ a T0 → termAt (K.llog T0) k = T0 → Hyp K T0 k u →
    (K.llog T0).take k <+: A

structure Node (n : Nat) (K : Core) (d : Durable) (v : Nat → Option Server) (a : Nat → Nat) :
    Prop where
  vote : d.vote = v d.term
  vnone : ∀ T, d.term < T → v T = none
  azero : ∀ T, d.term < T → a T = 0
  alen : ∀ T, a T ≤ (K.llog T).length
  terms : ∀ e, e ∈ d.log → e.term ≤ d.term
  good : Good K d.log
  hist : ∀ T k, k ≤ a T → Hyp K T k (d.term + 1) → (K.llog T).take k <+: d.log
  clen : d.commit ≤ d.log.length
  com : Com n K (d.log.take d.commit) d.term

structure CandOK (K : Core) (vv dv : Server → Nat → Option Server) (va : Server → Nat → Nat)
    (t : Nat) (w : Option Server) (A : List Entry) (d : Durable) (gr : Server → Bool)
    (i : Server) : Prop where
  vote : w = some i
  log : d.term = t → d.log = A
  granted : ∀ j, gr j = true → dv j t = some i
  notlead : K.lead t ≠ some i
  votesV : ∀ j, vv j t = some i → VoteOK K (va j) t (t + 1) A
  votesD : ∀ j, dv j t = some i → VoteOK K (K.da j) t (t + 1) A

structure LeadOK (K : Core) (va : Server → Nat → Nat) (t : Nat) (A : List Entry) (d : Durable)
    (mt : Server → Nat) (i : Server) : Prop where
  lead : K.lead t = some i
  llog : K.llog t = A
  dterm : d.term = t
  dlog : d.log <+: A
  elog : K.elog t <+: d.log
  mat : ∀ j, mt j ≤ K.da j t
  dal : ∀ j, K.da j t ≤ d.log.length
  val : ∀ j, j ≠ i → va j t ≤ d.log.length

/-- An append request holds a slice of the log of the leader of its term. `r`, `t` are the role and
the term of its source, and `bound` is the length of the durable log of the source, or of its
volatile log while the message is pending. -/
structure AppOK (n : Nat) (K : Core) (r : Role) (t bound : Nat) (m : Message) (kind : Kind)
    (prev pt : Nat) (es : List Entry) (c : Nat) : Prop where
  lead : K.lead m.term = some m.source
  ne : m.source ≠ m.dest
  len : prev + es.length ≤ (K.llog m.term).length
  ents : es = ((K.llog m.term).drop prev).take es.length
  pterm : pt = termAt (K.llog m.term) prev
  clen : c ≤ (K.llog m.term).length
  com : Com n K ((K.llog m.term).take c) m.term
  hb : kind = .heartbeat → prev = 0 ∧ es = [] ∧ c ≤ K.da m.dest m.term
  dur : r = .leader → t = m.term → prev + es.length ≤ bound

/-- `d`, `v` and `a` are the durable state of the source for a message in the network, and its
volatile state for a pending one. `r`, `t` and `A` are the role, term and log of the source. -/
def MsgOK (n : Nat) (K : Core) (r : Role) (t : Nat) (A : List Entry) (d : Durable)
    (v : Nat → Option Server) (a : Nat → Nat) (m : Message) : Prop :=
  match m.body with
  | .voteRequest lt li => m.source ≠ m.dest ∧ m.term ≤ d.term ∧
      (r = .candidate → t = m.term → lt = lastTerm A ∧ li = A.length)
  | .voteResponse gr => gr = true → v m.term = some m.dest
  | .appendRequest kind prev pt es c => AppOK n K r t d.log.length m kind prev pt es c
  | .appendResponse _ ok idx => ok = true → idx ≤ a m.term

def volOf (s : State) (i : Server) : Durable := ⟨s.term i, s.vote i, s.log i, s.commit i⟩

def NetOK (s : State) (g : Ghost) (m : Message) : Prop :=
  MsgOK s.n g.K (s.role m.source) (s.term m.source) (s.log m.source) (s.durable m.source)
    (g.dv m.source) (g.K.da m.source) m

def PendOK (s : State) (g : Ghost) (m : Message) : Prop :=
  MsgOK s.n g.K (s.role m.source) (s.term m.source) (s.log m.source) (volOf s m.source)
    (g.vv m.source) (g.va m.source) m

structure Inv (s : State) (g : Ghost) : Prop where
  lterms : ∀ T e, e ∈ g.K.llog T → e.term ≤ T
  lgood : ∀ T, Good g.K (g.K.llog T)
  eterms : ∀ T e, e ∈ g.K.elog T → e.term < T
  epref : ∀ T, g.K.elog T <+: g.K.llog T
  nolead : ∀ T, g.K.lead T = none → g.K.llog T = []
  elect : ∀ T i, g.K.lead T = some i → ∃ Q, majority s.n Q = true ∧
    ∀ j, Q j = true → g.dv j T = some i ∧ VoteOK g.K (g.K.da j) T T (g.K.elog T)
  vol : ∀ i, Node s.n g.K (volOf s i) (g.vv i) (g.va i)
  dur : ∀ i, Node s.n g.K (s.durable i) (g.dv i) (g.K.da i)
  extT : ∀ i, (s.durable i).term ≤ s.term i
  extA : ∀ i T, T < (s.durable i).term → g.va i T = g.K.da i T
  extL : ∀ i T, g.K.da i T ≤ g.va i T
  extV : ∀ i T c, g.dv i T = some c → g.vv i T = some c
  vdst : ∀ j c T, g.vv j T = some c → j ≠ c → T ≤ (s.durable c).term
  cand : ∀ i, s.role i = .candidate →
    CandOK g.K g.vv g.dv g.va (s.term i) (s.vote i) (s.log i) (s.durable i) (s.granted i) i
  lead : ∀ i, s.role i = .leader →
    LeadOK g.K g.va (s.term i) (s.log i) (s.durable i) (s.matched i) i
  net : ∀ m, 0 < s.messages m → NetOK s g m
  pend : ∀ m, 0 < s.pending m → PendOK s g m
  comm : ∀ c, s.committed c = true → Com s.n g.K c.entries c.term
  elec : ∀ e, s.elected e = true → g.K.lead e.term ≠ none ∧ g.K.elog e.term = e.entries

/-! ### Growing the ghost state -/

structure GLe (K K' : Core) : Prop where
  lead : ∀ T, K.lead T ≠ none → K'.lead T = K.lead T
  elog : ∀ T, K.lead T ≠ none → K'.elog T = K.elog T
  llog : ∀ T, K.llog T <+: K'.llog T
  da : ∀ j T, K.da j T ≤ K'.da j T

theorem GLe.refl (K : Core) : GLe K K :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => List.prefix_rfl, fun _ _ => Nat.le_refl _⟩

theorem Good.mono {K K' : Core} {A : List Entry} (h : Good K A) (l : GLe K K') : Good K' A :=
  fun k h0 hk => (h k h0 hk).trans (l.llog _)

theorem Good.pref {K : Core} {A B : List Entry} (hB : Good K B) (h : A <+: B) : Good K A := by
  intro k h0 hk
  have h1 := hB k h0 (Nat.le_trans hk h.length_le)
  rw [take_eq_of_prefix h hk, ← termAt_prefix h hk] at h1
  exact h1

theorem Good.all {K : Core} {A : List Entry} (h : Good K A) (h0 : 0 < A.length) :
    A <+: K.llog (lastTerm A) := by
  have := h A.length h0 (Nat.le_refl _)
  rwa [List.take_length] at this

theorem Good.matching {K : Core} {A B : List Entry} (hA : Good K A) (hB : Good K B) {k : Nat}
    (h0 : 0 < k) (ha : k ≤ A.length) (hb : k ≤ B.length) (ht : termAt A k = termAt B k) :
    A.take k = B.take k := by
  have h1 := hA k h0 ha
  have h2 := hB k h0 hb
  rw [← ht] at h2
  have la : (A.take k).length = k := by rw [List.length_take]; omega
  have lb : (B.take k).length = k := by rw [List.length_take]; omega
  exact (List.prefix_of_prefix_length_le h1 h2 (by omega)).eq_of_length (by omega)

theorem Hyp.weaken {K : Core} {T k t t' : Nat} (h : Hyp K T k t') (ht : t ≤ t') : Hyp K T k t :=
  fun T' h1 h2 h3 => h T' h1 (by omega) h3

theorem Hyp.anti {K K' : Core} {T k t t' : Nat} (h : Hyp K' T k t') (l : GLe K K')
    (hk : k ≤ (K.llog T).length) (ht : t ≤ t') : Hyp K T k t := by
  intro T' h1 h2 h3
  have h4 := h T' h1 (by omega) (by rw [l.lead T' h3]; exact h3)
  rwa [take_eq_of_prefix (l.llog T) hk, l.elog T' h3] at h4

theorem QA.mono {n : Nat} {K K' : Core} {T k : Nat} (h : QA n K T k) (l : GLe K K') :
    QA n K' T k :=
  majority_mono (fun j hj => by
    simp only [decide_eq_true_eq] at hj ⊢
    exact Nat.le_trans hj (l.da j T)) h

theorem Com.mono {n : Nat} {K K' : Core} {C : List Entry} {t t' : Nat} (h : Com n K C t)
    (l : GLe K K') (ht : t ≤ t') : Com n K' C t' := by
  rcases h with rfl | ⟨T, k, h1, h2, h3, h4, h5, h6⟩
  · exact .inl rfl
  · refine .inr ⟨T, k, by omega, h2, Nat.le_trans h3 (l.llog T).length_le, ?_, h5.mono l, ?_⟩
    · rw [← termAt_prefix (l.llog T) h3]; exact h4
    · rw [take_eq_of_prefix (l.llog T) h3]; exact h6

theorem Com.pref {n : Nat} {K : Core} {C C' : List Entry} {t : Nat} (h : Com n K C t)
    (hp : C' <+: C) : Com n K C' t := by
  rcases h with rfl | ⟨T, k, h1, h2, h3, h4, h5, h6⟩
  · exact .inl (List.prefix_nil.mp hp)
  · exact .inr ⟨T, k, h1, h2, h3, h4, h5, hp.trans h6⟩

theorem Node.mono {n : Nat} {K K' : Core} {d : Durable} {v : Nat → Option Server} {a : Nat → Nat}
    (h : Node n K d v a) (l : GLe K K') : Node n K' d v a where
  vote := h.vote
  vnone := h.vnone
  azero := h.azero
  alen T := Nat.le_trans (h.alen T) (l.llog T).length_le
  terms := h.terms
  good := h.good.mono l
  hist T k hk hH := by
    have hk' := Nat.le_trans hk (h.alen T)
    rw [take_eq_of_prefix (l.llog T) hk']
    exact h.hist T k hk (hH.anti l hk' (Nat.le_refl _))
  clen := h.clen
  com := h.com.mono l (Nat.le_refl _)

theorem VoteOK.mono {K K' : Core} {a a' : Nat → Nat} {T u u' : Nat} {A : List Entry}
    (h : VoteOK K a T u A) (l : GLe K K') (ha : ∀ T0, T0 < T → a' T0 ≤ a T0)
    (hlen : ∀ T0, a T0 ≤ (K.llog T0).length) (hu : u ≤ u') : VoteOK K' a' T u' A := by
  intro T0 k h1 h2 h3 h4
  have h5 : k ≤ a T0 := Nat.le_trans h2 (ha T0 h1)
  have h6 := Nat.le_trans h5 (hlen T0)
  rw [take_eq_of_prefix (l.llog T0) h6]
  refine h T0 k h1 h5 ?_ (h4.anti l h6 hu)
  rw [termAt_prefix (l.llog T0) h6]; exact h3

theorem MsgOK.mono {n n' : Nat} {K K' : Core} {r r' : Role} {t t' : Nat} {A A' : List Entry}
    {d d' : Durable} {v v' : Nat → Option Server} {a a' : Nat → Nat} {m : Message}
    (h : MsgOK n K r t A d v a m) (l : GLe K K') (hn : n' = n) (ht : d.term ≤ d'.term)
    (hv : ∀ c, v m.term = some c → v' m.term = some c) (ha : a m.term ≤ a' m.term)
    (hc : m.term ≤ d.term → r' = .candidate → t' = m.term →
      r = .candidate ∧ t = m.term ∧ A' = A)
    (hl : K.lead m.term = some m.source → r' = .leader → t' = m.term →
      r = .leader ∧ t = m.term ∧ d.log.length ≤ d'.log.length) :
    MsgOK n' K' r' t' A' d' v' a' m := by
  subst hn
  obtain ⟨src, dst, tm, body⟩ := m
  cases body with
  | voteRequest lt li =>
    simp only [MsgOK] at h ⊢ hc
    refine ⟨h.1, Nat.le_trans h.2.1 ht, fun h1 h2 => ?_⟩
    obtain ⟨h3, h4, h5⟩ := hc h.2.1 h1 h2
    rw [h5]; exact h.2.2 h3 h4
  | voteResponse gr =>
    simp only [MsgOK] at h ⊢ hv
    exact fun h1 => hv _ (h h1)
  | appendRequest kind prev pt es c =>
    simp only [MsgOK] at h ⊢ hl
    have hlead : K.lead tm ≠ none := by have := h.lead; simp at this; simp [this]
    have hlen := h.len
    have hclen := h.clen
    simp only at hlen hclen
    exact {
      lead := by rw [l.lead _ hlead]; exact h.lead
      ne := h.ne
      len := Nat.le_trans hlen (l.llog _).length_le
      ents := by
        have h1 := h.ents
        simp only at h1 ⊢
        have h2 := take_eq_of_prefix (l.llog tm) hlen
        rw [List.take_drop, h2, ← List.take_drop]
        exact h1
      pterm := by
        have h1 := h.pterm
        simp only at h1 ⊢
        rw [← termAt_prefix (l.llog tm) (by omega)]; exact h1
      clen := Nat.le_trans hclen (l.llog _).length_le
      com := by
        simp only
        rw [take_eq_of_prefix (l.llog tm) hclen]
        exact h.com.mono l (Nat.le_refl _)
      hb := fun h1 => by
        obtain ⟨h2, h3, h4⟩ := h.hb h1
        exact ⟨h2, h3, Nat.le_trans h4 (l.da _ _)⟩
      dur := fun h1 h2 => by
        obtain ⟨h3, h4, h5⟩ := hl h.lead h1 h2
        exact Nat.le_trans (h.dur h3 h4) h5 }
  | appendResponse kind ok idx =>
    simp only [MsgOK] at h ⊢ ha
    exact fun h1 => Nat.le_trans (h h1) ha

/-- A message of a server that is now a follower. -/
theorem MsgOK.follower {n : Nat} {K : Core} {r : Role} {t t' : Nat} {A A' : List Entry}
    {d d' : Durable} {v : Nat → Option Server} {a : Nat → Nat} {m : Message}
    (h : MsgOK n K r t A d v a m) (ht : d.term ≤ d'.term) :
    MsgOK n K .follower t' A' d' v a m :=
  h.mono (GLe.refl K) rfl ht (fun _ h => h) (Nat.le_refl _) (fun _ h => by cases h)
    (fun _ h => by cases h)

/-! ### Consequences of the invariant in one state -/

theorem uptodate {s : State} {g : Ghost} (h : Inv s g) {A B : List Entry} {T k t : Nat}
    (hA : Good g.K A) (hB : Good g.K B) (hAt : ∀ e, e ∈ A → e.term < t) (h0 : 0 < k)
    (hk : k ≤ (g.K.llog T).length) (hT : termAt (g.K.llog T) k = T)
    (hX : (g.K.llog T).take k <+: B)
    (hup : lastTerm B < lastTerm A ∨ lastTerm A = lastTerm B ∧ B.length ≤ A.length)
    (hH : Hyp g.K T k t) : (g.K.llog T).take k <+: A := by
  have hlk : ((g.K.llog T).take k).length = k := by rw [List.length_take]; omega
  have hkB : k ≤ B.length := by have := hX.length_le; omega
  have hB1 := hB.all (by omega)
  have hTB : T ≤ lastTerm B := by
    have h1 : termAt B k = T := by
      rw [← termAt_prefix hX (by omega), termAt_take (Nat.le_refl _), hT]
    obtain ⟨e, he, het⟩ := termAt_mem h0 hkB
    have := h.lterms _ _ (hB1.subset he)
    omega
  have hA0 : 0 < A.length := by
    rcases Nat.eq_zero_or_pos A.length with h1 | h1
    · have : lastTerm A = 0 := by simp [lastTerm, h1, termAt]
      omega
    · exact h1
  have hA1 := hA.all hA0
  have hTA : T ≤ lastTerm A := by omega
  obtain ⟨e, he, het⟩ := termAt_mem hA0 (Nat.le_refl _)
  have het' : e.term = lastTerm A := het
  rcases Nat.lt_or_eq_of_le hTA with hlt | heq
  · have hlead : g.K.lead (lastTerm A) ≠ none := by
      intro hn
      have h1 := hA1.length_le
      rw [h.nolead _ hn, List.length_nil] at h1
      omega
    have h1 := hH (lastTerm A) hlt (by have := hAt e he; omega) hlead
    have h2 := h.epref (lastTerm A)
    refine h1.trans (List.prefix_of_prefix_length_le h2 hA1 ?_)
    rcases Nat.lt_or_ge A.length (g.K.elog (lastTerm A)).length with h3 | h3
    · exfalso
      have h4 := List.prefix_of_prefix_length_le hA1 h2 (by omega)
      have := h.eterms _ _ (h4.subset he)
      omega
    · exact h3
  · have h3 : B.length ≤ A.length := by omega
    rw [← heq] at hA1
    exact List.prefix_of_prefix_length_le (List.take_prefix _ _) hA1 (by omega)

/-- Leader completeness: each later leader starts with what a majority acknowledged. -/
theorem LC {s : State} {g : Ghost} (h : Inv s g) {T k : Nat}
    (hT : termAt (g.K.llog T) k = T) (hQ : QA s.n g.K T k) :
    ∀ T', T < T' → g.K.lead T' ≠ none → (g.K.llog T).take k <+: g.K.elog T' := by
  intro T'
  induction T' using Nat.strongRecOn with
  | ind T' ih =>
    intro hlt hl
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hl
    obtain ⟨Q, hQm, hQv⟩ := h.elect T' i hi
    obtain ⟨j, _, h1, h2⟩ := majority_inter hQ hQm
    simp only [decide_eq_true_eq] at h1
    exact (hQv j h2).2 T k hlt h1 hT (fun T2 h3 h4 h5 => ih T2 h4 h3 h5)

theorem lead_of_len {s : State} {g : Ghost} (h : Inv s g) {T : Nat}
    (hl : 0 < (g.K.llog T).length) : g.K.lead T ≠ none := by
  intro hn
  rw [h.nolead T hn] at hl
  simp at hl

theorem Com.elog {s : State} {g : Ghost} (h : Inv s g) {C : List Entry} {t T' : Nat}
    (hc : Com s.n g.K C t) (ht : t < T') (hl : g.K.lead T' ≠ none) : C <+: g.K.elog T' := by
  rcases hc with rfl | ⟨T, k, h1, h2, h3, h4, h5, h6⟩
  · exact List.nil_prefix
  · exact h6.trans (LC h h4 h5 T' (by omega) hl)

theorem Com.llog {s : State} {g : Ghost} (h : Inv s g) {C : List Entry} {t T' : Nat}
    (hc : Com s.n g.K C t) (ht : t ≤ T') (hl : g.K.lead T' ≠ none) : C <+: g.K.llog T' := by
  rcases hc with rfl | ⟨T, k, h1, h2, h3, h4, h5, h6⟩
  · exact List.nil_prefix
  · rcases Nat.lt_or_ge T T' with h7 | h7
    · exact h6.trans ((LC h h4 h5 T' h7 hl).trans (h.epref T'))
    · obtain rfl : T = T' := by omega
      exact h6.trans (List.take_prefix _ _)

theorem Com.total {s : State} {g : Ghost} (h : Inv s g) {C1 C2 : List Entry} {t1 t2 : Nat}
    (h1 : Com s.n g.K C1 t1) (h2 : Com s.n g.K C2 t2) : C1 <+: C2 ∨ C2 <+: C1 := by
  rcases h1 with rfl | ⟨T1, k1, a1, a2, a3, a4, a5, a6⟩
  · exact .inl List.nil_prefix
  rcases h2 with rfl | ⟨T2, k2, b1, b2, b3, b4, b5, b6⟩
  · exact .inr List.nil_prefix
  have l1 := lead_of_len h (T := T1) (by omega)
  have l2 := lead_of_len h (T := T2) (by omega)
  have c1 : Com s.n g.K C1 T1 := .inr ⟨T1, k1, Nat.le_refl _, a2, a3, a4, a5, a6⟩
  have c2 : Com s.n g.K C2 T2 := .inr ⟨T2, k2, Nat.le_refl _, b2, b3, b4, b5, b6⟩
  rcases Nat.le_total T1 T2 with h | h'
  · exact List.prefix_or_prefix_of_prefix (c1.llog ‹_› h l2) (c2.llog ‹_› (Nat.le_refl _) l2)
  · exact List.prefix_or_prefix_of_prefix (c1.llog ‹_› (Nat.le_refl _) l1) (c2.llog ‹_› h' l1)

/-- What is committed at the term of a leader is in the durable log of the leader. -/
theorem lead_bound {s : State} {g : Ghost} (h : Inv s g) {i : Server} (hr : s.role i = .leader)
    {C : List Entry} (hc : Com s.n g.K C (s.term i)) : C.length ≤ (s.durable i).log.length := by
  have hl := h.lead i hr
  rcases hc with rfl | ⟨T, k, h1, h2, h3, h4, h5, h6⟩
  · simp
  rcases Nat.lt_or_ge T (s.term i) with h7 | h7
  · exact (h6.trans ((LC h h4 h5 _ h7 (by rw [hl.lead]; simp)).trans hl.elog)).length_le
  · obtain rfl : T = s.term i := by omega
    obtain ⟨j, _, h8, _⟩ := majority_inter h5 h5
    simp only [decide_eq_true_eq] at h8
    have h9 := h6.length_le
    rw [List.length_take] at h9
    have := hl.dal j
    omega

/-! ### Small steps that keep the invariant -/

theorem take_mono_prefix (A : List Entry) {k m : Nat} (h : k ≤ m) : A.take k <+: A.take m := by
  rw [← take_take_le A h]; exact List.take_prefix _ _

theorem Node.raise {n : Nat} {K : Core} {d : Durable} {v : Nat → Option Server} {a : Nat → Nat}
    (h : Node n K d v a) {t : Nat} (ht : d.term < t) :
    Node n K ⟨t, none, d.log, d.commit⟩ v a where
  vote := (h.vnone t ht).symm
  vnone T hT := h.vnone T (Nat.lt_trans ht hT)
  azero T hT := h.azero T (Nat.lt_trans ht hT)
  alen := h.alen
  terms e he := Nat.le_trans (h.terms e he) (Nat.le_of_lt ht)
  good := h.good
  hist T k hk hH := h.hist T k hk (hH.weaken (Nat.succ_le_succ (Nat.le_of_lt ht)))
  clen := h.clen
  com := h.com.mono (GLe.refl _) (Nat.le_of_lt ht)

theorem Node.cast {n : Nat} {K : Core} {t c : Nat} {w : Option Server} {A : List Entry}
    {v : Nat → Option Server} {a : Nat → Nat} (h : Node n K ⟨t, w, A, c⟩ v a) (j : Server) :
    Node n K ⟨t, some j, A, c⟩ (set v t (some j)) a where
  vote := (set_same _ _ _).symm
  vnone T hT := by rw [set_ne _ _ (Nat.ne_of_gt hT)]; exact h.vnone T hT
  azero := h.azero
  alen := h.alen
  terms := h.terms
  good := h.good
  hist := h.hist
  clen := h.clen
  com := h.com

theorem inv_messages {s : State} {g : Ghost} (h : Inv s g) {M : Bag}
    (hM : ∀ m, 0 < M m → 0 < s.messages m) : Inv { s with messages := M } g :=
  { h with net := fun m hm => h.net m (hM m hm) }

theorem inv_remove {s : State} {g : Ghost} (h : Inv s g) (m : Message) :
    Inv { s with messages := remove m s.messages } g :=
  inv_messages h fun x hx => by
    by_cases e : x = m
    · simp only [remove, if_pos e] at hx; omega
    · simpa [remove, e] using hx

theorem inv_pending {s : State} {g : Ghost} (h : Inv s g) {m : Message} (hm : PendOK s g m) :
    Inv { s with pending := add m s.pending } g :=
  { h with
    pend := fun x hx => by
      by_cases e : x = m
      · subst e; exact hm
      · exact h.pend x (by simpa [add, e] using hx) }

theorem inv_reply {s : State} {g : Ghost} (h : Inv s g) {r : Message} (hr : PendOK s g r)
    (m : Message) : Inv (reply s r m) g :=
  inv_remove (inv_pending h hr) m

theorem inv_follower {s : State} {g : Ghost} (h : Inv s g) (i : Server) :
    Inv { s with role := set s.role i .follower } g := by
  refine { h with cand := ?_, lead := ?_, net := ?_, pend := ?_ }
  · intro j hj
    by_cases e : j = i
    · subst e; simp [set] at hj
    · exact h.cand j (by simpa [set, e] using hj)
  · intro j hj
    by_cases e : j = i
    · subst e; simp [set] at hj
    · exact h.lead j (by simpa [set, e] using hj)
  · intro m hm
    have h1 := h.net m hm
    by_cases e : m.source = i
    · have e1 : set s.role i Role.follower m.source = .follower := by rw [e, set_same]
      simp only [NetOK, e1]
      exact MsgOK.follower h1 (Nat.le_refl _)
    · simp only [NetOK, set_ne _ _ e]
      exact h1
  · intro m hm
    have h1 := h.pend m hm
    by_cases e : m.source = i
    · have e1 : set s.role i Role.follower m.source = .follower := by rw [e, set_same]
      simp only [PendOK, e1]
      exact MsgOK.follower h1 (Nat.le_refl _)
    · simp only [PendOK, set_ne _ _ e]
      exact h1

theorem inv_follow {s : State} {g : Ghost} (h : Inv s g) {i : Server} {t : Nat}
    (ht : s.term i < t) : Inv (follow s i t) g := by
  have o : ∀ j, j ≠ i → (follow s i t).term j = s.term j ∧ (follow s i t).role j = s.role j ∧
      (follow s i t).vote j = s.vote j := fun j e => by simp [follow, set, e]
  have y : (follow s i t).term i = t ∧ (follow s i t).role i = .follower ∧
      (follow s i t).vote i = none := by simp [follow, set]
  refine { h with vol := ?_, extT := ?_, cand := ?_, lead := ?_, net := ?_, pend := ?_ }
  · intro j
    by_cases e : j = i
    · subst e
      have e1 : volOf (follow s j t) j = ⟨t, none, s.log j, s.commit j⟩ := by
        simp [volOf, follow, set]
      rw [e1]
      exact (h.vol j).raise ht
    · have e1 : volOf (follow s i t) j = volOf s j := by simp [volOf, follow, set, e]
      rw [e1]; exact h.vol j
  · intro j
    have h1 := h.extT j
    by_cases e : j = i
    · subst e; rw [y.1]; exact Nat.le_trans h1 (Nat.le_of_lt ht)
    · rw [(o j e).1]; exact h1
  · intro j hj
    by_cases e : j = i
    · subst e; rw [y.2.1] at hj; cases hj
    · obtain ⟨o1, o2, o3⟩ := o j e
      rw [o1, o3]; exact h.cand j (o2 ▸ hj)
  · intro j hj
    by_cases e : j = i
    · subst e; rw [y.2.1] at hj; cases hj
    · obtain ⟨o1, o2, o3⟩ := o j e
      rw [o1]; exact h.lead j (o2 ▸ hj)
  · intro m hm
    have h1 := h.net m hm
    by_cases e : m.source = i
    · unfold NetOK
      rw [show (follow s i t).role m.source = .follower by rw [e]; exact y.2.1]
      exact MsgOK.follower h1 (Nat.le_refl _)
    · obtain ⟨o1, o2, o3⟩ := o _ e
      unfold NetOK
      rw [o1, o2]; exact h1
  · intro m hm
    have h1 := h.pend m hm
    by_cases e : m.source = i
    · unfold PendOK
      rw [show (follow s i t).role m.source = .follower by rw [e]; exact y.2.1]
      refine MsgOK.follower h1 ?_
      show s.term m.source ≤ (follow s i t).term m.source
      rw [e, y.1]; exact Nat.le_of_lt ht
    · obtain ⟨o1, o2, o3⟩ := o _ e
      have e1 : volOf (follow s i t) m.source = volOf s m.source := by
        simp [volOf, follow, set, e]
      unfold PendOK
      rw [o1, o2, e1]; exact h1

theorem inv_ack {s : State} {g : Ghost} (h : Inv s g) {j : Server} {k : Nat}
    (hl : k ≤ (g.K.llog (s.term j)).length) (hp : (g.K.llog (s.term j)).take k <+: s.log j)
    (hb : ∀ i, i ≠ j → s.role i = .leader → s.term i = s.term j →
      k ≤ (s.durable i).log.length) :
    Inv s { g with
      va := set g.va j (set (g.va j) (s.term j) (max (g.va j (s.term j)) k)) } := by
  refine { h with vol := ?_, extA := ?_, extL := ?_, cand := ?_, lead := ?_, pend := ?_ }
  · intro x
    dsimp only
    by_cases e : x = j
    · subst e
      have hv := h.vol x
      rw [set_same]
      exact { hv with
        azero := fun T hT => by
          rw [set_ne _ _ (Nat.ne_of_gt (show s.term x < T from hT))]; exact hv.azero T hT
        alen := fun T => by
          by_cases e : T = s.term x
          · subst e; rw [set_same]; exact Nat.max_le.mpr ⟨hv.alen _, hl⟩
          · rw [set_ne _ _ e]; exact hv.alen T
        hist := fun T k' hk hH => by
          by_cases e : T = s.term x
          · subst e; rw [set_same] at hk
            rcases Nat.le_total (g.va x (s.term x)) k with h1 | h1
            · rw [Nat.max_eq_right h1] at hk
              exact (take_mono_prefix _ hk).trans hp
            · rw [Nat.max_eq_left h1] at hk; exact hv.hist _ k' hk hH
          · rw [set_ne _ _ e] at hk; exact hv.hist T k' hk hH }
    · rw [set_ne _ _ e]; exact h.vol x
  · intro x T hT
    dsimp only
    by_cases e : x = j
    · subst e
      have h1 := h.extT x
      rw [set_same, set_ne _ _ (show T ≠ s.term x by omega)]
      exact h.extA x T hT
    · rw [set_ne _ _ e]; exact h.extA x T hT
  · intro x T
    dsimp only
    by_cases e : x = j
    · subst e; rw [set_same]
      by_cases e : T = s.term x
      · subst e; rw [set_same]; exact Nat.le_trans (h.extL x _) (Nat.le_max_left _ _)
      · rw [set_ne _ _ e]; exact h.extL x T
    · rw [set_ne _ _ e]; exact h.extL x T
  · intro c hc
    have hc' := h.cand c hc
    exact { hc' with
      votesV := by
        intro x hx
        dsimp only at hx ⊢
        by_cases e : x = j
        · subst e; rw [set_same]
          have h2 : s.term c ≤ s.term x := by
            rcases Nat.lt_or_ge (s.term x) (s.term c) with h1 | h1
            · have h3 := (h.vol x).vnone _ h1; rw [h3] at hx; cases hx
            · exact h1
          refine (hc'.votesV x hx).mono (GLe.refl _) (fun T0 h0 => ?_) (h.vol x).alen
            (Nat.le_refl _)
          rw [set_ne _ _ (show T0 ≠ s.term x by omega)]; exact Nat.le_refl _
        · rw [set_ne _ _ e]; exact hc'.votesV x hx }
  · intro i hi
    have hi' := h.lead i hi
    exact { hi' with
      val := by
        intro x hx
        dsimp only
        by_cases e : x = j
        · subst e; rw [set_same]
          by_cases e : s.term i = s.term x
          · have h1 := hi'.val x hx
            rw [e] at h1 ⊢
            rw [set_same]; exact Nat.max_le.mpr ⟨h1, hb i (Ne.symm hx) hi e⟩
          · rw [set_ne _ _ e]; exact hi'.val x hx
        · rw [set_ne _ _ e]; exact hi'.val x hx }
  · intro m hm
    have h1 := h.pend m hm
    refine MsgOK.mono h1 (GLe.refl _) rfl (Nat.le_refl _) (fun _ h => h) ?_
      (fun _ h1 h2 => ⟨h1, h2, rfl⟩) (fun _ h1 h2 => ⟨h1, h2, Nat.le_refl _⟩)
    dsimp only
    by_cases e : m.source = j
    · rw [e, set_same]
      by_cases e : m.term = s.term j
      · rw [e, set_same]; exact Nat.le_max_left _ _
      · rw [set_ne _ _ e]; exact Nat.le_refl _
    · rw [set_ne _ _ e]; exact Nat.le_refl _

theorem inv_commit {s : State} {g : Ghost} (h : Inv s g) {j : Server} {c : Nat}
    (hl : c ≤ (s.log j).length) (hc : Com s.n g.K ((s.log j).take c) (s.term j)) :
    Inv { s with commit := set s.commit j c } g := by
  refine { h with vol := ?_ }
  intro x
  by_cases e : x = j
  · subst e
    have e1 : volOf { s with commit := set s.commit x c } x =
        ⟨s.term x, s.vote x, s.log x, c⟩ := by simp [volOf, set]
    rw [e1]
    exact { h.vol x with clen := hl, com := hc }
  · have e1 : volOf { s with commit := set s.commit j c } x = volOf s x := by
      simp [volOf, set, e]
    rw [e1]; exact h.vol x

theorem inv_log {s : State} {g : Ghost} (h : Inv s g) {j : Server} {A : List Entry}
    (hr : s.role j = .follower) (ht : ∀ e, e ∈ A → e.term ≤ s.term j) (hg : Good g.K A)
    (hh : ∀ T k, k ≤ g.va j T → Hyp g.K T k (s.term j + 1) → (g.K.llog T).take k <+: A)
    (hc : s.commit j ≤ A.length)
    (hcc : A.take (s.commit j) = (s.log j).take (s.commit j)) :
    Inv { s with log := set s.log j A } g := by
  refine { h with vol := ?_, cand := ?_, lead := ?_, net := ?_, pend := ?_ }
  · intro x
    by_cases e : x = j
    · subst e
      have e1 : volOf { s with log := set s.log x A } x =
          ⟨s.term x, s.vote x, A, s.commit x⟩ := by simp [volOf, set]
      rw [e1]
      have hv := h.vol x
      exact { hv with
        terms := ht, good := hg, hist := hh, clen := hc
        com := by dsimp only; rw [hcc]; exact hv.com }
    · have e1 : volOf { s with log := set s.log j A } x = volOf s x := by
        simp [volOf, set, e]
      rw [e1]; exact h.vol x
  · intro c hx
    dsimp only at hx ⊢
    have e : c ≠ j := by rintro rfl; rw [hr] at hx; cases hx
    rw [set_ne _ _ e]; exact h.cand c hx
  · intro c hx
    dsimp only at hx ⊢
    have e : c ≠ j := by rintro rfl; rw [hr] at hx; cases hx
    rw [set_ne _ _ e]; exact h.lead c hx
  · intro m hm
    have h1 := h.net m hm
    unfold NetOK at h1 ⊢
    dsimp only
    by_cases e : m.source = j
    · rw [e, hr] at h1 ⊢; exact MsgOK.follower h1 (Nat.le_refl _)
    · rw [set_ne _ _ e]; exact h1
  · intro m hm
    have h1 := h.pend m hm
    unfold PendOK at h1 ⊢
    by_cases e : m.source = j
    · dsimp only
      rw [e, hr] at h1 ⊢; exact MsgOK.follower h1 (Nat.le_refl _)
    · have e1 : volOf { s with log := set s.log j A } m.source = volOf s m.source := by
        simp [volOf, set, e]
      rw [e1]
      dsimp only
      rw [set_ne _ _ e]; exact h1

theorem inv_granted {s : State} {g : Ghost} (h : Inv s g) {R G : Server → Server → Bool}
    (hG : ∀ i j, s.role i = .candidate → G i j = true → g.dv j (s.term i) = some i) :
    Inv { s with responded := R, granted := G } g :=
  { h with cand := fun i hi => { h.cand i hi with granted := fun j hj => hG i j hi hj } }

theorem inv_matched {s : State} {g : Ghost} (h : Inv s g) {M : Server → Server → Nat}
    (hM : ∀ i j, s.role i = .leader → M i j ≤ g.K.da j (s.term i)) :
    Inv { s with matched := M } g :=
  { h with lead := fun i hi => { h.lead i hi with mat := fun j => hM i j hi } }

theorem inv_record {s t : State} {g : Ghost} (h : Inv t g) (hc : t.committed = s.committed)
    (he : t.elected = s.elected)
    (hl : ∀ i, s.role i ≠ .leader → t.role i = .leader → g.K.elog (t.term i) = t.log i) :
    Inv (record s t) g := by
  refine { h with comm := ?_, elec := ?_ }
  · rintro ⟨i, tm, es⟩ hcc
    simp only [record, Bool.or_eq_true, decide_eq_true_eq] at hcc
    rcases hcc with h1 | ⟨_, h2⟩
    · exact h.comm _ (by rw [hc]; exact h1)
    · simp only [Event.mk.injEq, true_and] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact (h.vol i).com
  · rintro ⟨i, tm, es⟩ hee
    simp only [record, Bool.or_eq_true, decide_eq_true_eq] at hee
    rcases hee with h1 | ⟨h1, h2, h3⟩
    · exact h.elec _ (by rw [he]; exact h1)
    · simp only [Event.mk.injEq, true_and] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨by dsimp only; rw [(h.lead _ h2).lead]; simp, hl _ h1 h2⟩

theorem inv_castVote {s : State} {g : Ghost} (h : Inv s g) {j c : Server}
    (hv : s.vote j = none ∨ s.vote j = some c) (hne : j ≠ c)
    (hd : s.term j ≤ (s.durable c).term)
    (hup : s.role c = .candidate → s.term c = s.term j →
      lastTerm (s.log j) < lastTerm (s.log c) ∨
      lastTerm (s.log c) = lastTerm (s.log j) ∧ (s.log j).length ≤ (s.log c).length) :
    Inv { s with vote := set s.vote j (some c) }
      { g with vv := set g.vv j (set (g.vv j) (s.term j) (some c)) } := by
  have hv' : g.vv j (s.term j) = none ∨ g.vv j (s.term j) = some c := by
    have h1 : s.vote j = g.vv j (s.term j) := (h.vol j).vote
    rw [← h1]; exact hv
  have k1 : ∀ x T c', g.vv x T = some c' →
      set g.vv j (set (g.vv j) (s.term j) (some c)) x T = some c' := by
    intro x T c' hx
    by_cases e : x = j
    · subst e; rw [set_same]
      by_cases e : T = s.term x
      · subst e; rw [set_same]
        rcases hv' with h1 | h1 <;> rw [h1] at hx
        · cases hx
        · exact hx
      · rw [set_ne _ _ e]; exact hx
    · rw [set_ne _ _ e]; exact hx
  have k2 : ∀ x T c', set g.vv j (set (g.vv j) (s.term j) (some c)) x T = some c' →
      g.vv x T = some c' ∨ (x = j ∧ T = s.term j ∧ c' = c) := by
    intro x T c' hx
    by_cases e : x = j
    · subst e; rw [set_same] at hx
      by_cases e : T = s.term x
      · subst e; rw [set_same] at hx; cases hx; exact .inr ⟨rfl, rfl, rfl⟩
      · rw [set_ne _ _ e] at hx; exact .inl hx
    · rw [set_ne _ _ e] at hx; exact .inl hx
  refine { h with vol := ?_, extV := ?_, vdst := ?_, cand := ?_, pend := ?_ }
  · intro x
    dsimp only
    by_cases e : x = j
    · subst e
      have e1 : volOf { s with vote := set s.vote x (some c) } x =
          ⟨s.term x, some c, s.log x, s.commit x⟩ := by simp [volOf, set]
      rw [e1, set_same]
      exact (h.vol x).cast c
    · have e1 : volOf { s with vote := set s.vote j (some c) } x = volOf s x := by
        simp [volOf, set, e]
      rw [e1, set_ne _ _ e]; exact h.vol x
  · exact fun x T c' hx => k1 _ _ _ (h.extV x T c' hx)
  · intro x c' T hx hne'
    rcases k2 _ _ _ hx with h1 | ⟨rfl, rfl, rfl⟩
    · exact h.vdst x c' T h1 hne'
    · exact hd
  · intro i hi
    have hi' := h.cand i hi
    have e : i ≠ j := by
      rintro rfl
      have h1 : s.vote i = some i := hi'.vote
      rcases hv with h2 | h2 <;> rw [h1] at h2
      · cases h2
      · injection h2 with h2; exact hne h2
    dsimp only
    rw [set_ne _ _ e]
    refine { hi' with votesV := ?_ }
    intro x hx
    rcases k2 _ _ _ hx with h1 | ⟨rfl, h2, rfl⟩
    · exact hi'.votesV x h1
    · intro T0 k h3 h4 h5 h6
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · simp
      have hx' := h.vol x
      have h7 := hx'.hist T0 k h4 (h6.weaken (by show s.term x + 1 ≤ _; omega))
      refine uptodate h (h.vol i).good hx'.good ?_ h0 (Nat.le_trans h4 (hx'.alen T0)) h5 h7
        (hup hi h2) h6
      intro e he
      have : e.term ≤ s.term i := (h.vol i).terms e he
      omega
  · intro m hm
    exact MsgOK.mono (h.pend m hm) (GLe.refl _) rfl (Nat.le_refl _) (fun c' => k1 _ _ c')
      (Nat.le_refl _) (fun _ h1 h2 => ⟨h1, h2, rfl⟩) (fun _ h1 h2 => ⟨h1, h2, Nat.le_refl _⟩)

theorem inv_timeout {s : State} {g : Ghost} (h : Inv s g) {i : Server}
    (hr : s.role i ≠ .leader) :
    Inv { s with
        role := set s.role i .candidate
        term := set s.term i (s.term i + 1)
        vote := set s.vote i (some i)
        responded := set s.responded i fun _ => false
        granted := set s.granted i fun _ => false }
      { g with vv := set g.vv i (set (g.vv i) (s.term i + 1) (some i)) } := by
  have hdt := h.extT i
  have k1 : ∀ x T c', g.vv x T = some c' →
      set g.vv i (set (g.vv i) (s.term i + 1) (some i)) x T = some c' := by
    intro x T c' hx
    by_cases e : x = i
    · subst e; rw [set_same]
      by_cases e : T = s.term x + 1
      · subst e
        have h1 := (h.vol x).vnone (s.term x + 1) (Nat.lt_succ_self _)
        rw [h1] at hx; cases hx
      · rw [set_ne _ _ e]; exact hx
    · rw [set_ne _ _ e]; exact hx
  have k2 : ∀ x T c', set g.vv i (set (g.vv i) (s.term i + 1) (some i)) x T = some c' →
      g.vv x T = some c' ∨ (x = i ∧ T = s.term i + 1 ∧ c' = i) := by
    intro x T c' hx
    by_cases e : x = i
    · subst e; rw [set_same] at hx
      by_cases e : T = s.term x + 1
      · subst e; rw [set_same] at hx; cases hx; exact .inr ⟨rfl, rfl, rfl⟩
      · rw [set_ne _ _ e] at hx; exact .inl hx
    · rw [set_ne _ _ e] at hx; exact .inl hx
  -- nobody voted for `i` in its new term
  have k3 : ∀ x, g.vv x (s.term i + 1) ≠ some i := by
    intro x hx
    by_cases e : x = i
    · subst e
      have h1 := (h.vol x).vnone (s.term x + 1) (Nat.lt_succ_self _)
      rw [h1] at hx; cases hx
    · have := h.vdst x i _ hx e; omega
  refine { h with vol := ?_, extT := ?_, extV := ?_, vdst := ?_, cand := ?_, lead := ?_, net := ?_, pend := ?_ }
  · intro x
    by_cases e : x = i
    · subst e
      have h1 := ((h.vol x).raise (Nat.lt_succ_self _)).cast x
      simpa [volOf, set] using h1
    · have h1 := h.vol x
      simpa [volOf, set, e] using h1
  · intro x
    have h1 := h.extT x
    dsimp only
    by_cases e : x = i
    · subst e; rw [set_same]; omega
    · rw [set_ne _ _ e]; exact h1
  · exact fun x T c' hx => k1 _ _ _ (h.extV x T c' hx)
  · intro x c' T hx hne'
    rcases k2 _ _ _ hx with h1 | ⟨rfl, rfl, rfl⟩
    · exact h.vdst x c' T h1 hne'
    · exact absurd rfl hne'
  · intro c hc
    dsimp only at hc ⊢
    by_cases e : c = i
    · subst e
      simp only [set_same]
      exact {
        vote := rfl
        log := fun h1 => by omega
        granted := fun j h1 => by cases h1
        notlead := by
          intro h1
          obtain ⟨Q, hQ, hQv⟩ := h.elect _ _ h1
          obtain ⟨j, _, h2, _⟩ := majority_inter hQ hQ
          exact k3 j (h.extV _ _ _ (hQv j h2).1)
        votesV := by
          intro x hx
          rcases k2 _ _ _ hx with h1 | ⟨rfl, _, _⟩
          · exact absurd h1 (k3 x)
          · intro T0 k h3 h4 h5 h6
            exact (h.vol x).hist T0 k h4 (h6.weaken (Nat.le_succ _))
        votesD := by
          intro x hx
          exact absurd (h.extV _ _ _ hx) (k3 x) }
    · simp only [set_ne _ _ e] at hc ⊢
      have hc' := h.cand c hc
      refine { hc' with votesV := ?_ }
      intro x hx
      rcases k2 _ _ _ hx with h1 | ⟨_, _, h1⟩
      · exact hc'.votesV x h1
      · exact absurd h1 e
  · intro c hc
    dsimp only at hc ⊢
    by_cases e : c = i
    · subst e; rw [set_same] at hc; cases hc
    · simp only [set_ne _ _ e] at hc ⊢
      exact h.lead c hc
  · intro m hm
    have h1 := h.net m hm
    unfold NetOK at h1 ⊢
    dsimp only
    by_cases e : m.source = i
    · rw [e] at h1 ⊢
      simp only [set_same]
      refine MsgOK.mono h1 (GLe.refl _) rfl (Nat.le_refl _) (fun _ h => h) (Nat.le_refl _) ?_
        (fun _ h => by cases h)
      intro h2 _ h3; omega
    · simp only [set_ne _ _ e]; exact h1
  · intro m hm
    have h1 := h.pend m hm
    unfold PendOK at h1 ⊢
    dsimp only
    by_cases e : m.source = i
    · have e1 : volOf { s with
          role := set s.role i .candidate
          term := set s.term i (s.term i + 1)
          vote := set s.vote i (some i)
          responded := set s.responded i fun _ => false
          granted := set s.granted i fun _ => false } i =
          ⟨s.term i + 1, some i, s.log i, s.commit i⟩ := by simp [volOf, set]
      rw [e] at h1 ⊢
      rw [e1]
      simp only [set_same]
      refine MsgOK.mono h1 (GLe.refl _) rfl (Nat.le_succ _) ?_ (Nat.le_refl _) ?_
        (fun _ h => by cases h)
      · intro c' h2
        have := k1 i m.term c' h2
        rwa [set_same] at this
      · intro h2 _ h3
        have h2 : m.term ≤ s.term i := h2
        omega
    · have e1 : volOf { s with
          role := set s.role i .candidate
          term := set s.term i (s.term i + 1)
          vote := set s.vote i (some i)
          responded := set s.responded i fun _ => false
          granted := set s.granted i fun _ => false } m.source = volOf s m.source := by
        simp [volOf, set, e]
      rw [e1]
      simp only [set_ne _ _ e]; exact h1

theorem inv_restart {s : State} {g : Ghost} (h : Inv s g) (i : Server) :
    Inv (protocolStep s (.restart i))
      { g with vv := set g.vv i (g.dv i), va := set g.va i (g.K.da i) } := by
  have y : volOf (protocolStep s (.restart i)) i = s.durable i ∧
      (protocolStep s (.restart i)).role i = .follower ∧
      (protocolStep s (.restart i)).term i = (s.durable i).term := by
    simp [volOf, protocolStep, set]
  have o : ∀ j, j ≠ i → volOf (protocolStep s (.restart i)) j = volOf s j ∧
      (protocolStep s (.restart i)).role j = s.role j ∧
      (protocolStep s (.restart i)).term j = s.term j ∧
      (protocolStep s (.restart i)).log j = s.log j ∧
      (protocolStep s (.restart i)).vote j = s.vote j ∧
      (protocolStep s (.restart i)).granted j = s.granted j ∧
      (protocolStep s (.restart i)).matched j = s.matched j := fun j e => by
    simp [volOf, protocolStep, set, e]
  have p : ∀ m, 0 < (protocolStep s (.restart i)).pending m → m.source ≠ i ∧ 0 < s.pending m := by
    intro m hm
    by_cases e : m.source = i
    · simp [protocolStep, cleared, e] at hm
    · exact ⟨e, by simpa [protocolStep, cleared, e] using hm⟩
  refine { h with
    vol := ?_, extT := ?_, extA := ?_, extL := ?_, extV := ?_, vdst := ?_
    cand := ?_, lead := ?_, net := ?_, pend := ?_ }
  · intro j
    dsimp only
    by_cases e : j = i
    · subst e; rw [y.1, set_same, set_same]; exact h.dur j
    · rw [(o j e).1, set_ne _ _ e, set_ne _ _ e]; exact h.vol j
  · intro j
    by_cases e : j = i
    · subst e; rw [y.2.2]; exact Nat.le_refl _
    · rw [(o j e).2.2.1]; exact h.extT j
  · intro j T hT
    dsimp only
    by_cases e : j = i
    · subst e; rw [set_same]
    · rw [set_ne _ _ e]; exact h.extA j T hT
  · intro j T
    dsimp only
    by_cases e : j = i
    · subst e; rw [set_same]; exact Nat.le_refl _
    · rw [set_ne _ _ e]; exact h.extL j T
  · intro j T c hc
    dsimp only
    by_cases e : j = i
    · subst e; rw [set_same]; exact hc
    · rw [set_ne _ _ e]; exact h.extV j T c hc
  · intro j c T hc hne
    dsimp only at hc
    by_cases e : j = i
    · subst e; rw [set_same] at hc; exact h.vdst j c T (h.extV j T c hc) hne
    · rw [set_ne _ _ e] at hc; exact h.vdst j c T hc hne
  · intro c hc
    by_cases e : c = i
    · subst e; rw [y.2.1] at hc; cases hc
    · obtain ⟨_, o1, o2, o3, o4, o5, o6⟩ := o c e
      rw [o1] at hc
      rw [o2, o3, o4, o5]
      have hc' := h.cand c hc
      exact { hc' with
        votesV := by
          intro j hj
          dsimp only at hj ⊢
          by_cases e2 : j = i
          · subst e2; rw [set_same] at hj ⊢; exact hc'.votesD j hj
          · rw [set_ne _ _ e2] at hj ⊢; exact hc'.votesV j hj }
  · intro c hc
    by_cases e : c = i
    · subst e; rw [y.2.1] at hc; cases hc
    · obtain ⟨_, o1, o2, o3, o4, o5, o6⟩ := o c e
      rw [o1] at hc
      rw [o2, o3, o6]
      have hc' := h.lead c hc
      exact { hc' with
        val := by
          intro j hj
          dsimp only
          by_cases e2 : j = i
          · subst e2; rw [set_same]; exact hc'.dal j
          · rw [set_ne _ _ e2]; exact hc'.val j hj }
  · intro m hm
    have h1 := h.net m hm
    unfold NetOK at h1 ⊢
    by_cases e : m.source = i
    · rw [show (protocolStep s (.restart i)).role m.source = .follower by rw [e]; exact y.2.1]
      exact MsgOK.follower h1 (Nat.le_refl _)
    · obtain ⟨_, o1, o2, o3, o4, o5, o6⟩ := o _ e
      rw [o1, o2, o3]; exact h1
  · intro m hm
    obtain ⟨e, hm⟩ := p m hm
    have h1 := h.pend m hm
    obtain ⟨o0, o1, o2, o3, o4, o5, o6⟩ := o _ e
    unfold PendOK at h1 ⊢
    dsimp only
    rw [o0, o1, o2, o3, set_ne _ _ e, set_ne _ _ e]; exact h1

theorem Com.zero {n : Nat} {K : Core} {C : List Entry} {t : Nat} (h : Com 0 K C t) :
    Com n K C t := by
  rcases h with rfl | ⟨T, k, h1, h2, h3, h4, h5, h6⟩
  · exact .inl rfl
  · unfold QA at h5
    rw [majority_zero] at h5
    cases h5

theorem Node.zero {n : Nat} {K : Core} {d : Durable} {v : Nat → Option Server} {a : Nat → Nat}
    (h : Node 0 K d v a) : Node n K d v a :=
  { h with com := h.com.zero }

theorem MsgOK.zero {n : Nat} {K : Core} {r : Role} {t : Nat} {A : List Entry} {d : Durable}
    {v : Nat → Option Server} {a : Nat → Nat} {m : Message} (h : MsgOK 0 K r t A d v a m) :
    MsgOK n K r t A d v a m := by
  obtain ⟨src, dst, tm, body⟩ := m
  cases body with
  | voteRequest lt li => exact h
  | voteResponse gr => exact h
  | appendRequest kind prev pt es c =>
    simp only [MsgOK] at h ⊢
    exact { h with com := h.com.zero }
  | appendResponse kind ok idx => exact h

theorem inv_start {s : State} {g : Ghost} (h : Inv s g) (hn : s.n = 0) (n : Nat) :
    Inv { s with n := n } g := by
  refine { h with elect := ?_, vol := ?_, dur := ?_, net := ?_, pend := ?_, comm := ?_ }
  · intro T i hi
    obtain ⟨Q, hQ, _⟩ := h.elect T i hi
    rw [hn, majority_zero] at hQ
    cases hQ
  · intro i; exact (hn ▸ h.vol i).zero
  · intro i; exact (hn ▸ h.dur i).zero
  · intro m hm
    have h1 := h.net m hm
    unfold NetOK at h1 ⊢
    rw [hn] at h1
    exact h1.zero
  · intro m hm
    have h1 := h.pend m hm
    unfold PendOK at h1 ⊢
    rw [hn] at h1
    exact h1.zero
  · intro c hc
    exact (hn ▸ h.comm c hc).zero

/-- `ready` writes the volatile state to disk, then sends the pending messages. -/
theorem inv_ready {s : State} {g : Ghost} (h : Inv s g) (i : Server) :
    Inv (protocolStep s (.ready i))
      { g with K := { g.K with da := set g.K.da i (g.va i) }, dv := set g.dv i (g.vv i) } := by
  have l : GLe g.K { g.K with da := set g.K.da i (g.va i) } := by
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => List.prefix_rfl, fun j T => ?_⟩
    dsimp only
    by_cases e : j = i
    · subst e; rw [set_same]; exact h.extL j T
    · rw [set_ne _ _ e]; exact Nat.le_refl _
  have kd : ∀ x T c, g.dv x T = some c → set g.dv i (g.vv i) x T = some c := by
    intro x T c hx
    by_cases e : x = i
    · subst e; rw [set_same]; exact h.extV _ _ _ hx
    · rw [set_ne _ _ e]; exact hx
  have y : (protocolStep s (.ready i)).durable i = volOf s i := by
    simp [volOf, protocolStep, set]
  have o : ∀ j, j ≠ i → (protocolStep s (.ready i)).durable j = s.durable j := fun j e => by
    simp [protocolStep, set, e]
  have hterm : ∀ j, (s.durable j).term ≤ ((protocolStep s (.ready i)).durable j).term := by
    intro j
    by_cases e : j = i
    · subst e; rw [y]; exact h.extT j
    · rw [o j e]; exact Nat.le_refl _
  -- a vote on disk freezes the acknowledgements of the earlier terms
  have fr : ∀ j T c, g.dv j T = some c → ∀ T0, T0 < T →
      set g.K.da i (g.va i) j T0 ≤ g.K.da j T0 := by
    intro j T c hj T0 h0
    by_cases e : j = i
    · subst e; rw [set_same]
      have h1 : T ≤ (s.durable j).term := by
        rcases Nat.lt_or_ge (s.durable j).term T with h1 | h1
        · have h2 := (h.dur j).vnone _ h1; rw [h2] at hj; cases hj
        · exact h1
      rw [h.extA j T0 (by omega)]; exact Nat.le_refl _
    · rw [set_ne _ _ e]; exact Nat.le_refl _
  refine { h with
    lgood := fun T => (h.lgood T).mono l
    elect := ?_
    vol := fun j => (h.vol j).mono l
    dur := ?_, extT := ?_, extA := ?_, extL := ?_, extV := ?_, vdst := ?_
    cand := ?_, lead := ?_, net := ?_, pend := ?_
    comm := fun c hc => (h.comm c hc).mono l (Nat.le_refl _) }
  · intro T c hc
    obtain ⟨Q, hQ, hQv⟩ := h.elect T c hc
    refine ⟨Q, hQ, fun j hj => ?_⟩
    obtain ⟨h1, h2⟩ := hQv j hj
    exact ⟨kd _ _ _ h1, h2.mono l (fr j T c h1) (h.dur j).alen (Nat.le_refl _)⟩
  · intro j
    dsimp only
    by_cases e : j = i
    · subst e; rw [y, set_same, set_same]; exact (h.vol j).mono l
    · rw [o j e, set_ne _ _ e, set_ne _ _ e]; exact (h.dur j).mono l
  · intro j
    by_cases e : j = i
    · subst e; rw [y]; exact Nat.le_refl _
    · rw [o j e]; exact h.extT j
  · intro j T hT
    dsimp only
    by_cases e : j = i
    · subst e; rw [set_same]
    · rw [o j e] at hT; rw [set_ne _ _ e]; exact h.extA j T hT
  · intro j T
    dsimp only
    by_cases e : j = i
    · subst e; rw [set_same]; exact Nat.le_refl _
    · rw [set_ne _ _ e]; exact h.extL j T
  · intro j T c hc
    dsimp only at hc
    by_cases e : j = i
    · subst e; rw [set_same] at hc; exact hc
    · rw [set_ne _ _ e] at hc; exact h.extV j T c hc
  · intro j c T hc hne
    exact Nat.le_trans (h.vdst j c T hc hne) (hterm c)
  · intro c hc
    have hc' := h.cand c hc
    exact {
      vote := hc'.vote
      log := by
        intro ht
        by_cases e : c = i
        · subst e; rw [y]; rfl
        · rw [o c e] at ht ⊢; exact hc'.log ht
      granted := fun j hj => kd _ _ _ (hc'.granted j hj)
      notlead := hc'.notlead
      votesV := fun j hj => (hc'.votesV j hj).mono l (fun _ _ => Nat.le_refl _) (h.vol j).alen
        (Nat.le_refl _)
      votesD := by
        intro j hj
        dsimp only at hj ⊢
        by_cases e : j = i
        · subst e; rw [set_same] at hj ⊢
          exact (hc'.votesV j hj).mono l (fun _ _ => Nat.le_refl _) (h.vol j).alen (Nat.le_refl _)
        · rw [set_ne _ _ e] at hj ⊢
          exact (hc'.votesD j hj).mono l (fun _ _ => Nat.le_refl _) (h.dur j).alen
            (Nat.le_refl _) }
  · intro c hc
    have hc' := h.lead c hc
    have hle : ∀ j, g.va j (s.term c) ≤ (s.log c).length := fun j => by
      rw [← hc'.llog]; exact (h.vol j).alen _
    by_cases e : c = i
    · subst e
      rw [y]
      exact {
        lead := hc'.lead
        llog := hc'.llog
        dterm := rfl
        dlog := List.prefix_rfl
        elog := hc'.elog.trans hc'.dlog
        mat := fun j => Nat.le_trans (hc'.mat j) (l.da j _)
        dal := by
          intro j
          dsimp only
          by_cases e : j = c
          · subst e; rw [set_same]; exact hle j
          · rw [set_ne _ _ e]; exact Nat.le_trans (h.extL j _) (hle j)
        val := fun j _ => hle j }
    · rw [o c e]
      exact { hc' with
        mat := fun j => Nat.le_trans (hc'.mat j) (l.da j _)
        dal := by
          intro j
          dsimp only
          by_cases e2 : j = i
          · subst e2; rw [set_same]; exact hc'.val j (Ne.symm e)
          · rw [set_ne _ _ e2]; exact hc'.dal j }
  · intro m hm
    by_cases e : m.source = i
    · unfold NetOK
      dsimp only
      rw [e, y, set_same, set_same]
      have hm' : 0 < s.messages m + s.pending m := by
        simpa [protocolStep, moved, e] using hm
      rcases Nat.eq_zero_or_pos (s.pending m) with h0 | h0
      · have h1 := h.net m (by omega)
        unfold NetOK at h1
        rw [e] at h1
        refine MsgOK.mono h1 l rfl (h.extT i) (fun c => h.extV i _ c) (h.extL i _)
          (fun _ h1 h2 => ⟨h1, h2, rfl⟩) (fun _ h1 h2 => ⟨h1, h2, ?_⟩)
        exact (h.lead i h1).dlog.length_le
      · have h1 := h.pend m h0
        unfold PendOK at h1
        rw [e] at h1
        exact MsgOK.mono h1 l rfl (Nat.le_refl _) (fun _ h => h) (Nat.le_refl _)
          (fun _ h1 h2 => ⟨h1, h2, rfl⟩) (fun _ h1 h2 => ⟨h1, h2, Nat.le_refl _⟩)
    · have hm' : 0 < s.messages m := by simpa [protocolStep, moved, e] using hm
      have h1 := h.net m hm'
      unfold NetOK at h1 ⊢
      dsimp only
      rw [o _ e, set_ne _ _ e, set_ne _ _ e]
      exact MsgOK.mono h1 l rfl (Nat.le_refl _) (fun _ h => h) (Nat.le_refl _)
        (fun _ h1 h2 => ⟨h1, h2, rfl⟩) (fun _ h1 h2 => ⟨h1, h2, Nat.le_refl _⟩)
  · intro m hm
    have hm' : 0 < s.pending m := by
      by_cases e : m.source = i
      · simp [protocolStep, cleared, e] at hm
      · simpa [protocolStep, cleared, e] using hm
    exact MsgOK.mono (h.pend m hm') l rfl (Nat.le_refl _) (fun _ h => h) (Nat.le_refl _)
      (fun _ h1 h2 => ⟨h1, h2, rfl⟩) (fun _ h1 h2 => ⟨h1, h2, Nat.le_refl _⟩)

/-- The durable log of a candidate that a majority voted for is its log. -/
theorem cand_durable {s : State} {g : Ghost} (h : Inv s g) {i : Server}
    (hr : s.role i = .candidate) (hq : majority s.n (s.granted i) = true) :
    (s.durable i).term = s.term i ∧ (s.durable i).log = s.log i ∧ g.K.lead (s.term i) = none := by
  have hc := h.cand i hr
  have h1 : (s.durable i).term = s.term i := by
    obtain ⟨j, _, h1, _⟩ := majority_inter hq hq
    have h2 := hc.granted j h1
    have h3 := h.extT i
    by_cases e : j = i
    · subst e
      rcases Nat.lt_or_ge (s.durable j).term (s.term j) with h4 | h4
      · have h5 := (h.dur j).vnone _ h4; rw [h5] at h2; cases h2
      · omega
    · have := h.vdst j i _ (h.extV _ _ _ h2) e; omega
  refine ⟨h1, hc.log h1, ?_⟩
  cases hl : g.K.lead (s.term i) with
  | none => rfl
  | some x =>
    obtain ⟨Q, hQ, hQv⟩ := h.elect _ _ hl
    obtain ⟨j, _, h2, h3⟩ := majority_inter hq hQ
    have h4 := hc.granted j h2
    rw [(hQv j h3).1] at h4
    injection h4 with h4
    exact absurd (h4 ▸ hl) hc.notlead

theorem inv_becomeLeader {s : State} {g : Ghost} (h : Inv s g) {i : Server}
    (hr : s.role i = .candidate) (hq : majority s.n (s.granted i) = true) :
    ∃ g', Inv { s with
        role := set s.role i .leader
        matched := set s.matched i fun j => if j = i then (s.log i).length else 0 } g' ∧
      g'.K.elog (s.term i) = s.log i := by
  obtain ⟨hdt, hdl, hln⟩ := cand_durable h hr hq
  have hc := h.cand i hr
  have hnil : g.K.llog (s.term i) = [] := h.nolead _ hln
  have hz : ∀ j, g.va j (s.term i) = 0 := fun j => by
    have h1 := (h.vol j).alen (s.term i)
    rw [hnil] at h1; simpa using h1
  have hzd : ∀ j, g.K.da j (s.term i) = 0 := fun j => by
    have h1 := h.extL j (s.term i); rw [hz j] at h1; omega
  -- no entry of the new term exists yet
  have hlt : ∀ e, e ∈ s.log i → e.term < s.term i := by
    intro e he
    have h1 : e.term ≤ s.term i := (h.vol i).terms e he
    rcases Nat.lt_or_eq_of_le h1 with h2 | h2
    · exact h2
    · exfalso
      obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he
      have hk' : k < (s.log i).length := hk
      have h3 := (h.vol i).good (k + 1) (by omega) hk'
      have h4 : termAt (s.log i) (k + 1) = s.term i := by
        rw [termAt_succ, List.getElem?_eq_getElem hk', hke]; simpa using h2
      have h5 : (s.log i).take (k + 1) <+: g.K.llog (termAt (s.log i) (k + 1)) := h3
      rw [h4, hnil] at h5
      have h6 := h5.length_le
      rw [List.length_take, List.length_nil] at h6
      omega
  let K' : Core := {
    lead := set g.K.lead (s.term i) (some i)
    elog := set g.K.elog (s.term i) (s.log i)
    llog := set g.K.llog (s.term i) (s.log i)
    da := set g.K.da i (set (g.K.da i) (s.term i) (s.log i).length) }
  let va' := set g.va i (set (g.va i) (s.term i) (s.log i).length)
  have hle : ∀ T, g.K.lead T ≠ none → T ≠ s.term i := by
    rintro T h1 rfl; exact h1 hln
  have a0 : ∀ j T, T ≠ s.term i ∨ j ≠ i → K'.da j T = g.K.da j T := by
    intro j T h1
    show set g.K.da i (set (g.K.da i) (s.term i) (s.log i).length) j T = _
    by_cases e : j = i
    · subst e; rw [set_same, set_ne _ _ (by simpa using h1)]
    · rw [set_ne _ _ e]
  have a1 : ∀ j T, T ≠ s.term i ∨ j ≠ i → va' j T = g.va j T := by
    intro j T h1
    show set g.va i (set (g.va i) (s.term i) (s.log i).length) j T = _
    by_cases e : j = i
    · subst e; rw [set_same, set_ne _ _ (by simpa using h1)]
    · rw [set_ne _ _ e]
  have a2 : K'.da i (s.term i) = (s.log i).length := by
    show set g.K.da i (set (g.K.da i) (s.term i) (s.log i).length) i (s.term i) = _
    rw [set_same, set_same]
  have a3 : va' i (s.term i) = (s.log i).length := by
    show set g.va i (set (g.va i) (s.term i) (s.log i).length) i (s.term i) = _
    rw [set_same, set_same]
  have l : GLe g.K K' := by
    refine ⟨fun T h1 => ?_, fun T h1 => ?_, fun T => ?_, fun j T => ?_⟩
    · exact set_ne _ _ (hle T h1)
    · exact set_ne _ _ (hle T h1)
    · by_cases e : T = s.term i
      · subst e; rw [hnil]; exact List.nil_prefix
      · show _ <+: set g.K.llog (s.term i) (s.log i) T
        rw [set_ne _ _ e]; exact List.prefix_rfl
    · by_cases e : T ≠ s.term i ∨ j ≠ i
      · rw [a0 j T e]; exact Nat.le_refl _
      · have e1 : T = s.term i := by
          rcases Decidable.em (T = s.term i) with h1 | h1
          · exact h1
          · exact absurd (.inl h1) e
        rw [e1, hzd j]; exact Nat.zero_le _
  have gl : Good g.K (s.log i) := (h.vol i).good
  -- a node keeps its facts when its acknowledgements of the new term cover its own log
  have nd : ∀ d v a a', Node s.n g.K d v a →
      (∀ T, T ≠ s.term i → a' T = a T) →
      (a' (s.term i) = 0 ∨ a' (s.term i) = (s.log i).length ∧ s.log i <+: d.log ∧
        s.term i ≤ d.term) → Node s.n K' d v a' := by
    intro d v a a' hn h1 h2
    have hn' := hn.mono l
    refine { hn' with azero := ?_, alen := ?_, hist := ?_ }
    · intro T hT
      by_cases e : T = s.term i
      · subst e
        rcases h2 with h2 | ⟨_, _, h2⟩
        · exact h2
        · omega
      · rw [h1 T e]; exact hn.azero T hT
    · intro T
      by_cases e : T = s.term i
      · subst e
        have e1 : K'.llog (s.term i) = s.log i := set_same _ _ _
        rw [e1]
        rcases h2 with h2 | ⟨h2, _, _⟩ <;> rw [h2]
        · exact Nat.zero_le _
        · exact Nat.le_refl _
      · rw [h1 T e]; exact hn'.alen T
    · intro T k hk hH
      by_cases e : T = s.term i
      · subst e
        have e1 : K'.llog (s.term i) = s.log i := set_same _ _ _
        rw [e1]
        rcases h2 with h2 | ⟨h2, h3, _⟩
        · rw [h2] at hk
          obtain rfl : k = 0 := by omega
          simp
        · exact (List.take_prefix _ _).trans h3
      · rw [h1 T e] at hk; exact hn'.hist T k hk hH
  refine ⟨{ g with K := K', va := va' }, ?_, set_same _ _ _⟩
  refine { h with
    lterms := ?_, lgood := ?_, eterms := ?_, epref := ?_, nolead := ?_, elect := ?_
    vol := ?_, dur := ?_, extA := ?_, extL := ?_, cand := ?_, lead := ?_, net := ?_, pend := ?_
    comm := fun c hc => (h.comm c hc).mono l (Nat.le_refl _)
    elec := ?_ }
  · intro T e he
    by_cases e1 : T = s.term i
    · subst e1
      have e2 : K'.llog (s.term i) = s.log i := set_same _ _ _
      dsimp only at he
      rw [e2] at he; exact Nat.le_of_lt (hlt e he)
    · have e2 : K'.llog T = g.K.llog T := set_ne _ _ e1
      dsimp only at he
      rw [e2] at he; exact h.lterms T e he
  · intro T
    by_cases e1 : T = s.term i
    · subst e1
      have e2 : K'.llog (s.term i) = s.log i := set_same _ _ _
      dsimp only
      rw [e2]; exact gl.mono l
    · have e2 : K'.llog T = g.K.llog T := set_ne _ _ e1
      dsimp only
      rw [e2]; exact (h.lgood T).mono l
  · intro T e he
    by_cases e1 : T = s.term i
    · subst e1
      have e2 : K'.elog (s.term i) = s.log i := set_same _ _ _
      dsimp only at he
      rw [e2] at he; exact hlt e he
    · have e2 : K'.elog T = g.K.elog T := set_ne _ _ e1
      dsimp only at he
      rw [e2] at he; exact h.eterms T e he
  · intro T
    by_cases e1 : T = s.term i
    · subst e1
      have e2 : K'.elog (s.term i) = s.log i := set_same _ _ _
      have e3 : K'.llog (s.term i) = s.log i := set_same _ _ _
      dsimp only
      rw [e2, e3]; exact List.prefix_rfl
    · have e2 : K'.elog T = g.K.elog T := set_ne _ _ e1
      have e3 : K'.llog T = g.K.llog T := set_ne _ _ e1
      dsimp only
      rw [e2, e3]; exact h.epref T
  · intro T hT
    by_cases e1 : T = s.term i
    · subst e1
      have e2 : K'.lead (s.term i) = some i := set_same _ _ _
      dsimp only at hT
      rw [e2] at hT; cases hT
    · have e2 : K'.lead T = g.K.lead T := set_ne _ _ e1
      have e3 : K'.llog T = g.K.llog T := set_ne _ _ e1
      dsimp only at hT ⊢
      rw [e2] at hT; rw [e3]; exact h.nolead T hT
  · intro T c hT
    dsimp only at hT ⊢
    by_cases e1 : T = s.term i
    · subst e1
      have e2 : K'.lead (s.term i) = some i := set_same _ _ _
      have e3 : K'.elog (s.term i) = s.log i := set_same _ _ _
      rw [e2] at hT; injection hT with hT; subst hT
      refine ⟨s.granted i, hq, fun j hj => ⟨hc.granted j hj, ?_⟩⟩
      rw [e3]
      -- before this election no leader of the term exists
      have h1 := hc.votesD j (hc.granted j hj)
      intro T0 k h2 h3 h4 h5
      refine (h1.mono l (a' := K'.da j) (u' := s.term i + 1) (fun T0 h0 => ?_) (h.dur j).alen
        (Nat.le_refl _)) T0 k h2 h3 h4 ?_
      · rw [a0 j T0 (.inl (by omega))]; exact Nat.le_refl _
      · intro T' h6 h7 h8
        by_cases e : T' = s.term i
        · subst e
          -- the hypothesis at the new term is what the vote gives
          rw [e3]
          have h9 : k ≤ g.K.da j T0 := by rw [a0 j T0 (.inl (by omega))] at h3; exact h3
          have h10 := Nat.le_trans h9 ((h.dur j).alen T0)
          have e4 : K'.llog T0 = g.K.llog T0 := set_ne _ _ (show T0 ≠ s.term i by omega)
          rw [e4] at h4 ⊢
          refine h1 T0 k h2 h9 h4 ?_
          intro T2 h11 h12 h13
          have h14 := hle T2 h13
          have h15 := h5 T2 h11 (by omega) (by rw [l.lead T2 h13]; exact h13)
          rwa [e4, l.elog T2 h13] at h15
        · exact h5 T' h6 (by omega) h8
    · have e2 : K'.lead T = g.K.lead T := set_ne _ _ e1
      have e3 : K'.elog T = g.K.elog T := set_ne _ _ e1
      rw [e2] at hT
      obtain ⟨Q, hQ, hQv⟩ := h.elect T c hT
      refine ⟨Q, hQ, fun j hj => ?_⟩
      obtain ⟨h1, h2⟩ := hQv j hj
      refine ⟨h1, ?_⟩
      rw [e3]
      refine h2.mono l (fun T0 h0 => ?_) (h.dur j).alen (Nat.le_refl _)
      rw [a0 j T0 ?_]
      · exact Nat.le_refl _
      · -- a vote for a later term is not on the disk of `i`
        by_cases e : j = i
        · subst e
          refine .inl ?_
          rintro rfl
          have h4 := (h.dur j).vnone T (by omega)
          rw [h4] at h1; cases h1
        · exact .inr e
  · intro j
    refine nd _ _ _ _ (h.vol j) (fun T hT => a1 j T (.inl hT)) ?_
    by_cases e : j = i
    · subst e; exact .inr ⟨a3, List.prefix_rfl, Nat.le_refl _⟩
    · refine .inl ?_
      show va' j (s.term i) = 0
      rw [a1 j _ (.inr e)]; exact hz j
  · intro j
    refine nd _ _ _ _ (h.dur j) (fun T hT => a0 j T (.inl hT)) ?_
    by_cases e : j = i
    · subst e
      exact .inr ⟨a2, by rw [show (s.durable j).log = s.log j from hdl]; exact List.prefix_rfl,
        Nat.le_of_eq hdt.symm⟩
    · refine .inl ?_
      show K'.da j (s.term i) = 0
      rw [a0 j _ (.inr e)]; exact hzd j
  · intro j T hT
    show va' j T = K'.da j T
    have e : T ≠ s.term i ∨ j ≠ i := by
      by_cases e : j = i
      · subst e
        refine .inl ?_
        have hT' : T < (s.durable j).term := hT
        omega
      · exact .inr e
    rw [a0 j T e, a1 j T e]; exact h.extA j T hT
  · intro j T
    show K'.da j T ≤ va' j T
    by_cases e : j = i
    · subst e
      by_cases e : T = s.term j
      · subst e; rw [a2, a3]; exact Nat.le_refl _
      · rw [a0 _ T (.inl e), a1 _ T (.inl e)]; exact h.extL _ T
    · rw [a0 j T (.inr e), a1 j T (.inr e)]; exact h.extL j T
  · intro c hcc
    dsimp only at hcc ⊢
    have e : c ≠ i := by rintro rfl; rw [set_same] at hcc; cases hcc
    rw [set_ne _ _ e] at hcc
    have hc' := h.cand c hcc
    exact {
      vote := hc'.vote
      log := hc'.log
      granted := hc'.granted
      notlead := by
        by_cases e1 : s.term c = s.term i
        · rw [e1, show K'.lead (s.term i) = some i from set_same _ _ _]
          intro h1; injection h1 with h1; exact e h1.symm
        · rw [show K'.lead (s.term c) = g.K.lead (s.term c) from set_ne _ _ e1]
          exact hc'.notlead
      votesV := by
        intro j hj
        refine (hc'.votesV j hj).mono l (fun T0 h0 => ?_) (h.vol j).alen (Nat.le_refl _)
        rw [a1 j T0 ?_]
        · exact Nat.le_refl _
        · by_cases e2 : j = i
          · subst e2
            refine .inl ?_
            rintro rfl
            have h4 := (h.vol j).vnone (s.term c) h0
            rw [h4] at hj; cases hj
          · exact .inr e2
      votesD := by
        intro j hj
        refine (hc'.votesD j hj).mono l (fun T0 h0 => ?_) (h.dur j).alen (Nat.le_refl _)
        rw [a0 j T0 ?_]
        · exact Nat.le_refl _
        · by_cases e2 : j = i
          · subst e2
            refine .inl ?_
            rintro rfl
            have h4 := (h.dur j).vnone (s.term c) (by omega)
            rw [h4] at hj; cases hj
          · exact .inr e2 }
  · intro c hcc
    dsimp only at hcc ⊢
    by_cases e : c = i
    · subst e
      rw [set_same]
      exact {
        lead := set_same _ _ _
        llog := set_same _ _ _
        dterm := hdt
        dlog := by rw [hdl]; exact List.prefix_rfl
        elog := by
          rw [show K'.elog (s.term c) = s.log c from set_same _ _ _, hdl]; exact List.prefix_rfl
        mat := by
          intro j
          by_cases e : j = c
          · subst e; rw [if_pos rfl, a2]; exact Nat.le_refl _
          · rw [if_neg e]; exact Nat.zero_le _
        dal := by
          intro j
          rw [hdl]
          by_cases e : j = c
          · subst e; rw [a2]; exact Nat.le_refl _
          · rw [a0 j _ (.inr e), hzd j]; exact Nat.zero_le _
        val := by
          intro j e
          rw [a1 j _ (.inr e), hz j]; exact Nat.zero_le _ }
    · rw [set_ne _ _ e] at hcc ⊢
      have hc' := h.lead c hcc
      have h1 : s.term c ≠ s.term i := hle _ (by rw [hc'.lead]; simp)
      exact {
        lead := by rw [l.lead _ (by rw [hc'.lead]; simp)]; exact hc'.lead
        llog := by
          rw [show K'.llog (s.term c) = g.K.llog (s.term c) from set_ne _ _ h1]; exact hc'.llog
        dterm := hc'.dterm
        dlog := hc'.dlog
        elog := by
          rw [show K'.elog (s.term c) = g.K.elog (s.term c) from set_ne _ _ h1]; exact hc'.elog
        mat := fun j => by rw [a0 j _ (.inl h1)]; exact hc'.mat j
        dal := fun j => by rw [a0 j _ (.inl h1)]; exact hc'.dal j
        val := fun j hj => by rw [a1 j _ (.inl h1)]; exact hc'.val j hj }
  · intro m hm
    refine MsgOK.mono (h.net m hm) l rfl (Nat.le_refl _) (fun _ h => h) (l.da _ _) ?_ ?_
    · intro _ h1 h2
      dsimp only at h1
      by_cases e : m.source = i
      · rw [e, set_same] at h1; cases h1
      · rw [set_ne _ _ e] at h1; exact ⟨h1, h2, rfl⟩
    · intro h0 h1 h2
      dsimp only at h1 h2
      by_cases e : m.source = i
      · exfalso
        rw [e] at h2
        rw [← h2, hln] at h0; cases h0
      · rw [set_ne _ _ e] at h1; exact ⟨h1, h2, Nat.le_refl _⟩
  · intro m hm
    refine MsgOK.mono (h.pend m hm) l rfl (Nat.le_refl _) (fun _ h => h) ?_ ?_ ?_
    · show g.va m.source m.term ≤ va' m.source m.term
      by_cases e : m.term ≠ s.term i ∨ m.source ≠ i
      · rw [a1 _ _ e]; exact Nat.le_refl _
      · have e1 : m.term = s.term i := by
          rcases Decidable.em (m.term = s.term i) with h1 | h1
          · exact h1
          · exact absurd (.inl h1) e
        rw [e1, hz]; exact Nat.zero_le _
    · intro _ h1 h2
      dsimp only at h1
      by_cases e : m.source = i
      · rw [e, set_same] at h1; cases h1
      · rw [set_ne _ _ e] at h1; exact ⟨h1, h2, rfl⟩
    · intro h0 h1 h2
      dsimp only at h1 h2
      by_cases e : m.source = i
      · exfalso
        rw [e] at h2
        rw [← h2, hln] at h0; cases h0
      · rw [set_ne _ _ e] at h1; exact ⟨h1, h2, Nat.le_refl _⟩
  · intro e he
    obtain ⟨h1, h2⟩ := h.elec e he
    exact ⟨by rw [l.lead _ h1]; exact h1, by rw [l.elog _ h1]; exact h2⟩

theorem inv_clientRequest {s : State} {g : Ghost} (h : Inv s g) {i : Server}
    (hr : s.role i = .leader) (v : Nat) :
    Inv { s with log := set s.log i (s.log i ++ [⟨s.term i, v⟩]) }
      { g with K := { g.K with
        llog := set g.K.llog (s.term i) (s.log i ++ [⟨s.term i, v⟩]) } } := by
  have hl := h.lead i hr
  have hp : s.log i <+: s.log i ++ [⟨s.term i, v⟩] := List.prefix_append _ _
  have hp' : g.K.llog (s.term i) <+: s.log i ++ [⟨s.term i, v⟩] := by rw [hl.llog]; exact hp
  have l : GLe g.K { g.K with
      llog := set g.K.llog (s.term i) (s.log i ++ [⟨s.term i, v⟩]) } := by
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun T => ?_, fun _ _ => Nat.le_refl _⟩
    dsimp only
    by_cases e : T = s.term i
    · subst e; rw [set_same]; exact hp'
    · rw [set_ne _ _ e]; exact List.prefix_rfl
  have gl : Good { g.K with llog := set g.K.llog (s.term i) (s.log i ++ [⟨s.term i, v⟩]) }
      (s.log i ++ [⟨s.term i, v⟩]) := by
    intro k h0 hk
    rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_ge (s.log i).length k with h1 | h1
    · obtain rfl : k = (s.log i).length + 1 := by omega
      have e1 : termAt (s.log i ++ [⟨s.term i, v⟩]) ((s.log i).length + 1) = s.term i := by
        simp [termAt_succ]
      rw [e1]
      dsimp only
      rw [set_same]; exact List.take_prefix _ _
    · have h2 := ((h.vol i).good.mono l) k h0 h1
      rw [take_eq_of_prefix hp h1, ← termAt_prefix hp h1]; exact h2
  have tm : ∀ e, e ∈ s.log i ++ [⟨s.term i, v⟩] → e.term ≤ s.term i := by
    intro e he
    rcases List.mem_append.mp he with h1 | h1
    · exact (h.vol i).terms e h1
    · rw [List.mem_singleton.mp h1]; exact Nat.le_refl _
  refine { h with
    lterms := ?_, lgood := ?_, epref := fun T => (h.epref T).trans (l.llog T), nolead := ?_
    elect := ?_, vol := ?_, dur := fun j => (h.dur j).mono l
    cand := ?_, lead := ?_, net := ?_, pend := ?_
    comm := fun c hc => (h.comm c hc).mono l (Nat.le_refl _) }
  · intro T e he
    dsimp only at he
    by_cases e1 : T = s.term i
    · subst e1; rw [set_same] at he; exact tm e he
    · rw [set_ne _ _ e1] at he; exact h.lterms T e he
  · intro T
    dsimp only
    by_cases e1 : T = s.term i
    · subst e1; rw [set_same]; exact gl
    · rw [set_ne _ _ e1]; exact (h.lgood T).mono l
  · intro T hT
    dsimp only at hT ⊢
    have e1 : T ≠ s.term i := by rintro rfl; rw [hl.lead] at hT; cases hT
    rw [set_ne _ _ e1]; exact h.nolead T hT
  · intro T c hT
    obtain ⟨Q, hQ, hQv⟩ := h.elect T c hT
    exact ⟨Q, hQ, fun j hj => ⟨(hQv j hj).1, (hQv j hj).2.mono l (fun _ _ => Nat.le_refl _)
      (h.dur j).alen (Nat.le_refl _)⟩⟩
  · intro j
    by_cases e : j = i
    · subst e
      have e1 : volOf { s with log := set s.log j (s.log j ++ [⟨s.term j, v⟩]) } j =
          ⟨s.term j, s.vote j, s.log j ++ [⟨s.term j, v⟩], s.commit j⟩ := by simp [volOf, set]
      rw [e1]
      have hv := (h.vol j).mono l
      exact { hv with
        terms := tm
        good := gl
        hist := fun T k hk hH => (hv.hist T k hk hH).trans hp
        clen := Nat.le_trans hv.clen hp.length_le
        com := by
          dsimp only
          rw [take_eq_of_prefix hp (show s.commit j ≤ (s.log j).length from hv.clen)]
          exact hv.com }
    · have e1 : volOf { s with log := set s.log i (s.log i ++ [⟨s.term i, v⟩]) } j =
          volOf s j := by simp [volOf, set, e]
      rw [e1]; exact (h.vol j).mono l
  · intro c hc
    dsimp only at hc ⊢
    have e : c ≠ i := by rintro rfl; rw [hr] at hc; cases hc
    rw [set_ne _ _ e]
    have hc' := h.cand c hc
    exact { hc' with
      votesV := fun j hj => (hc'.votesV j hj).mono l (fun _ _ => Nat.le_refl _) (h.vol j).alen
        (Nat.le_refl _)
      votesD := fun j hj => (hc'.votesD j hj).mono l (fun _ _ => Nat.le_refl _) (h.dur j).alen
        (Nat.le_refl _) }
  · intro c hc
    dsimp only at hc ⊢
    have hc' := h.lead c hc
    by_cases e : c = i
    · subst e; rw [set_same]
      exact { hc' with
        llog := set_same _ _ _
        dlog := hc'.dlog.trans hp }
    · rw [set_ne _ _ e]
      have h1 : s.term c ≠ s.term i := by
        intro h1
        have h2 := hc'.lead
        rw [h1, hl.lead] at h2
        injection h2 with h2; exact e h2.symm
      exact { hc' with
        llog := by dsimp only; rw [set_ne _ _ h1]; exact hc'.llog }
  · intro m hm
    refine MsgOK.mono (h.net m hm) l rfl (Nat.le_refl _) (fun _ h => h) (Nat.le_refl _) ?_
      (fun _ h1 h2 => ⟨h1, h2, Nat.le_refl _⟩)
    intro _ h1 h2
    refine ⟨h1, h2, set_ne _ _ ?_⟩
    intro e
    have h1 : s.role m.source = .candidate := h1
    rw [e, hr] at h1; cases h1
  · intro m hm
    refine MsgOK.mono (h.pend m hm) l rfl (Nat.le_refl _) (fun _ h => h) (Nat.le_refl _) ?_
      (fun _ h1 h2 => ⟨h1, h2, ?_⟩)
    · intro _ h1 h2
      refine ⟨h1, h2, set_ne _ _ ?_⟩
      intro e
      have h1 : s.role m.source = .candidate := h1
      rw [e, hr] at h1; cases h1
    · show (s.log m.source).length ≤ (set s.log i (s.log i ++ [⟨s.term i, v⟩]) m.source).length
      by_cases e : m.source = i
      · rw [e, set_same]; exact hp.length_le
      · rw [set_ne _ _ e]; exact Nat.le_refl _

theorem inv_sendAppend {s : State} {g : Ghost} (h : Inv s g) (kind : Kind) (i j : Server)
    (first last : Nat) (hf : first ≤ (s.log i).length + 1)
    (hk : kind = .heartbeat → first = 1 ∧ last = 1) :
    Inv (sendAppend s kind i j first last) g := by
  unfold sendAppend
  split
  · rename_i hc
    obtain ⟨hne, hfl, hr, hj⟩ := hc
    have hl := h.lead i hr
    have hv := h.vol i
    have hcl : s.commit i ≤ (s.log i).length := hv.clen
    dsimp only
    refine inv_pending h ?_
    have hc : (if kind = Kind.heartbeat then min (s.commit i) (s.matched i j)
        else min (s.commit i) (min (s.log i).length (last - 1))) ≤ s.commit i := by
      split <;> exact Nat.min_le_left _ _
    have hlen : first - 1 +
        (slice (s.log i) first (min (s.log i).length (last - 1))).length ≤ (s.log i).length := by
      simp only [slice, List.length_drop, List.length_take]; omega
    show AppOK s.n g.K (s.role i) (s.term i) (s.log i).length _ kind _ _ _ _
    exact {
      lead := hl.lead
      ne := hne
      len := by dsimp only; rw [hl.llog]; exact hlen
      ents := by
        dsimp only
        rw [hl.llog]
        unfold slice
        rw [List.drop_take]
        exact List.prefix_iff_eq_take.mp (List.take_prefix _ _)
      pterm := by dsimp only; rw [hl.llog]
      clen := by dsimp only; rw [hl.llog]; exact Nat.le_trans hc hcl
      com := by
        dsimp only
        rw [hl.llog]
        have h1 : Com s.n g.K ((s.log i).take (s.commit i)) (s.term i) := hv.com
        exact h1.pref (take_mono_prefix _ hc)
      hb := by
        intro hb
        obtain ⟨rfl, rfl⟩ := hk hb
        refine ⟨rfl, by simp [slice], ?_⟩
        rw [if_pos hb]
        exact Nat.le_trans (Nat.min_le_right _ _) (hl.mat j)
      dur := fun _ _ => hlen }
  · exact h

theorem inv_requestVote {s : State} {g : Ghost} (h : Inv s g) {i j : Server}
    (hr : s.role i = .candidate) :
    Inv { s with
        pending := add ⟨i, j, s.term i,
          if i = j then .voteResponse true
          else .voteRequest (lastTerm (s.log i)) (s.log i).length⟩ s.pending } g := by
  refine inv_pending h ?_
  have hc := h.cand i hr
  by_cases e : i = j
  · subst e
    rw [if_pos rfl]
    intro _
    have h1 : s.vote i = g.vv i (s.term i) := (h.vol i).vote
    show g.vv i (s.term i) = some i
    rw [← h1]; exact hc.vote
  · rw [if_neg e]
    exact ⟨e, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩

theorem inv_appendToSelf {s : State} {g : Ghost} (h : Inv s g) {i : Server}
    (hr : s.role i = .leader) :
    ∃ g', Inv { s with
        pending := add ⟨i, i, s.term i, .appendResponse .app true (s.log i).length⟩
          s.pending } g' := by
  have hl := h.lead i hr
  have h1 := inv_ack h (j := i) (k := (s.log i).length) (by rw [hl.llog]; exact Nat.le_refl _)
    (by rw [hl.llog]; exact List.take_prefix _ _) (by
      intro x hx hrx hT
      exfalso
      have h2 := (h.lead x hrx).lead
      rw [hT, hl.lead] at h2
      injection h2 with h2; exact hx h2.symm)
  refine ⟨_, inv_pending h1 ?_⟩
  intro _
  show (s.log i).length ≤ set g.va i (set (g.va i) (s.term i) (max (g.va i (s.term i))
    (s.log i).length)) i (s.term i)
  rw [set_same, set_same]; exact Nat.le_max_right _ _

theorem agreed_spec (s : State) (i : Server) : ∀ N, 0 < agreed s i N →
    majority s.n (fun j => decide (agreed s i N ≤ s.matched i j)) = true ∧ agreed s i N ≤ N := by
  intro N
  induction N with
  | zero => intro h; simp [agreed] at h
  | succ N ih =>
    intro h
    unfold agreed at h ⊢
    split
    · rename_i h1; exact ⟨h1, Nat.le_refl _⟩
    · rename_i h1
      rw [if_neg h1] at h
      obtain ⟨h2, h3⟩ := ih h
      exact ⟨h2, Nat.le_succ_of_le h3⟩

theorem inv_advanceCommit {s : State} {g : Ghost} (h : Inv s g) {i : Server} {k : Nat}
    (hk : k = agreed s i (s.log i).length) (hr : s.role i = .leader) (h0 : 0 < k)
    (hT : termAt (s.log i) k = s.term i) :
    Inv { s with commit := set s.commit i (max (s.commit i) k) } g := by
  have hl := h.lead i hr
  have hv := h.vol i
  obtain ⟨h1, h2⟩ := agreed_spec s i _ (hk ▸ h0)
  rw [← hk] at h1 h2
  rcases Nat.le_total (s.commit i) k with h3 | h3
  · rw [Nat.max_eq_right h3]
    refine inv_commit h h2 (.inr ⟨s.term i, k, Nat.le_refl _, h0, ?_, ?_, ?_, ?_⟩)
    · rw [hl.llog]; exact h2
    · rw [hl.llog]; exact hT
    · refine majority_mono (fun j hj => ?_) h1
      simp only [decide_eq_true_eq] at hj ⊢
      exact Nat.le_trans hj (hl.mat j)
    · rw [hl.llog]; exact List.prefix_rfl
  · rw [Nat.max_eq_left h3]
    exact inv_commit h hv.clen hv.com

theorem termAt_slice {L es : List Entry} {prev k : Nat}
    (h : es = (L.drop prev).take es.length) (hk : k < es.length) :
    termAt es (k + 1) = termAt L (prev + k + 1) := by
  have h1 : es[k]? = L[prev + k]? := by
    rw [h, List.getElem?_take, if_pos hk, List.getElem?_drop]
  rw [termAt_succ, termAt_succ, h1]

theorem noConflict_iff {A : List Entry} {prev : Nat} {es : List Entry} :
    noConflict A prev es = true ↔ prev ≤ A.length ∧ ∀ k, k < es.length →
      A.length < prev + k + 1 ∨ termAt A (prev + k + 1) = termAt es (k + 1) := by
  simp only [noConflict, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq]

/-- A follower whose log fits an append request agrees with the leader up to the end of the
request. -/
theorem match_upto {K : Core} {A L es : List Entry} {prev : Nat} (hA : Good K A) (hL : Good K L)
    (hents : es = (L.drop prev).take es.length) (hlen : prev + es.length ≤ L.length)
    (h0 : prev = 0 ∨ prev ≤ A.length ∧ termAt L prev = termAt A prev)
    (hn : noConflict A prev es = true ∨ es = []) :
    ∀ p, p ≤ A.length → p ≤ prev + es.length → A.take p = L.take p := by
  have f0 : A.take prev = L.take prev := by
    rcases h0 with rfl | ⟨h1, h2⟩
    · simp
    · rcases Nat.eq_zero_or_pos prev with rfl | h3
      · simp
      · exact hA.matching hL h3 h1 (by omega) h2.symm
  intro p hp1 hp2
  rcases Nat.lt_or_ge prev p with h1 | h1
  · obtain ⟨k, rfl⟩ : ∃ k, p = prev + k + 1 := ⟨p - prev - 1, by omega⟩
    have hk : k < es.length := by omega
    rcases hn with hn | hn
    · obtain ⟨_, h2⟩ := noConflict_iff.mp hn
      rcases h2 k hk with h3 | h3
      · omega
      · rw [termAt_slice hents hk] at h3
        exact hA.matching hL (by omega) hp1 (by omega) h3
    · rw [hn] at hk; simp at hk
  · rw [← take_take_le A h1, f0, take_take_le L h1]

theorem conflict_not_prefix {A L es : List Entry} {prev : Nat}
    (hents : es = (L.drop prev).take es.length) (hp : prev ≤ A.length)
    (hn : ¬ noConflict A prev es = true) : ¬ A <+: L ∧ prev < A.length := by
  rw [noConflict_iff] at hn
  have h1 : ∃ k, k < es.length ∧ prev + k + 1 ≤ A.length ∧
      termAt A (prev + k + 1) ≠ termAt es (k + 1) := by
    apply Classical.byContradiction
    intro h1
    refine hn ⟨hp, fun k hk => ?_⟩
    rcases Nat.lt_or_ge A.length (prev + k + 1) with h2 | h2
    · exact .inl h2
    · refine .inr (Classical.byContradiction fun h3 => h1 ⟨k, hk, h2, h3⟩)
  obtain ⟨k, hk, h2, h3⟩ := h1
  refine ⟨fun h4 => h3 ?_, by omega⟩
  rw [termAt_slice hents hk]
  exact termAt_prefix h4 h2

theorem inv_accept {s : State} {g : Ghost} (h : Inv s g) {m : Message} {kind : Kind}
    {prev pt : Nat} {es : List Entry} {c : Nat}
    (ha : AppOK s.n g.K (s.role m.source) (s.term m.source) (s.durable m.source).log.length m kind
      prev pt es c)
    (hr : s.role m.dest = .follower) (hT : m.term = s.term m.dest)
    (h0 : prev = 0 ∨ prev ≤ (s.log m.dest).length ∧ pt = termAt (s.log m.dest) prev) :
    ∃ g', Inv (accept s m m.dest kind prev es c) g' := by
  obtain ⟨src, i, tm, body⟩ := m
  dsimp only at ha hr hT h0 ⊢
  subst hT
  have hv := h.vol i
  have hlead : g.K.lead (s.term i) = some src := ha.lead
  have hlead' : g.K.lead (s.term i) ≠ none := by rw [hlead]; simp
  have hents : es = ((g.K.llog (s.term i)).drop prev).take es.length := ha.ents
  have hlen : prev + es.length ≤ (g.K.llog (s.term i)).length := ha.len
  have hpt : pt = termAt (g.K.llog (s.term i)) prev := ha.pterm
  have hcl : s.commit i ≤ (s.log i).length := hv.clen
  have hcom : Com s.n g.K ((s.log i).take (s.commit i)) (s.term i) := hv.com
  have hccom : Com s.n g.K ((g.K.llog (s.term i)).take c) (s.term i) := ha.com
  have hprev : prev ≤ (s.log i).length := by
    rcases h0 with h1 | h1
    · omega
    · exact h1.1
  have h0' : prev = 0 ∨ prev ≤ (s.log i).length ∧
      termAt (g.K.llog (s.term i)) prev = termAt (s.log i) prev := by
    rcases h0 with h1 | h1
    · exact .inl h1
    · exact .inr ⟨h1.1, by rw [← hpt]; exact h1.2⟩
  have mu := match_upto (es := es) (prev := prev) hv.good (h.lgood (s.term i)) hents hlen h0'
  have mu : (noConflict (s.log i) prev es = true ∨ es = []) → ∀ p, p ≤ (s.log i).length →
      p ≤ prev + es.length → (s.log i).take p = (g.K.llog (s.term i)).take p := mu
  -- the acknowledgement of `k` after the state update `t`, which only changes the commit index
  have fin : ∀ (k c' : Nat), k ≤ (g.K.llog (s.term i)).length →
      (g.K.llog (s.term i)).take k <+: s.log i →
      (∀ x, x ≠ i → s.role x = .leader → s.term x = s.term i → k ≤ (s.durable x).log.length) →
      c' ≤ (s.log i).length → Com s.n g.K ((s.log i).take c') (s.term i) →
      ∃ g', Inv (reply { s with commit := set s.commit i c' }
        ⟨i, src, s.term i, .appendResponse kind true k⟩ ⟨src, i, s.term i, body⟩) g' := by
    intro k c' h1 h2 h3 h4 h5
    refine ⟨_, inv_reply (inv_commit (inv_ack h h1 h2 h3) h4 h5) ?_ _⟩
    intro _
    show k ≤ set g.va i (set (g.va i) (s.term i) (max (g.va i (s.term i)) k)) i (s.term i)
    rw [set_same, set_same]; exact Nat.le_max_right _ _
  unfold accept
  dsimp only
  split
  · rename_i h1
    by_cases hk : kind = .heartbeat
    · simp only [if_pos hk]
      obtain ⟨rfl, rfl, h2⟩ := ha.hb hk
      have h2 : c ≤ g.K.da i (s.term i) := h2
      refine fin _ _ (by simp) (by simp) (by intros; simp) ?_ ?_
      all_goals
        have h3 := hv.hist (s.term i) c (Nat.le_trans h2 (h.extL i _))
          (fun T' h4 h5 => by have h5 : T' < s.term i + 1 := h5; omega)
        have h3 : (g.K.llog (s.term i)).take c <+: s.log i := h3
        have h4 : c ≤ (g.K.llog (s.term i)).length := ha.clen
        have h5 : ((g.K.llog (s.term i)).take c).length = c := by
          rw [List.length_take]; omega
      · refine Nat.max_le.mpr ⟨hcl, ?_⟩
        have := h3.length_le; omega
      · rcases Nat.le_total (s.commit i) c with h6 | h6
        · rw [Nat.max_eq_right h6, take_eq_of_prefix h3 (by omega), take_take_le _ (Nat.le_refl _)]
          exact hccom
        · rw [Nat.max_eq_left h6]; exact hcom
    · simp only [if_neg hk]
      have h2 := hcom.llog h (Nat.le_refl _) hlead'
      have h3 : ((s.log i).take (s.commit i)).length = s.commit i := by
        rw [List.length_take]; omega
      have h4 : (g.K.llog (s.term i)).take (s.commit i) = (s.log i).take (s.commit i) := by
        rw [take_eq_of_prefix h2 (by omega), take_take_le _ (Nat.le_refl _)]
      have h5 := fin (s.commit i) (s.commit i) (by have := h2.length_le; omega)
        (by rw [h4]; exact List.take_prefix _ _) (by
          intro x _ hx hxT
          have h5 := lead_bound h hx (C := (s.log i).take (s.commit i)) (by rw [hxT]; exact hcom)
          omega) hcl hcom
      have h6 : set s.commit i (s.commit i) = s.commit := by
        funext x; by_cases e : x = i
        · subst e; exact set_same _ _ _
        · exact set_ne _ _ e
      rw [h6] at h5; exact h5
  · rename_i h1
    split
    · rename_i h2
      have h3 : prev + es.length ≤ (s.log i).length := by
        rcases h2 with h2 | h2
        · rw [h2]; simpa using hprev
        · exact h2.1
      have h4 := mu (by rcases h2 with h2 | h2; exact .inr h2; exact .inl h2.2)
      refine fin _ _ hlen (by rw [← h4 _ h3 (Nat.le_refl _)]; exact List.take_prefix _ _) ?_ ?_ ?_
      · intro x _ hx hxT
        have h5 := (h.lead x hx).lead
        rw [hxT, hlead] at h5
        injection h5 with h5
        subst h5
        exact ha.dur hx hxT
      · refine Nat.max_le.mpr ⟨hcl, ?_⟩
        exact Nat.le_trans (Nat.min_le_right _ _) h3
      · rcases Nat.le_total (s.commit i) (min c (prev + es.length)) with h6 | h6
        · rw [Nat.max_eq_right h6, h4 _ (Nat.le_trans (Nat.min_le_right _ _) h3)
            (Nat.min_le_right _ _)]
          exact hccom.pref (take_mono_prefix _ (Nat.min_le_left _ _))
        · rw [Nat.max_eq_left h6]; exact hcom
    · rename_i h2
      split
      · rename_i h3
        have h4 : (s.log i).length < prev + es.length := by
          rcases Nat.lt_or_ge (s.log i).length (prev + es.length) with h4 | h4
          · exact h4
          · exact absurd (.inr ⟨h4, h3⟩) h2
        have h5 := mu (.inl h3) _ (Nat.le_refl _) (Nat.le_of_lt h4)
        rw [List.take_length] at h5
        -- the new log is the log of the leader up to the end of the request
        have h6 : s.log i ++ es.drop ((s.log i).length - prev) =
            (g.K.llog (s.term i)).take (prev + es.length) := by
          have e1 : prev + es.length =
              (s.log i).length + (es.length - ((s.log i).length - prev)) := by omega
          rw [e1, List.take_add, ← h5]
          congr 1
          conv => lhs; rw [hents]
          rw [List.drop_take, List.drop_drop]
          congr 2; omega
        have h7 : s.log i <+: (g.K.llog (s.term i)).take (prev + es.length) := by
          rw [← h6]; exact List.prefix_append _ _
        rw [h6]
        refine ⟨g, inv_log h hr ?_ ?_ ?_ ?_ ?_⟩
        · intro e he; exact h.lterms _ e (List.mem_of_mem_take he)
        · exact (h.lgood _).pref (List.take_prefix _ _)
        · intro T k hk hH; exact (hv.hist T k hk hH).trans h7
        · exact Nat.le_trans hcl h7.length_le
        · exact take_eq_of_prefix h7 hcl
      · rename_i h3
        obtain ⟨h4, h5⟩ := conflict_not_prefix hents hprev h3
        have h6 : (s.log i).dropLast <+: s.log i := List.dropLast_prefix _
        have h7 : (s.log i).dropLast.length = (s.log i).length - 1 := List.length_dropLast
        refine ⟨g, inv_log h hr ?_ ?_ ?_ ?_ ?_⟩
        · intro e he; exact hv.terms e (h6.subset he)
        · exact hv.good.pref h6
        · intro T k hk hH
          have h8 : (g.K.llog T).take k <+: s.log i := hv.hist T k hk hH
          rcases Nat.lt_or_ge ((g.K.llog T).take k).length (s.log i).length with h9 | h9
          · exact List.prefix_of_prefix_length_le h8 h6 (by omega)
          · exfalso
            have h10 := h8.eq_of_length (Nat.le_antisymm h8.length_le h9)
            apply h4
            rw [← h10]
            rcases Nat.lt_trichotomy T (s.term i) with h11 | h11 | h11
            · exact (hH _ h11 (Nat.lt_succ_self _) hlead').trans (h.epref _)
            · subst h11; exact List.take_prefix _ _
            · have h12 := hv.azero T h11
              have h13 : k = 0 := by omega
              subst h13; simp
        · omega
        · exact (take_eq_of_prefix h6 (show s.commit i ≤ _ by omega)).symm

theorem inv_receive {s : State} {g : Ghost} (h : Inv s g) {m : Message}
    (hm : 0 < s.messages m) : ∃ g', Inv (receiveMessage s m) g' := by
  have hok := h.net m hm
  unfold receiveMessage
  dsimp only
  split
  · rename_i h1; exact ⟨g, inv_follow h h1⟩
  · rename_i hge
    unfold NetOK MsgOK at hok
    split
    · -- vote request
      rename_i lt li hb
      rw [hb] at hok
      obtain ⟨hne, hdt, hinfo⟩ := hok
      unfold receiveVoteRequest
      dsimp only
      by_cases hg : m.term = s.term m.dest ∧
          (lastTerm (s.log m.dest) < lt ∨
            lt = lastTerm (s.log m.dest) ∧ (s.log m.dest).length ≤ li) ∧
          (s.vote m.dest = none ∨ s.vote m.dest = some m.source)
      · simp only [decide_eq_true hg, if_true]
        obtain ⟨h1, h2, h3⟩ := hg
        have h4 := inv_castVote h h3 (Ne.symm hne) (by rw [← h1]; exact hdt) (by
          intro h5 h6
          obtain ⟨h7, h8⟩ := hinfo h5 (by rw [h6, h1])
          rw [← h7, ← h8]; exact h2)
        refine ⟨_, inv_reply h4 ?_ m⟩
        intro _
        show set g.vv m.dest (set (g.vv m.dest) (s.term m.dest) (some m.source)) m.dest
          (s.term m.dest) = some m.source
        rw [set_same, set_same]
      · simp only [decide_eq_false hg, if_false, Bool.false_eq_true]
        refine ⟨g, inv_reply h ?_ m⟩
        intro h1; cases h1
    · -- append request
      rename_i kind prev pt es c hb
      rw [hb] at hok
      unfold receiveAppendRequest
      dsimp only
      split
      · refine ⟨g, inv_reply h ?_ m⟩
        intro h1; cases h1
      · rename_i h1
        split
        · exact ⟨g, inv_follower h _⟩
        · split
          · rename_i h2 h3
            refine inv_accept h hok h3 ?_ ?_
            · have h4 : ¬ m.term < s.term m.dest := fun h4 => h1 (.inl h4)
              omega
            · exact Classical.byContradiction fun h4 => h1 (.inr ⟨h3, h4⟩)
          · exact ⟨g, h⟩
    · -- vote response
      rename_i gr hb
      rw [hb] at hok
      split
      · exact ⟨g, inv_remove h m⟩
      · rename_i hlt
        have hT : m.term = s.term m.dest := by omega
        unfold receiveVoteResponse
        refine ⟨g, inv_remove (inv_granted h (R := set s.responded m.dest fun j =>
          j == m.source || s.responded m.dest j) (G := if gr then set s.granted m.dest fun j =>
          j == m.source || s.granted m.dest j else s.granted) ?_) m⟩
        intro x j hx hj
        have hc := h.cand x hx
        cases gr with
        | false => exact hc.granted j hj
        | true =>
          simp only [if_true] at hj
          by_cases e : x = m.dest
          · subst e
            rw [set_same] at hj
            simp only [Bool.or_eq_true, beq_iff_eq] at hj
            rcases hj with rfl | hj
            · rw [← hT]; exact hok rfl
            · exact hc.granted j hj
          · rw [set_ne _ _ e] at hj; exact hc.granted j hj
    · -- append response
      rename_i kind ok idx hb
      rw [hb] at hok
      split
      · exact ⟨g, inv_remove h m⟩
      · rename_i hlt
        have hT : m.term = s.term m.dest := by omega
        unfold receiveAppendResponse
        refine ⟨g, inv_remove (inv_matched h (M := if ok then set s.matched m.dest
          (set (s.matched m.dest) m.source (max (s.matched m.dest m.source) idx))
          else s.matched) ?_) m⟩
        intro x j hx
        have hl := h.lead x hx
        cases ok with
        | false => exact hl.mat j
        | true =>
          simp only [if_true]
          by_cases e : x = m.dest
          · subst e
            rw [set_same]
            by_cases e : j = m.source
            · subst e; rw [set_same]
              refine Nat.max_le.mpr ⟨hl.mat _, ?_⟩
              rw [← hT]; exact hok rfl
            · rw [set_ne _ _ e]; exact hl.mat j
          · rw [set_ne _ _ e]; exact hl.mat j

/-- What `record` needs of a step that elects no leader. -/
def Same (s t : State) : Prop :=
  t.committed = s.committed ∧ t.elected = s.elected ∧ ∀ i, t.role i = .leader → s.role i = .leader

theorem Same.refl (s : State) : Same s s := ⟨rfl, rfl, fun _ h => h⟩

theorem Same.of_role {s t : State} (h1 : t.committed = s.committed) (h2 : t.elected = s.elected)
    (h3 : t.role = s.role) : Same s t := ⟨h1, h2, fun i h => by rw [← h3]; exact h⟩

theorem Same.of_set {s t : State} (h1 : t.committed = s.committed) (h2 : t.elected = s.elected)
    (i : Server) (r : Role) (hr : r ≠ .leader) (h3 : t.role = set s.role i r) : Same s t := by
  refine ⟨h1, h2, fun j h => ?_⟩
  rw [h3] at h
  by_cases e : j = i
  · subst e; rw [set_same] at h; exact absurd h hr
  · rw [set_ne _ _ e] at h; exact h

theorem same_sendAppend (s : State) (kind : Kind) (i j : Server) (first last : Nat) :
    Same s (sendAppend s kind i j first last) := by
  unfold sendAppend
  split
  · exact Same.of_role rfl rfl rfl
  · exact Same.refl s

theorem same_accept (s : State) (m : Message) (i : Server) (kind : Kind) (prev : Nat)
    (es : List Entry) (c : Nat) : Same s (accept s m i kind prev es c) := by
  unfold accept
  dsimp only
  split
  · exact Same.of_role rfl rfl rfl
  · split
    · exact Same.of_role rfl rfl rfl
    · split
      · exact Same.of_role rfl rfl rfl
      · exact Same.of_role rfl rfl rfl

theorem same_receive (s : State) (m : Message) : Same s (receiveMessage s m) := by
  unfold receiveMessage
  dsimp only
  split
  · exact Same.of_set rfl rfl m.dest .follower (by simp) rfl
  · split
    · unfold receiveVoteRequest
      dsimp only
      split
      · exact Same.of_role rfl rfl rfl
      · exact Same.of_role rfl rfl rfl
    · unfold receiveAppendRequest
      dsimp only
      split
      · exact Same.of_role rfl rfl rfl
      · split
        · exact Same.of_set rfl rfl m.dest .follower (by simp) rfl
        · split
          · exact same_accept _ _ _ _ _ _ _
          · exact Same.refl s
    · split
      · exact Same.of_role rfl rfl rfl
      · exact Same.of_role rfl rfl rfl
    · split
      · exact Same.of_role rfl rfl rfl
      · exact Same.of_role rfl rfl rfl

theorem inv_same {s t : State} (h : ∃ g, Inv t g) (hs : Same s t) : ∃ g, Inv (record s t) g := by
  obtain ⟨g, h⟩ := h
  exact ⟨g, inv_record h hs.1 hs.2.1 fun i h1 h2 => absurd (hs.2.2 i h2) h1⟩

theorem inv_step {s : State} {g : Ghost} (h : Inv s g) (a : Action) :
    ∃ g', Inv (step s a) g' := by
  unfold step
  cases a with
  | start n =>
    refine inv_same ?_ ?_ <;> dsimp only [protocolStep] <;> split
    · rename_i h1; exact ⟨g, inv_start h h1 n⟩
    · exact ⟨g, h⟩
    · exact Same.of_role rfl rfl rfl
    · exact Same.refl s
  | restart i =>
    exact inv_same ⟨_, inv_restart h i⟩ (Same.of_set rfl rfl i .follower (by simp) rfl)
  | timeout i =>
    refine inv_same ?_ ?_ <;> dsimp only [protocolStep] <;> split
    · rename_i h1; exact ⟨_, inv_timeout h h1.1⟩
    · exact ⟨g, h⟩
    · exact Same.of_set rfl rfl i .candidate (by simp) rfl
    · exact Same.refl s
  | requestVote i j =>
    refine inv_same ?_ ?_ <;> dsimp only [protocolStep] <;> split
    · rename_i h1; exact ⟨g, inv_requestVote h h1.1⟩
    · exact ⟨g, h⟩
    · exact Same.of_role rfl rfl rfl
    · exact Same.refl s
  | becomeLeader i =>
    dsimp only [protocolStep]
    split
    · rename_i h1
      obtain ⟨g', h2, h3⟩ := inv_becomeLeader h h1.1 h1.2
      refine ⟨g', inv_record h2 rfl rfl fun j h4 h5 => ?_⟩
      dsimp only at h5 ⊢
      by_cases e : j = i
      · subst e; exact h3
      · rw [set_ne _ _ e] at h5; exact absurd h5 h4
    · exact inv_same ⟨g, h⟩ (Same.refl s)
  | clientRequest i =>
    refine inv_same ?_ ?_ <;> dsimp only [protocolStep] <;> split
    · rename_i h1; exact ⟨_, inv_clientRequest h h1 0⟩
    · exact ⟨g, h⟩
    · exact Same.of_role rfl rfl rfl
    · exact Same.refl s
  | advanceCommit i =>
    refine inv_same ?_ ?_ <;> dsimp only [protocolStep] <;> split
    · rename_i h1; exact ⟨g, inv_advanceCommit h rfl h1.1 h1.2.1 h1.2.2⟩
    · exact ⟨g, h⟩
    · exact Same.of_role rfl rfl rfl
    · exact Same.refl s
  | appendEntries i j first last =>
    refine inv_same ?_ ?_ <;> dsimp only [protocolStep] <;> split
    · rename_i h1; exact ⟨g, inv_sendAppend h _ _ _ _ _ h1.2.1 (by simp)⟩
    · exact ⟨g, h⟩
    · exact same_sendAppend _ _ _ _ _ _
    · exact Same.refl s
  | appendToSelf i =>
    refine inv_same ?_ ?_ <;> dsimp only [protocolStep] <;> split
    · rename_i h1; exact inv_appendToSelf h h1
    · exact ⟨g, h⟩
    · exact Same.of_role rfl rfl rfl
    · exact Same.refl s
  | heartbeat i j =>
    exact inv_same ⟨g, inv_sendAppend h _ _ _ _ _ (by omega) (fun _ => ⟨rfl, rfl⟩)⟩
      (same_sendAppend _ _ _ _ _ _)
  | sendSnapshot i j index =>
    refine inv_same ?_ ?_ <;> dsimp only [protocolStep] <;> split
    · exact ⟨g, inv_sendAppend h _ _ _ _ _ (by omega) (by simp)⟩
    · exact ⟨g, h⟩
    · exact same_sendAppend _ _ _ _ _ _
    · exact Same.refl s
  | receive m =>
    refine inv_same ?_ ?_ <;> dsimp only [protocolStep] <;> split
    · rename_i h1; exact inv_receive h h1
    · exact ⟨g, h⟩
    · exact same_receive s m
    · exact Same.refl s
  | ready i =>
    exact inv_same ⟨_, inv_ready h i⟩ (Same.of_role rfl rfl rfl)
  | stepDown i =>
    refine inv_same ?_ ?_ <;> dsimp only [protocolStep] <;> split
    · exact ⟨g, inv_follower h i⟩
    · exact ⟨g, h⟩
    · exact Same.of_set rfl rfl i .follower (by simp) rfl
    · exact Same.refl s
  | duplicate m =>
    refine inv_same ?_ ?_ <;> dsimp only [protocolStep] <;> split
    · rename_i h1
      refine ⟨g, inv_messages h fun x hx => ?_⟩
      have h1 : s.messages m = 1 := h1
      by_cases e : x = m
      · subst e; omega
      · simpa [add, e] using hx
    · exact ⟨g, h⟩
    · exact Same.of_role rfl rfl rfl
    · exact Same.refl s
  | drop m =>
    refine inv_same ?_ ?_ <;> dsimp only [protocolStep] <;> split
    · exact ⟨g, inv_remove h m⟩
    · exact ⟨g, h⟩
    · exact Same.of_role rfl rfl rfl
    · exact Same.refl s

def ghost0 : Ghost :=
  { K := { lead := fun _ => none, elog := fun _ => [], llog := fun _ => [], da := fun _ _ => 0 }
    vv := fun _ _ => none, dv := fun _ _ => none, va := fun _ _ => 0 }

theorem inv_init : Inv init ghost0 := by
  have hn : ∀ v : Nat → Option Server, (∀ T, v T = none) →
      Node 0 ghost0.K ⟨0, none, [], 0⟩ v (fun _ => 0) := fun v hv => {
    vote := (hv 0).symm
    vnone := fun T _ => hv T
    azero := fun _ _ => rfl
    alen := fun _ => Nat.zero_le _
    terms := fun e he => by cases he
    good := fun k h0 hk => by simp at hk; omega
    hist := fun T k hk _ => by
      have : k = 0 := by omega
      subst this; simp
    clen := Nat.le_refl _
    com := .inl rfl }
  exact {
    lterms := fun T e he => by cases he
    lgood := fun T k h0 hk => by simp [ghost0] at hk; omega
    eterms := fun T e he => by cases he
    epref := fun _ => List.prefix_rfl
    nolead := fun _ _ => rfl
    elect := fun T i h => by cases h
    vol := fun _ => hn _ fun _ => rfl
    dur := fun _ => hn _ fun _ => rfl
    extT := fun _ => Nat.le_refl _
    extA := fun _ _ _ => rfl
    extL := fun _ _ => Nat.le_refl _
    extV := fun _ _ _ h => h
    vdst := fun j c T h => by cases h
    cand := fun i h => by cases h
    lead := fun i h => by cases h
    net := fun m h => by simp [init] at h
    pend := fun m h => by simp [init] at h
    comm := fun c h => by cases h
    elec := fun e h => by cases h }

theorem inv_foldl (as : List Action) : ∀ s g, Inv s g → ∃ g', Inv (as.foldl step s) g' := by
  induction as with
  | nil => exact fun s g h => ⟨g, h⟩
  | cons a as ih =>
    intro s g h
    obtain ⟨g', h'⟩ := inv_step h a
    exact ih _ g' h'

theorem inv_run (as : List Action) : ∃ g, Inv (run as) g := inv_foldl as init ghost0 inv_init

/-! ### The properties -/

theorem Inv.log_inv {s : State} {g : Ghost} (h : Inv s g) : log_inv s :=
  fun i j => Com.total h (h.vol i).com (h.vol j).com

theorem Inv.more_than_one_leader {s : State} {g : Ghost} (h : Inv s g) :
    more_than_one_leader s := by
  intro i j ht hi hj
  have h1 := (h.lead i hi).lead
  rw [ht, (h.lead j hj).lead] at h1
  injection h1 with h1; exact h1.symm

theorem Inv.election_safety {s : State} {g : Ghost} (h : Inv s g) : election_safety s := by
  intro i j k hi h0 hk ht
  have hl := h.lead i hi
  have h1 : (s.log j).take k <+: g.K.llog (termAt (s.log j) k) := (h.vol j).good k h0 hk
  rw [ht, hl.llog] at h1
  have h2 : ((s.log j).take k).length = k := by rw [List.length_take]; omega
  refine ⟨k, Nat.le_refl _, by have := h1.length_le; omega, ?_⟩
  rw [← termAt_prefix h1 (by omega), termAt_take (Nat.le_refl _), ht]

theorem Inv.log_matching {s : State} {g : Ghost} (h : Inv s g) : log_matching s :=
  fun i j _ h0 hi hj ht => (h.vol i).good.matching (h.vol j).good h0 hi hj ht

/-- A majority holds each committed log. -/
theorem Inv.quorum {s : State} {g : Ghost} (h : Inv s g) {T k : Nat} (h0 : 0 < k)
    (hT : termAt (g.K.llog T) k = T) (hQ : QA s.n g.K T k) {q : Server → Bool}
    (hq : majority s.n q = true) :
    ∃ j, j < s.n ∧ q j = true ∧ (g.K.llog T).take k <+: s.log j := by
  obtain ⟨j, h1, h2, h3⟩ := majority_inter hQ hq
  simp only [decide_eq_true_eq] at h2
  exact ⟨j, h1, h3, (h.vol j).hist T k (Nat.le_trans h2 (h.extL j T))
    fun T' h4 _ h5 => LC h hT hQ T' h4 h5⟩

theorem Inv.quorum_log {s : State} {g : Ghost} (h : Inv s g) : quorum_log s := by
  intro i q hq
  have hc : Com s.n g.K (decided s i) (s.term i) := (h.vol i).com
  rcases hc with h1 | ⟨T, k, h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨j, h2, h3, _⟩ := majority_inter hq hq
    exact ⟨j, h2, h3, by rw [h1]; exact List.nil_prefix⟩
  · obtain ⟨j, h7, h8, h9⟩ := h.quorum h2 h4 h5 hq
    exact ⟨j, h7, h8, h6.trans h9⟩

theorem Inv.more_up_to_date {s : State} {g : Ghost} (h : Inv s g) : more_up_to_date s := by
  intro i q hq hup j
  have hc : Com s.n g.K (decided s j) (s.term j) := (h.vol j).com
  rcases hc with h1 | ⟨T, k, h1, h2, h3, h4, h5, h6⟩
  · rw [h1]; exact List.nil_prefix
  · obtain ⟨x, h7, h8, h9⟩ := h.quorum h2 h4 h5 hq
    refine h6.trans (uptodate h (t := s.term i + 1) (h.vol i).good (h.vol x).good ?_ h2 h3 h4 h9
      (hup x h7 h8) fun T' h4' _ h5' => LC h h4 h5 T' h4' h5')
    intro e he
    exact Nat.lt_succ_of_le ((h.vol i).terms e he)

theorem Inv.leader_completeness {s : State} {g : Ghost} (h : Inv s g) :
    leader_completeness s := by
  intro c e hc he ht
  obtain ⟨h1, h2⟩ := h.elec e he
  rw [← h2]; exact (h.comm c hc).elog h ht h1

theorem Inv.committed_is_durable {s : State} {g : Ghost} (h : Inv s g) :
    committed_is_durable s := by
  intro i hi
  have h1 := lead_bound h hi (h.vol i).com
  have h2 : s.commit i ≤ (s.log i).length := (h.vol i).clen
  have h3 : ((s.log i).take (s.commit i)).length ≤ (s.durable i).log.length := h1
  rw [List.length_take] at h3; omega

end EtcdRaftFull

theorem EtcdRaftFull.log_inv.always.holds : EtcdRaftFull.log_inv.always := by
  intro as; obtain ⟨g, h⟩ := EtcdRaftFull.inv_run as; exact h.log_inv

theorem EtcdRaftFull.more_than_one_leader.always.holds :
    EtcdRaftFull.more_than_one_leader.always := by
  intro as; obtain ⟨g, h⟩ := EtcdRaftFull.inv_run as; exact h.more_than_one_leader

theorem EtcdRaftFull.election_safety.always.holds : EtcdRaftFull.election_safety.always := by
  intro as; obtain ⟨g, h⟩ := EtcdRaftFull.inv_run as; exact h.election_safety

theorem EtcdRaftFull.log_matching.always.holds : EtcdRaftFull.log_matching.always := by
  intro as; obtain ⟨g, h⟩ := EtcdRaftFull.inv_run as; exact h.log_matching

theorem EtcdRaftFull.quorum_log.always.holds : EtcdRaftFull.quorum_log.always := by
  intro as; obtain ⟨g, h⟩ := EtcdRaftFull.inv_run as; exact h.quorum_log

theorem EtcdRaftFull.more_up_to_date.always.holds : EtcdRaftFull.more_up_to_date.always := by
  intro as; obtain ⟨g, h⟩ := EtcdRaftFull.inv_run as; exact h.more_up_to_date

theorem EtcdRaftFull.leader_completeness.always.holds :
    EtcdRaftFull.leader_completeness.always := by
  intro as; obtain ⟨g, h⟩ := EtcdRaftFull.inv_run as; exact h.leader_completeness

theorem EtcdRaftFull.committed_is_durable.always.holds :
    EtcdRaftFull.committed_is_durable.always := by
  intro as; obtain ⟨g, h⟩ := EtcdRaftFull.inv_run as; exact h.committed_is_durable
