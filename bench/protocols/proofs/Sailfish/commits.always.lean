namespace Sailfish

def rk : Vertex → Nat
  | none => 0
  | some (_, r) => r

inductive Reach (s : State) : Vertex → Vertex → Prop
  | refl (a) : Reach s a a
  | head {a b c} : s.es a b = true → Reach s b c → Reach s a c

structure Good (s : State) : Prop where
  vg : s.vs none = true
  vr : ∀ p r, s.vs (some (p, r)) = true → p < s.n ∧ 0 < r ∧ r ≤ s.rounds
  ed : ∀ a b, s.es a b = true → s.vs a = true ∧ s.vs b = true ∧ rk b + 1 = rk a

structure Ext (s t : State) : Prop where
  n : t.n = s.n
  rounds : t.rounds = s.rounds
  leader : t.leader = s.leader
  quorum : t.quorum = s.quorum
  vs : ∀ v, s.vs v = true → t.vs v = true
  es : ∀ a b, s.es a b = true → t.es a b = true
  old : ∀ a b, s.vs a = true → t.es a b = true → s.es a b = true

theorem Reach.trans {s : State} {a b c} (h : Reach s a b) (k : Reach s b c) : Reach s a c := by
  induction h with
  | refl => exact k
  | head e _ ih => exact .head e (ih k)

theorem Reach.vs {s : State} (g : Good s) {a b} (h : Reach s a b) (ha : s.vs a = true) :
    s.vs b = true := by
  induction h with
  | refl => exact ha
  | head e _ ih => exact ih (g.ed _ _ e).2.1

theorem mem_vertices {s : State} (g : Good s) {v} (h : s.vs v = true) : v ∈ vertices s := by
  unfold vertices
  match v with
  | none => exact List.mem_cons_self
  | some (p, r) =>
    obtain ⟨h1, h2, h3⟩ := g.vr p r h
    refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨r - 1, List.mem_range.2 (by omega), ?_⟩)
    refine List.mem_map.2 ⟨p, List.mem_range.2 h1, ?_⟩
    have : r - 1 + 1 = r := by omega
    simp [node, this]

theorem rk_le {s : State} (g : Good s) {v} (h : s.vs v = true) : rk v ≤ s.rounds := by
  match v with
  | none => exact Nat.zero_le _
  | some (p, r) => exact (g.vr p r h).2.2

theorem desc_sound (s : State) : ∀ fuel l c, c ∈ descendants s fuel l →
    ∃ v b, v ∈ l ∧ s.es v b = true ∧ Reach s b c := by
  intro fuel
  induction fuel with
  | zero => intro l c h; simp [descendants] at h
  | succ f ih =>
    intro l c h
    simp only [descendants, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem,
      Bool.and_eq_true, List.any_eq_true] at h
    rcases h.2 with h | h
    · obtain ⟨_, _, v, hv, e⟩ := h
      exact ⟨v, c, hv, e, .refl _⟩
    · obtain ⟨v, b, hv, e, r⟩ := ih _ _ h
      simp only [List.mem_filter, Bool.and_eq_true, List.any_eq_true] at hv
      obtain ⟨_, _, w, hw, e'⟩ := hv
      exact ⟨w, v, hw, e', .head e r⟩

theorem desc_complete {s : State} (g : Good s) : ∀ fuel l v b c, v ∈ l → s.es v b = true →
    Reach s b c → rk v ≤ fuel → c ∈ descendants s fuel l := by
  intro fuel
  induction fuel with
  | zero => intro l v b c _ e _ h; have := (g.ed _ _ e).2.2; omega
  | succ f ih =>
    intro l v b c hv e r h
    obtain ⟨_, h2, h3⟩ := g.ed _ _ e
    simp only [descendants, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem]
    refine ⟨mem_vertices g (r.vs g h2), ?_⟩
    have hb : b ∈ (vertices s).filter fun c => s.vs c && l.any fun v => s.es v c := by
      simp only [List.mem_filter, Bool.and_eq_true, List.any_eq_true]
      exact ⟨mem_vertices g h2, h2, v, hv, e⟩
    cases r with
    | refl => left; simpa only [List.mem_filter] using hb
    | head e' r' => right; exact ih _ b _ c hb e' r' (by omega)

theorem mem_history {s : State} (g : Good s) {v c} (hv : s.vs v = true) :
    c ∈ history s v ↔ Reach s v c := by
  simp only [history, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq]
  constructor
  · rintro ⟨_, h | h⟩
    · subst h; exact .refl _
    · obtain ⟨w, b, hw, e, r⟩ := desc_sound s _ _ _ h
      simp only [List.mem_singleton] at hw
      subst hw; exact .head e r
  · intro r
    refine ⟨mem_vertices g (r.vs g hv), ?_⟩
    cases r with
    | refl => left; rfl
    | head e r =>
      right
      exact desc_complete g _ _ v _ _ (List.mem_singleton.2 rfl) e r
        (Nat.le_succ_of_le (rk_le g hv))

theorem history_contains {s : State} (g : Good s) {v c} (hv : s.vs v = true) :
    (history s v).contains c = true ↔ Reach s v c := by
  rw [List.contains_iff_mem, mem_history g hv]

theorem Ext.reach {s t : State} (x : Ext s t) (g : Good s) {v c} (hv : s.vs v = true) :
    Reach t v c ↔ Reach s v c := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | head e _ ih =>
      have e' := x.old _ _ hv e
      exact .head e' (ih (g.ed _ _ e').2.1)
  · intro h
    clear hv
    induction h with
    | refl => exact .refl _
    | head e _ ih => exact .head (x.es _ _ e) ih

theorem Ext.history {s t : State} (x : Ext s t) (g : Good s) (g' : Good t) {v}
    (hv : s.vs v = true) : history t v = history s v := by
  have hV : vertices t = vertices s := by simp only [vertices, x.n, x.rounds]
  have key : ∀ c, c ∈ Sailfish.history t v ↔ c ∈ Sailfish.history s v := fun c => by
    rw [mem_history g hv, mem_history g' (x.vs _ hv), x.reach g hv]
  simp only [Sailfish.history, hV, List.mem_filter] at key ⊢
  refine List.filter_congr fun c hc => ?_
  have := key c
  simp only [hc, true_and] at this
  exact Bool.eq_iff_iff.2 this

theorem Ext.lv {s t : State} (x : Ext s t) (r) : leaderVertex t r = leaderVertex s r := by
  simp only [leaderVertex, x.leader]

theorem Ext.prev {s t : State} (x : Ext s t) (g : Good s) (g' : Good t) {v}
    (hv : s.vs v = true) (r) : previousLeader t v r = previousLeader s v r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [previousLeader, x.lv, x.history g g' hv, ih]

theorem prev_le (s : State) (v r) : previousLeader s v r ≤ r - 1 := by
  induction r with
  | zero => simp [previousLeader]
  | succ r ih => simp only [previousLeader]; split <;> omega

theorem prev_vs {s : State} (g : Good s) {v} (hv : s.vs v = true) (r) :
    s.vs (leaderVertex s (previousLeader s v r)) = true := by
  induction r with
  | zero => simpa [previousLeader, leaderVertex] using g.vg
  | succ r ih =>
    simp only [previousLeader]; split
    · rename_i h; exact ((history_contains g hv).1 h).vs g hv
    · exact ih

theorem prev_ge {s : State} (g : Good s) {v} (hv : s.vs v = true) {k} (r) (h : k < r)
    (hk : Reach s v (leaderVertex s k)) : k ≤ previousLeader s v r := by
  induction r with
  | zero => omega
  | succ r ih =>
    simp only [previousLeader]; split
    · omega
    · rename_i hn
      by_cases e : k = r
      · subst e; exact absurd ((history_contains g hv).2 hk) hn
      · exact ih (by omega)

theorem Ext.lin {s t : State} (x : Ext s t) (g : Good s) (g' : Good t) : ∀ fuel r,
    s.vs (leaderVertex s r) = true → linearize t fuel r = linearize s fuel r := by
  intro fuel
  induction fuel with
  | zero => intro r _; simp [linearize]
  | succ f ih =>
    intro r hr
    cases r with
    | zero => simp [linearize]
    | succ r =>
      simp only [linearize, x.lv, x.prev g g' hr, x.history g g' hr,
        x.history g g' (prev_vs g hr _), ih _ (prev_vs g hr _)]

theorem lin_fuel (s : State) : ∀ f f' r, r ≤ f → r ≤ f' → linearize s f r = linearize s f' r := by
  intro f
  induction f with
  | zero => intro f' r h _; obtain rfl : r = 0 := by omega
            cases f' <;> simp [linearize]
  | succ f ih =>
    intro f' r h h'
    cases r with
    | zero => cases f' <;> simp [linearize]
    | succ r =>
      cases f' with
      | zero => omega
      | succ f' =>
        have := prev_le s (leaderVertex s (r+1)) (r+1)
        simp only [linearize]
        rw [ih f' _ (by omega) (by omega)]

theorem lin_prefix {s : State} (g : Good s) {c}
    (H : ∀ r, c < r → s.vs (leaderVertex s r) = true → Reach s (leaderVertex s r) (leaderVertex s c)) :
    ∀ f r, c ≤ r → r ≤ f → s.vs (leaderVertex s r) = true →
      linearize s f c <+: linearize s f r := by
  intro f
  induction f with
  | zero => intro r _ _ _; simp [linearize]
  | succ f ih =>
    intro r h1 h2 hr
    by_cases e : c = r
    · subst e; exact List.prefix_refl _
    · cases r with
      | zero => omega
      | succ r =>
        have a := prev_ge g hr (r+1) (by omega) (H (r+1) (by omega) hr)
        have b := prev_le s (leaderVertex s (r+1)) (r+1)
        have := ih _ a (by omega) (prev_vs g hr _)
        rw [lin_fuel s (f+1) f c (by omega) (by omega)]
        simp only [linearize, List.append_assoc]
        exact this.trans (List.prefix_append _ _)

theorem lin_last (s : State) (f r) (h : 0 < r) (hf : 0 < f) :
    leaderVertex s r ∈ linearize s f r := by
  cases f with
  | zero => omega
  | succ f => cases r with
    | zero => omega
    | succ r => simp [linearize]

def Com (s : State) (c : Nat) : Prop :=
  s.quorum (fun v => s.es (some (v, c + 1)) (leaderVertex s c)) = true

structure Inv (s : State) : Prop where
  good : Good s
  ldr : ∀ r, s.leader r < s.n
  bz : ∀ p, s.byzantine p = true → p < s.n
  hon : s.quorum (fun p => decide (p < s.n) && !s.byzantine p) = true
  mono : ∀ a b : Node → Bool, (∀ p, b p = true → p < s.n) → (∀ p, a p = true → b p = true) →
      s.quorum a = true → s.quorum b = true
  inter : ∀ a b, s.quorum a = true → s.quorum b = true →
      ∃ p, a p = true ∧ b p = true ∧ s.byzantine p = false
  vc : ∀ p r, s.vs (some (p, r)) = true → s.byzantine p = false → r ≤ s.round p
  eq : ∀ p r, s.vs (some (p, r)) = true → 2 ≤ r →
      s.quorum (fun q => s.es (some (p, r)) (some (q, r - 1))) = true
  ld : ∀ r, s.vs (some (s.leader r, r)) = true → 2 ≤ r →
      s.es (some (s.leader r, r)) (leaderVertex s (r - 1)) = true ∨
      s.quorum (fun q => s.vs (some (q, r)) && !s.es (some (q, r)) (leaderVertex s (r - 1))) = true
  ge : ∀ p r, s.vs (some (p, r)) = true → 2 ≤ r → s.gst ≤ r → s.byzantine p = false →
      ∀ q, q < s.n → s.byzantine q = false → s.es (some (p, r)) (some (q, r - 1)) = true
  lg : ∀ p, s.byzantine p = false → s.log p = [] ∨
      ∃ c, 0 < c ∧ Com s c ∧ s.log p = linearize s (s.rounds + 1) c
  cm : ∀ r p, 0 < r → s.gst ≤ r → s.byzantine (s.leader r) = false → p < s.n →
      s.byzantine p = false → r + 2 ≤ s.round p →
      Com s r ∧ ∃ c, r ≤ c ∧ Com s c ∧ s.log p = linearize s (s.rounds + 1) c

theorem Inv.com_vs {s : State} (i : Inv s) {c} (h : Com s c) : s.vs (leaderVertex s c) = true := by
  obtain ⟨p, a, _⟩ := i.inter _ _ h h
  exact (i.good.ed _ _ a).2.1

theorem Inv.com_reach {s : State} (i : Inv s) {c} (hc : Com s c) (c0 : 0 < c) : ∀ r, c + 2 ≤ r →
    ∀ p, s.vs (some (p, r)) = true → Reach s (some (p, r)) (leaderVertex s c) := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    intro p hp
    have q := i.eq p (r+1) hp (by omega)
    simp only [Nat.add_sub_cancel] at q
    by_cases e : r = c + 1
    · subst e
      obtain ⟨v, a, b, _⟩ := i.inter _ _ q hc
      exact .head a (.head b (.refl _))
    · obtain ⟨v, a, _, _⟩ := i.inter _ _ q q
      exact .head a (ih (by omega) v (i.good.ed _ _ a).2.1)

theorem Inv.com_leader {s : State} (i : Inv s) {c} (hc : Com s c) (c0 : 0 < c) (r) (hr : c < r)
    (hv : s.vs (leaderVertex s r) = true) : Reach s (leaderVertex s r) (leaderVertex s c) := by
  have e : leaderVertex s r = some (s.leader r, r) := by
    unfold leaderVertex; rw [ite_eq_right (by omega)]
  rw [e] at hv ⊢
  by_cases h : c + 2 ≤ r
  · exact i.com_reach hc c0 r h _ hv
  · obtain rfl : r = c + 1 := by omega
    rcases i.ld _ hv (by omega) with h | h
    · exact .head h (.refl _)
    · obtain ⟨p, a, b, _⟩ := i.inter _ _ h hc
      simp only [Nat.add_sub_cancel] at a
      simp only [b] at a
      simp at a

theorem Inv.com_prefix {s : State} (i : Inv s) {c d} (hc : Com s c) (c0 : 0 < c) (hd : Com s d)
    (h : c ≤ d) : linearize s (s.rounds + 1) c <+: linearize s (s.rounds + 1) d := by
  have v := i.com_vs hd
  refine lin_prefix i.good (fun r => i.com_leader hc c0 r) _ _ h ?_ v
  have := rk_le i.good v
  unfold leaderVertex at this
  split at this
  · omega
  · simp only [rk] at this; omega

theorem prefix_get {α} {a b : List α} (h : a <+: b) (i) (hi : i < a.length) : b[i]? = a[i]? := by
  obtain ⟨t, rfl⟩ := h
  exact List.getElem?_append_left hi

theorem Inv.agreement {s : State} (i : Inv s) : agreement s := by
  intro p q k _ _ bp bq hp hq
  rcases i.lg p bp with e | ⟨c, c0, hc, e⟩
  · rw [e] at hp; simp at hp
  rcases i.lg q bq with e' | ⟨d, d0, hd, e'⟩
  · rw [e'] at hq; simp at hq
  rw [e] at hp ⊢; rw [e'] at hq ⊢
  rcases Nat.le_total c d with h | h
  · exact (prefix_get (i.com_prefix hc c0 hd h) k hp).symm
  · exact prefix_get (i.com_prefix hd d0 hc h) k hq

theorem Inv.commits {s : State} (i : Inv s) : commits s := by
  intro r p r0 _ hg hl hp bp hr
  obtain ⟨hc, c, h, hd, e⟩ := i.cm r p r0 hg hl hp bp hr
  rw [e]
  exact (i.com_prefix hc r0 hd h).subset (lin_last s _ r r0 (by omega))

theorem Inv.edges {s : State} (i : Inv s) : edges_descend s := by
  intro p r c _ h
  obtain ⟨_, h2, h3⟩ := i.good.ed _ _ h
  refine ⟨h2, ?_⟩
  match c with
  | none => simp only [rk] at h3 ⊢; omega
  | some (_, k) => simpa only [rk] using h3

/-- what a new vertex must satisfy -/
structure New (s : State) (p r : Nat) (d : Node → Bool) : Prop where
  fresh : s.vs (some (p, r)) = false
  pn : p < s.n
  r0 : 0 < r
  rR : r ≤ s.rounds
  dl : 2 ≤ r → ∀ q, d q = true → s.vs (some (q, r - 1)) = true
  qu : 2 ≤ r → s.quorum d = true
  may : 2 ≤ r → leaderMay s p r d = true
  gs : 2 ≤ r → s.gst ≤ r → s.byzantine p = false →
    ∀ q, q < s.n → s.byzantine q = false → d q = true

/-- `t` is `s` with the new vertex, whatever its rounds and logs -/
structure Added (s t : State) (p r : Nat) (d : Node → Bool) : Prop where
  n : t.n = s.n
  rounds : t.rounds = s.rounds
  leader : t.leader = s.leader
  quorum : t.quorum = s.quorum
  gst : t.gst = s.gst
  byz : t.byzantine = s.byzantine
  vs : t.vs = (add s p r d).vs
  es : t.es = (add s p r d).es

theorem Added.vs_iff {s t : State} {p r d} (a : Added s t p r d) (v) :
    t.vs v = true ↔ v = some (p, r) ∨ s.vs v = true := by
  rw [a.vs]; simp [add]

theorem Added.es_iff {s t : State} {p r d} (a : Added s t p r d) (v w) :
    t.es v w = true ↔ s.es v w = true ∨ (v = some (p, r) ∧
      ((r = 1 ∧ w = none) ∨ (r ≠ 1 ∧ ∃ q, w = some (q, r - 1) ∧ r ≠ 0 ∧ d q = true))) := by
  rw [a.es]
  simp only [add, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
  by_cases h : r = 1
  · simp [h]
  · rw [ite_eq_right h]
    match w with
    | none => simp [h]
    | some (q, k) =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, h, false_and, false_or, ne_eq,
        not_false_eq_true, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨q, by rw [← h1]; rfl, by omega, h2⟩
      · rintro ⟨q', h1, h2, h3⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨by omega, h3⟩

theorem Added.ext {s t : State} {p r d} (a : Added s t p r d) (w : New s p r d) : Ext s t where
  n := a.n
  rounds := a.rounds
  leader := a.leader
  quorum := a.quorum
  vs v h := (a.vs_iff v).2 (.inr h)
  es v w h := (a.es_iff v w).2 (.inl h)
  old v u h e := by
    rcases (a.es_iff v u).1 e with h' | ⟨h', _⟩
    · exact h'
    · rw [h', w.fresh] at h; exact absurd h (by simp)

theorem Added.good {s t : State} {p r d} (a : Added s t p r d) (w : New s p r d) (g : Good s) :
    Good t where
  vg := (a.vs_iff _).2 (.inr g.vg)
  vr q k h := by
    rw [a.n, a.rounds]
    rcases (a.vs_iff _).1 h with h | h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨w.pn, w.r0, w.rR⟩
    · exact g.vr q k h
  ed v u h := by
    rcases (a.es_iff v u).1 h with h | ⟨e, k⟩
    · obtain ⟨h1, h2, h3⟩ := g.ed _ _ h
      exact ⟨(a.vs_iff _).2 (.inr h1), (a.vs_iff _).2 (.inr h2), h3⟩
    · clear h
      subst e
      refine ⟨(a.vs_iff _).2 (.inl rfl), ?_⟩
      rcases k with ⟨rfl, rfl⟩ | ⟨h1, q, rfl, h2, h3⟩
      · exact ⟨(a.vs_iff _).2 (.inr g.vg), rfl⟩
      · exact ⟨(a.vs_iff _).2 (.inr (w.dl (by omega) q h3)), by simp only [rk]; omega⟩

theorem Added.com {s t : State} {p r d} (a : Added s t p r d) (w : New s p r d) (i : Inv s) {c}
    (h : Com s c) : Com t c := by
  unfold Com at h ⊢
  rw [a.quorum, (a.ext w).lv]
  refine i.mono _ _ (fun q hq => ?_) (fun q hq => (a.ext w).es _ _ hq) h
  have g := a.good w i.good
  rw [← a.n]
  exact (g.vr _ _ (g.ed _ _ hq).1).1

theorem Added.lin {s t : State} {p r d} (a : Added s t p r d) (w : New s p r d) (i : Inv s) {c}
    (h : Com s c) : linearize t (t.rounds + 1) c = linearize s (s.rounds + 1) c := by
  rw [a.rounds]
  exact (a.ext w).lin i.good (a.good w i.good) _ _ (i.com_vs h)

theorem Added.inv {s t : State} {p r d} (a : Added s t p r d) (w : New s p r d) (i : Inv s)
    (vc : ∀ q k, t.vs (some (q, k)) = true → t.byzantine q = false → k ≤ t.round q)
    (lg : ∀ q, t.byzantine q = false → t.log q = s.log q ∨
      ∃ c, 0 < c ∧ Com s c ∧ t.log q = linearize s (s.rounds + 1) c)
    (cm : ∀ k q, 0 < k → s.gst ≤ k → s.byzantine (s.leader k) = false → q < s.n →
      s.byzantine q = false → k + 2 ≤ t.round q →
      Com s k ∧ ∃ c, k ≤ c ∧ Com s c ∧ t.log q = linearize s (s.rounds + 1) c) : Inv t := by
  have x := a.ext w
  have g := a.good w i.good
  have new : ∀ q k, t.vs (some (q, k)) = true → (q = p ∧ k = r) ∨ s.vs (some (q, k)) = true := by
    intro q k h
    rcases (a.vs_iff _).1 h with h | h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact .inl h
    · exact .inr h
  have edge : ∀ q, 2 ≤ r → d q = true → t.es (some (p, r)) (some (q, r - 1)) = true := by
    intro q h2 h
    exact (a.es_iff _ _).2 (.inr ⟨rfl, .inr ⟨by omega, q, rfl, by omega, h⟩⟩)
  have edn : ∀ v u, t.es v u = true → ∀ q k, u = some (q, k) → q < s.n := by
    intro v u h q k e
    rw [← a.n]; subst e
    exact (g.vr _ _ (g.ed _ _ h).2.1).1
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, vc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a.leader, a.n]; exact i.ldr
  · rw [a.byz, a.n]; exact i.bz
  · rw [a.quorum, a.n, a.byz]; exact i.hon
  · rw [a.quorum, a.n]; exact i.mono
  · rw [a.quorum, a.byz]; exact i.inter
  · intro q k h h2
    rw [a.quorum]
    rcases new q k h with ⟨rfl, rfl⟩ | h
    · exact i.mono _ _ (fun v hv => edn _ _ hv v _ rfl) (fun v hv => edge v h2 hv) (w.qu h2)
    · exact i.mono _ _ (fun v hv => edn _ _ hv v _ rfl) (fun v hv => x.es _ _ hv) (i.eq q k h h2)
  · intro k h h2
    rw [a.quorum, x.lv]
    rw [a.leader] at h ⊢
    have old : ∀ v, s.vs (some (v, k)) = true →
        s.es (some (v, k)) (leaderVertex s (k - 1)) = false →
        (t.vs (some (v, k)) && !t.es (some (v, k)) (leaderVertex s (k - 1))) = true := by
      intro v h1 h3
      have : t.es (some (v, k)) (leaderVertex s (k - 1)) = false := by
        rw [Bool.eq_false_iff]; intro h4
        rw [x.old _ _ h1 h4] at h3; cases h3
      rw [this, x.vs _ h1]; rfl
    have small : ∀ v, (t.vs (some (v, k)) && !t.es (some (v, k)) (leaderVertex s (k - 1))) = true →
        v < s.n := by
      intro v hv
      simp only [Bool.and_eq_true] at hv
      rw [← a.n]; exact (g.vr _ _ hv.1).1
    rcases new _ k h with ⟨e, rfl⟩ | h'
    · have lv : leaderVertex s (k - 1) = some (s.leader (k - 1), k - 1) := by
        unfold leaderVertex; rw [ite_eq_right (by omega)]
      by_cases hd : d (s.leader (k - 1)) = true
      · left; rw [lv, e]; exact edge _ h2 hd
      · right
        have m := w.may h2
        simp only [leaderMay, noLeaderVoteQuorum, Bool.or_eq_true, decide_eq_true_eq, e, hd,
          ne_eq, not_true_eq_false, false_or, Bool.false_eq_true] at m
        refine i.mono _ _ small (fun v hv => ?_) m
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hv
        rcases hv with rfl | ⟨h1, h3⟩
        · have : t.es (some (v, k)) (leaderVertex s (k - 1)) = false := by
            rw [Bool.eq_false_iff]; intro h4
            rcases (a.es_iff _ _).1 h4 with h4 | ⟨_, h4⟩
            · have := (i.good.ed _ _ h4).1
              rw [w.fresh] at this; cases this
            · rcases h4 with ⟨h4, _⟩ | ⟨_, q, h4, _, h5⟩
              · omega
              · rw [lv] at h4
                simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h4
                rw [h4] at hd; exact hd h5
          rw [this, (a.vs_iff _).2 (.inl rfl)]; rfl
        · refine old v h1 ?_
          rw [Bool.eq_false_iff]; intro h4
          rw [h4, (i.good.ed _ _ h4).2.1] at h3
          simp at h3
    · rcases i.ld k h' h2 with h3 | h3
      · left; exact x.es _ _ h3
      · right
        refine i.mono _ _ small (fun v hv => ?_) h3
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv
        exact old v hv.1 hv.2
  · intro q k h h2 hg hb v hv hbv
    rw [a.gst] at hg
    rw [a.byz] at hb hbv
    rw [a.n] at hv
    rcases new q k h with ⟨rfl, rfl⟩ | h
    · exact edge v h2 (w.gs h2 hg hb v hv hbv)
    · exact x.es _ _ (i.ge q k h h2 hg hb v hv hbv)
  · intro q hq
    rcases lg q hq with h | ⟨c, c0, hc, h⟩
    · rw [a.byz] at hq
      rcases i.lg q hq with h' | ⟨c, c0, hc, h'⟩
      · left; rw [h, h']
      · right; exact ⟨c, c0, a.com w i hc, by rw [h, h', a.lin w i hc]⟩
    · right; exact ⟨c, c0, a.com w i hc, by rw [h, a.lin w i hc]⟩
  · intro k q k0 hg hl hq hb hr
    rw [a.gst] at hg
    rw [a.byz] at hl hb
    rw [a.leader] at hl
    rw [a.n] at hq
    obtain ⟨h1, c, h2, h3, h4⟩ := cm k q k0 hg hl hq hb hr
    exact ⟨a.com w i h1, c, h2, a.com w i h3, by rw [h4, a.lin w i h3]⟩

theorem start_inv (c : Setup) (h : c.fits) : Inv { init with
    n := c.n, rounds := c.rounds, gst := c.gst, byzantine := c.byzantine, quorum := c.quorum
    leader := c.leader } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have nov : ∀ p r, init.vs (some (p, r)) = false := fun p r => rfl
  refine ⟨⟨rfl, ?_, ?_⟩, h4, h3, h5, h6, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p r h; cases h
  · intro a b h; cases h
  · intro a b ha hb
    obtain ⟨p, hp, hq⟩ := h8 _ _ (h7 a ha) hb
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact ⟨p, hp.1, hq, hp.2⟩
  · intro p r h; cases h
  · intro p r h; cases h
  · intro r h; cases h
  · intro p r h; cases h
  · intro p _; exact .inl rfl
  · intro r p _ _ _ _ _ h; exact absurd h (Nat.not_succ_le_zero _)

theorem step_correct {s : State} (i : Inv s) (p r d) : Inv (step s (.correct p r d)) := by
  simp only [step]
  split
  case isFalse => exact i
  rename_i h
  obtain ⟨pn, pb, pr, rR⟩ := h
  have fresh : s.vs (some (p, r)) = false := by
    rw [Bool.eq_false_iff]; intro h
    have := i.vc p r h pb; omega
  have vcs : ∀ t : State, Added s t p r d → (∀ q, t.round q = if q = p then r else s.round q) →
      ∀ q k, t.vs (some (q, k)) = true → t.byzantine q = false → k ≤ t.round q := by
    intro t a hr q k h hb
    rw [hr]; rw [a.byz] at hb
    rcases (a.vs_iff _).1 h with h | h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [ite_eq_left h.1, h.2]; exact Nat.le_refl _
    · have := i.vc q k h hb
      split
      · rename_i e; subst e; omega
      · exact this
  split
  · split
    case isFalse => exact i
    rename_i r1
    subst r1
    have a : Added s { add s p 1 d with round := fun q => if q = p then 1 else s.round q } p 1 d :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine a.inv ⟨fresh, pn, by omega, rR, by omega, by omega, by omega, by omega⟩ i
      (vcs _ a fun _ => rfl) (fun q _ => .inl rfl) ?_
    intro k q k0 hg hl hq hb hr
    simp only at hr
    split at hr
    · omega
    · exact i.cm k q k0 hg hl hq hb hr
  · rename_i r0
    split
    case isFalse => exact i
    rename_i h
    obtain ⟨h1, h2, h3, _, h5⟩ := h
    have w : New s p r d := ⟨fresh, pn, by omega, rR, fun _ => h1, fun _ => h2, fun _ => h5,
      fun _ hg _ => h3 hg⟩
    refine Added.inv (s := s) (p := p) (r := r) (d := d) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ w i
      (vcs _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ fun _ => rfl) ?_ ?_
    · intro q _
      simp only
      split
      · rename_i hc
        exact .inr ⟨r - 2, by omega, votes i hc.2.1 hc.2.2, rfl⟩
      · exact .inl rfl
    · intro k q k0 hg hl hq hb hr
      simp only at hr ⊢
      by_cases e : q = p
      · subst e
        rw [ite_eq_left rfl] at hr
        have hall := h3 (by omega)
        have vq := h1 q (hall q pn pb)
        have rq := i.vc q _ vq pb
        by_cases e : k + 2 = r
        · have key : s.quorum (fun v => d v &&
              s.es (some (v, r - 1)) (leaderVertex s (r - 2))) = true := by
            refine i.mono _ _ ?_ ?_ i.hon
            · intro v hv
              simp only [Bool.and_eq_true] at hv
              exact (i.good.vr _ _ (h1 v hv.1)).1
            · intro v hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv ⊢
              have dv := hall v hv.1 hv.2
              refine ⟨dv, ?_⟩
              have := i.ge v (r - 1) (h1 v dv) (by omega) (by omega) hv.2 (s.leader k) (i.ldr k) hl
              have e2 : r - 2 = k := by omega
              have e3 : r - 1 - 1 = k := by omega
              rw [e3] at this
              rw [e2]; unfold leaderVertex; rw [ite_eq_right (by omega)]; exact this
          have c := votes i (by omega) key
          rw [ite_eq_left ⟨rfl, by omega, key⟩]
          have e2 : r - 2 = k := by omega
          rw [e2] at c ⊢
          exact ⟨c, k, Nat.le_refl _, c, rfl⟩
        · obtain ⟨a1, a2⟩ := i.cm k q k0 hg hl hq hb (by omega)
          refine ⟨a1, ?_⟩
          split
          · rename_i hc
            exact ⟨r - 2, by omega, votes i hc.2.1 hc.2.2, rfl⟩
          · exact a2
      · rw [ite_eq_right e] at hr
        rw [ite_eq_right (fun h => e h.1)]
        exact i.cm k q k0 hg hl hq hb hr
where
  votes {s : State} (i : Inv s) {r : Nat} {d : Node → Bool} (h : 2 < r)
      (q : s.quorum (fun v => d v && s.es (some (v, r - 1)) (leaderVertex s (r - 2))) = true) :
      Com s (r - 2) := by
    have e : r - 2 + 1 = r - 1 := by omega
    unfold Com
    rw [e]
    refine i.mono _ _ ?_ ?_ q
    · intro v hv; exact (i.good.vr _ _ (i.good.ed _ _ hv).1).1
    · intro v hv; simp only [Bool.and_eq_true] at hv; exact hv.2

theorem step_byz {s : State} (i : Inv s) (p r d) : Inv (step s (.byzantine p r d)) := by
  simp only [step]
  split
  case isFalse => exact i
  rename_i h
  obtain ⟨pb, r0, rR, fresh⟩ := h
  have pn : p < s.n := i.bz p pb
  have fin : New s p r d → Inv (add s p r d) := by
    intro w
    have a : Added s (add s p r d) p r d := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine a.inv w i ?_ (fun _ _ => .inl rfl) i.cm
    intro q k h hb
    rcases (a.vs_iff _).1 h with h | h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [h.1] at hb
      exact absurd (pb.symm.trans hb) (by simp)
    · exact i.vc q k h hb
  split
  · rename_i r1
    subst r1
    exact fin ⟨fresh, pn, by omega, rR, by omega, by omega, by omega, by omega⟩
  · split
    case isFalse => exact i
    rename_i h
    obtain ⟨h1, h2, h5⟩ := h
    exact fin ⟨fresh, pn, by omega, rR, fun _ => h1, fun _ => h2, fun _ => h5,
      fun _ _ hb => absurd (pb.symm.trans hb) (by simp)⟩

theorem step_inv {s : State} (h : s = init ∨ (0 < s.n ∧ Inv s)) (a : Action) :
    step s a = init ∨ (0 < (step s a).n ∧ Inv (step s a)) := by
  have keep : ∀ (s : State) a, 0 < s.n → 0 < (step s a).n := by
    intro s a h
    cases a <;> simp only [step] <;> (repeat' split) <;> first | exact h | (simp_all; done) | omega
  rcases h with rfl | ⟨n0, i⟩
  · cases a with
    | start c =>
      by_cases h : c.fits
      · right
        have e : step init (.start c) = _ := ite_eq_left ⟨rfl, h⟩
        rw [e]
        exact ⟨h.1, start_inv c h⟩
      · left; exact ite_eq_right fun k => h k.2
    | correct p r d => left; exact ite_eq_right fun k => Nat.not_lt_zero _ k.1
    | byzantine p r d => left; exact ite_eq_right fun k => by cases k.1
  · refine .inr ⟨keep s a n0, ?_⟩
    cases a with
    | start c =>
      have e : step s (.start c) = s := ite_eq_right fun k => by omega
      rw [e]; exact i
    | correct p r d => exact step_correct i p r d
    | byzantine p r d => exact step_byz i p r d

theorem reachable_inv (actions) : run actions = init ∨ (0 < (run actions).n ∧ Inv (run actions)) := by
  have : ∀ (l : List Action) s, (s = init ∨ (0 < s.n ∧ Inv s)) →
      (l.foldl step s = init ∨ (0 < (l.foldl step s).n ∧ Inv (l.foldl step s))) := by
    intro l
    induction l with
    | nil => intro s h; exact h
    | cons a l ih => intro s h; exact ih _ (step_inv h a)
  exact this actions init (.inl rfl)

theorem commits.always.holds : Sailfish.commits.always := by
  intro l
  rcases reachable_inv l with h | ⟨_, i⟩
  · rw [h]; intro r p _ _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  · exact i.commits

end Sailfish
