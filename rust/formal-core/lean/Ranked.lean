namespace Temporal

inductive Table (β : Type) where
  | leaf
  | node (left : Table β) (entry : β) (right : Table β)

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

inductive Need (α : Type) where
  | again (group : α → Bool)
  | weak (group : α → Bool)
  | strong (group : α → Bool)

def Need.holds {σ α : Type} (init : σ) (step : σ → α → σ) (run : Nat → α) : Need α → Prop
  | .again group => ∀ n, ∃ m, n ≤ m ∧ group (run m) = true
  | .weak group => Temporal.weak init step (fun a => group a = true) run
  | .strong group => Temporal.strong init step (fun a => group a = true) run

protected abbrev Ranks := List (Nat × Nat)

protected abbrev Ranked (σ : Type) := σ × Temporal.Ranks × Nat × List Nat

def Need.takes {α : Type} (own : Nat) (a : α) (k : Nat) : Need α → Bool
  | .again group => group a
  | .weak group | .strong group => !Nat.beq k own && group a

def Need.ready {α : Type} (own : Nat) (moves : List (α × Nat)) : Need α → Bool
  | .again _ => true
  | .weak group | .strong group => moves.any fun m => group m.1 && !Nat.beq m.2 own

def Need.watches {α : Type} (a : α) : Need α → Bool
  | .again _ => false
  | .weak group | .strong group => group a

def Need.lasts {α : Type} : Need α → Bool
  | .strong _ => true
  | _ => false

protected def descends {α : Type} (needs : List (Need α)) (own : Nat) (moves : List (α × Nat))
    (a : α) (k : Nat) : Temporal.Ranks → Temporal.Ranks → Bool
  | (r, h) :: inner, (r', h') :: inner' =>
    Nat.blt r' r || (Nat.beq r' r && (Nat.beq h' h && match needs[h]? with
      | none => false
      | some need => !need.takes own a k &&
        (need.ready own moves || (need.lasts && (!inner.isEmpty &&
          (inner'.isEmpty || Temporal.descends needs own moves a k inner inner'))))))
  | _, _ => false

theorem settles (f : Nat → Nat) {n : Nat} (falls : ∀ m, n ≤ m → f (m + 1) ≤ f m) :
    ∃ m, n ≤ m ∧ ∀ k, m ≤ k → f k = f m := by
  obtain ⟨m, hm, low⟩ := least (p := fun m => n ≤ m) f ⟨n, Nat.le_refl n⟩
  refine ⟨m, hm, fun k hk => Nat.le_antisymm ?_ (low k (Nat.le_trans hm hk))⟩
  induction k with
  | zero => obtain rfl := Nat.le_zero.mp hk; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge k m with before | after
    · obtain rfl : m = k + 1 := by omega
      exact Nat.le_refl _
    · exact Nat.le_trans (falls k (Nat.le_trans hm after)) (ih after)

theorem descends_ends {σ α : Type} {init : σ} {step : σ → α → σ} {run : Nat → α}
    {needs : List (Need α)} (holds : ∀ need ∈ needs, need.holds init step run)
    {moves : Nat → List (α × Nat)} {own place : Nat → Nat}
    (mine : ∀ m, (run m, place m) ∈ moves m)
    (stays : ∀ m a k, needs.any (·.watches a) = true → (a, k) ∈ moves m →
      (k = own m ↔ step (states init step run m) a = states init step run m))
    (same : ∀ m a k, needs.any (·.watches a) = true → (a, k) ∈ moves m →
      step (states init step run m) a = states init step run (m + 1) → k = place m)
    (every : ∀ m a, ∃ k, (a, k) ∈ moves m) :
    ∀ (depth : Nat) (ranks : Nat → Temporal.Ranks) (n : Nat),
      (∀ m, n ≤ m → (ranks m).length ≤ depth) →
      (∀ m, n ≤ m → ∀ a, (a, place m) ∈ moves m →
        Temporal.descends needs (own m) (moves m) a (place m) (ranks m) (ranks (m + 1)) = true) →
      False := by
  have moved : ∀ {group : α → Bool},
      (∀ a, group a = true → needs.any (·.watches a) = true) → ∀ {n : Nat},
      (∃ m, n ≤ m ∧ taken step (fun a => group a = true) (states init step run m)
        (states init step run (m + 1))) →
      ∃ m, n ≤ m ∧ ∃ a, (a, place m) ∈ moves m ∧
        (!Nat.beq (place m) (own m) && group a) = true := by
    intro group watched n ⟨m, hm, moves', a, member, hits⟩
    obtain ⟨k, hk⟩ := every m a
    have at' := same m a k (watched a member) hk hits
    refine ⟨m, hm, a, at' ▸ hk, ?_⟩
    have away : place m ≠ own m := fun zero =>
      moves' (hits ▸ (stays m a k (watched a member) hk).mp (at'.trans zero))
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨Bool.eq_false_iff.mpr fun h => away (Nat.eq_of_beq_eq_true h), member⟩
  have can : ∀ {group : α → Bool},
      (∀ a, group a = true → needs.any (·.watches a) = true) → ∀ {m : Nat},
      ((moves m).any fun x => group x.1 && !Nat.beq x.2 (own m)) = true →
      enabled step (fun a => group a = true) (states init step run m) := by
    intro group watched m on
    simp only [List.any_eq_true, Bool.and_eq_true] at on
    obtain ⟨⟨a, k⟩, hk, member, away⟩ := on
    exact ⟨a, member, fun stay => by simp [(stays m a k (watched a member) hk).mpr stay] at away⟩
  intro depth
  induction depth with
  | zero =>
    intro ranks n short falls
    have := falls n (Nat.le_refl n) _ (mine n)
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp (short n (Nat.le_refl n)))] at this
    simp [Temporal.descends] at this
  | succ depth ih =>
    intro ranks n short falls
    have shape : ∀ m, n ≤ m → ∀ a, (a, place m) ∈ moves m →
        ∃ r h inner r' h' inner', ranks m = (r, h) :: inner ∧
          ranks (m + 1) = (r', h') :: inner' ∧ (r' < r ∨ r' = r ∧ h' = h ∧
            ∃ need, needs[h]? = some need ∧ need.takes (own m) a (place m) = false ∧
              (need.ready (own m) (moves m) = true ∨ need.lasts = true ∧ inner.isEmpty = false ∧
                (inner'.isEmpty = true ∨
                  Temporal.descends needs (own m) (moves m) a (place m) inner inner' = true))) := by
      intro m hm a ha
      have := falls m hm a ha
      match h1 : ranks m, h2 : ranks (m + 1) with
      | [], _ => simp [h1, Temporal.descends] at this
      | _ :: _, [] => simp [h1, h2, Temporal.descends] at this
      | (r, h) :: inner, (r', h') :: inner' =>
        refine ⟨r, h, inner, r', h', inner', rfl, rfl, ?_⟩
        rw [h1, h2] at this
        simp only [Temporal.descends, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq,
          Nat.beq_eq] at this
        rcases this with lower | ⟨eq, eqh, rest⟩
        · exact .inl lower
        · refine .inr ⟨eq, eqh, ?_⟩
          cases hn : needs[h]? with
          | none => simp [hn] at rest
          | some need =>
            simp only [hn, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at rest
            exact ⟨need, rfl, rest⟩
    let rank := fun m => ((ranks m).head?.map (·.1)).getD 0
    let help := fun m => ((ranks m).head?.map (·.2)).getD 0
    obtain ⟨s, hs, flat⟩ := settles rank (n := n) fun m hm => by
      obtain ⟨r, h, inner, r', h', inner', h1, h2, low | ⟨eq, _⟩⟩ := shape m hm _ (mine m)
      · simp only [rank, h1, h2]; exact Nat.le_of_lt low
      · simp only [rank, h1, h2]; exact Nat.le_of_eq eq
    have stuck : ∀ m, s ≤ m → ∀ a, (a, place m) ∈ moves m → help (m + 1) = help m ∧
        ∃ need, needs[help m]? = some need ∧ need.takes (own m) a (place m) = false ∧
          (need.ready (own m) (moves m) = true ∨
            need.lasts = true ∧ (ranks m).tail.isEmpty = false ∧
            ((ranks (m + 1)).tail.isEmpty = true ∨
              Temporal.descends needs (own m) (moves m) a (place m) (ranks m).tail
                (ranks (m + 1)).tail = true)) := by
      intro m hm a ha
      obtain ⟨r, h, inner, r', h', inner', h1, h2, low | ⟨_, eqh, rest⟩⟩ :=
        shape m (Nat.le_trans hs hm) a ha
      · have a := flat m hm
        have b := flat (m + 1) (Nat.le_succ_of_le hm)
        simp only [rank, h1, h2, List.head?_cons, Option.map_some, Option.getD_some] at a b
        omega
      · simp only [help, h1, h2, List.head?_cons, Option.map_some, Option.getD_some, List.tail_cons]
        exact ⟨eqh, rest⟩
    have helper : ∀ d, help (s + d) = help s := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih => exact (stuck (s + d) (Nat.le_add_right s d) _ (mine _)).1.trans ih
    obtain ⟨_, need, found, _⟩ := stuck s (Nat.le_refl s) _ (mine s)
    have held := holds need (List.mem_of_getElem? found)
    have stuck : ∀ m, s ≤ m → ∀ a, (a, place m) ∈ moves m → need.takes (own m) a (place m) = false ∧
        (need.ready (own m) (moves m) = true ∨ need.lasts = true ∧ (ranks m).tail.isEmpty = false ∧
          ((ranks (m + 1)).tail.isEmpty = true ∨
            Temporal.descends needs (own m) (moves m) a (place m) (ranks m).tail
              (ranks (m + 1)).tail = true)) := by
      intro m hm a ha
      obtain ⟨_, need', found', rest⟩ := stuck m hm a ha
      have := helper (m - s)
      rw [Nat.add_sub_cancel' hm] at this
      rw [this, found] at found'
      cases found'
      exact rest
    have never : ∀ m, s ≤ m → ∀ a, (a, place m) ∈ moves m → need.takes (own m) a (place m) ≠ true :=
      fun m hm a ha => Bool.eq_false_iff.mp (stuck m hm a ha).1
    cases need with
    | again group =>
      obtain ⟨m, hm, member⟩ := held s
      exact never m hm _ (mine m) member
    | weak group =>
      have watched : ∀ a, group a = true → needs.any (·.watches a) = true := fun a ha =>
        List.any_eq_true.mpr ⟨_, List.mem_of_getElem? found, ha⟩
      obtain ⟨m, hm, a, ha, took⟩ := moved watched (held s fun m hm => can watched (by
        simpa [Need.lasts, Need.ready] using (stuck m hm _ (mine m)).2))
      exact never m hm a ha took
    | strong group =>
      have watched : ∀ a, group a = true → needs.any (·.watches a) = true := fun a ha =>
        List.any_eq_true.mpr ⟨_, List.mem_of_getElem? found, ha⟩
      by_cases often : ∀ k, ∃ m, k ≤ m ∧ Need.ready (own m) (moves m) (.strong group) = true
      · obtain ⟨m, hm, a, ha, took⟩ := moved watched (held (fun k => by
          obtain ⟨m, hm, on⟩ := often k; exact ⟨m, hm, can watched on⟩) s)
        exact never m hm a ha took
      · obtain ⟨k, off⟩ := Classical.not_forall.mp often
        refine ih (fun m => (ranks m).tail) (max s k) (fun m hm => ?_) (fun m hm a ha => ?_)
        · have := short m (by omega)
          simp only [List.length_tail]; omega
        · rcases (stuck m (by omega) a ha).2 with on | ⟨_, _, empty | down⟩
          · exact absurd ⟨m, by omega, on⟩ off
          · rcases (stuck (m + 1) (by omega) _ (mine _)).2 with on | ⟨_, full, _⟩
            · exact absurd ⟨m + 1, by omega, on⟩ off
            · rw [empty] at full; cases full
          · exact down

protected def differ {σ β : Type} [DecidableEq σ] : Option (σ × β) → Option (σ × β) → Bool
  | some e, some e' => !decide (e.1 = e'.1)
  | _, _ => false

protected def apart {σ β : Type} [DecidableEq σ] (t : Table (σ × β)) (is js : List Nat) : Bool :=
  is.all fun i => js.all fun j => Nat.beq i j || Temporal.differ (t.find i) (t.find j)

protected def watched {α : Type} (needs : List (Need α)) (moves : List (α × Nat)) : List Nat :=
  (moves.filter fun m => needs.any (·.watches m.1)).map (·.2)

protected def away (own : Nat) (ks : List Nat) : List Nat :=
  own :: ks.filter (!Nat.beq · own)

protected def checked {σ α : Type} [DecidableEq σ] (init : σ) (step : σ → α → σ)
    (p q : σ → Prop) [DecidablePred p] [DecidablePred q] (needs : List (Need α)) (actions : List α)
    (t : Table (Temporal.Ranked σ)) : Bool :=
  (match t.find 0 with
    | none => false
    | some e => decide (e.1 = init)) &&
  t.every fun e =>
    (Nat.ble e.2.1.length (needs.length + 1) && Nat.beq actions.length e.2.2.2.length) &&
    (((Temporal.watched needs (actions.zip e.2.2.2)).isEmpty ||
      ((t.find e.2.2.1).any (fun e' => decide (e'.1 = e.1)) &&
        Temporal.apart t
          (Temporal.away e.2.2.1 (Temporal.watched needs (actions.zip e.2.2.2)))
          (Temporal.away e.2.2.1 e.2.2.2))) &&
    ((decide (q e.1) || (!e.2.1.isEmpty || !decide (p e.1))) &&
    (actions.zip e.2.2.2).all fun m =>
      match t.find m.2 with
      | none => false
      | some e' => decide (step e.1 m.1 = e'.1) &&
        (decide (q e.1) || (e.2.1.isEmpty || (decide (q e'.1) ||
          Temporal.descends needs e.2.2.1 (actions.zip e.2.2.2) m.1 m.2 e.2.1 e'.2.1)))))

theorem apart_spec {σ β : Type} [DecidableEq σ] {t : Table (σ × β)} {is js : List Nat}
    (h : Temporal.apart t is js = true) {i j : Nat} {a b : σ × β} (hi : i ∈ is) (hj : j ∈ js)
    (ha : t.find i = some a) (hb : t.find j = some b) (same : a.1 = b.1) : i = j := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj
  simpa [ha, hb, Temporal.differ, same] using this

theorem mem_away {own k : Nat} {ks : List Nat} (h : k ∈ ks) : k ∈ Temporal.away own ks := by
  by_cases here : k = own
  · exact here ▸ .head _
  · exact .tail _ (List.mem_filter.mpr ⟨h, (Bool.not_eq_true' _).mpr
      (Bool.eq_false_iff.mpr fun h => here (Nat.eq_of_beq_eq_true h))⟩)

theorem zip_covers {α : Type} : ∀ {as : List α} {ks : List Nat}, as.length = ks.length →
    ∀ a ∈ as, ∃ k, (a, k) ∈ as.zip ks
  | [], _, _, _, ha => by simp at ha
  | _ :: _, [], h, _, _ => by simp at h
  | b :: as, j :: ks, h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨j, by simp⟩
    · obtain ⟨k, hk⟩ := zip_covers (Nat.succ.inj h) a ha
      exact ⟨k, by simp [hk]⟩

theorem leadsTo_of_checked {σ α : Type} [DecidableEq σ] {init : σ}
    {step : σ → α → σ}
    {p q : σ → Prop} [DecidablePred p] [DecidablePred q] {assumed : (Nat → α) → Prop}
    (needs : List (Need α))
    (fairness : ∀ run, assumed run → ∀ need ∈ needs, need.holds init step run)
    (possible : ∃ run, assumed run) (actions : List α) (complete : ∀ b, b ∈ actions)
    (t : Table (Temporal.Ranked σ))
    (h : Temporal.checked init step p q needs actions t = true) :
    leadsTo init step assumed p q := by
  simp only [Temporal.checked, Bool.and_eq_true] at h
  obtain ⟨first, all⟩ := h
  let Entry := { e : Temporal.Ranked σ // ∃ i, t.find i = some e }
  have row : ∀ e : Entry, _ := fun e => Table.every_find all e.2.choose_spec
  simp only [Bool.and_eq_true] at row
  have leads : ∀ (e : Entry) (a : α) (k : Nat), (a, k) ∈ actions.zip e.1.2.2.2 →
      ∃ e' : Entry, t.find k = some e'.1 ∧ step e.1.1 a = e'.1.1 ∧
        (q e.1.1 ∨ e.1.2.1 = [] ∨ q e'.1.1 ∨ Temporal.descends needs e.1.2.2.1
          (actions.zip e.1.2.2.2) a k e.1.2.1 e'.1.2.1 = true) := by
    intro e a k hk
    have here := List.all_eq_true.mp (row e).2.2.2 _ hk
    cases he : t.find k with
    | none => simp [he] at here
    | some e' =>
      simp only [he, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.isEmpty_iff] at here
      exact ⟨⟨e', k, he⟩, rfl, here⟩
  have covered : ∀ (e : Entry) (a : α), ∃ k, (a, k) ∈ actions.zip e.1.2.2.2 := fun e a =>
    zip_covers (Nat.eq_of_beq_eq_true (row e).1.2) a (complete a)
  have next : ∀ (e : Entry) (a : α), ∃ (k : Nat) (e' : Entry),
      (a, k) ∈ actions.zip e.1.2.2.2 ∧ t.find k = some e'.1 ∧ step e.1.1 a = e'.1.1 := by
    intro e a
    obtain ⟨k, hk⟩ := covered e a
    obtain ⟨e', he', hits, _⟩ := leads e a k hk
    exact ⟨k, e', hk, he', hits⟩
  let place := fun e a => (next e a).choose
  let goes := fun e a => (next e a).choose_spec.choose
  have went : ∀ e a, _ := fun e a => (next e a).choose_spec.choose_spec
  have start : ∃ e : Entry, e.1.1 = init := by
    cases h0 : t.find 0 with
    | none => simp [h0] at first
    | some e => exact ⟨⟨e, 0, h0⟩, by simpa [h0] using first⟩
  obtain ⟨e0, h0⟩ := start
  refine ⟨possible, fun run hr n hp => Classical.byContradiction fun none => ?_⟩
  let entry : Nat → Entry := fun m => Nat.rec e0 (fun m e => goes e (run m)) m
  have at' : ∀ m, states init step run m = (entry m).1.1 := by
    intro m
    induction m with
    | zero => exact h0.symm
    | succ m ih =>
      show step (states init step run m) (run m) = _
      rw [ih]; exact (went (entry m) (run m)).2.2
  have noq : ∀ m, n ≤ m → ¬ q (entry m).1.1 := fun m hm hq => none ⟨m, hm, at' m ▸ hq⟩
  have down : ∀ m, n ≤ m → (entry m).1.2.1 ≠ [] →
      ∀ a, (a, place (entry m) (run m)) ∈ actions.zip (entry m).1.2.2.2 →
        Temporal.descends needs (entry m).1.2.2.1 (actions.zip (entry m).1.2.2.2) a
          (place (entry m) (run m)) (entry m).1.2.1 (entry (m + 1)).1.2.1 = true := by
    intro m hm waits a ha
    obtain ⟨e', he', _, rest⟩ := leads _ _ _ ha
    have same : e'.1 = (entry (m + 1)).1 :=
      Option.some.inj (he'.symm.trans (went (entry m) (run m)).2.1)
    rw [same] at rest
    exact ((rest.resolve_left (noq m hm)).resolve_left waits).resolve_left
      (noq (m + 1) (Nat.le_succ_of_le hm))
  have waits : ∀ d, (entry (n + d)).1.2.1 ≠ [] := by
    intro d
    induction d with
    | zero =>
      intro none
      have empty : (entry n).1.2.1 = [] := none
      have here := (row (entry n)).2.2.1
      simp only [noq n (Nat.le_refl n), decide_false, Bool.false_or, empty, List.isEmpty_nil,
        Bool.not_true, Bool.not_eq_true', decide_eq_false_iff_not] at here
      exact here (at' n ▸ hp)
    | succ d ih =>
      intro empty
      have := down (n + d) (Nat.le_add_right n d) ih _ (went _ _).1
      rw [show n + d + 1 = n + (d + 1) from rfl, empty] at this
      cases h : (entry (n + d)).1.2.1 <;> simp [h, Temporal.descends] at this
  have only : ∀ m a k, needs.any (·.watches a) = true →
      (a, k) ∈ actions.zip (entry m).1.2.2.2 →
      (∃ e, t.find (entry m).1.2.2.1 = some e ∧ e.1 = (entry m).1.1) ∧
        ∀ j ∈ Temporal.away (entry m).1.2.2.1 (entry m).1.2.2.2, ∀ e e',
          t.find k = some e → t.find j = some e' → e.1 = e'.1 → k = j := by
    intro m a k watched hk
    have member : k ∈ Temporal.watched needs (actions.zip (entry m).1.2.2.2) :=
      List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hk, watched⟩, rfl⟩
    have here := (row (entry m)).2.1
    rw [List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem member), Bool.false_or,
      Bool.and_eq_true] at here
    exact ⟨by simpa [Option.any_eq_true] using here.1, fun j hj e e' he he' same =>
      apart_spec here.2 (mem_away member) hj he he' same⟩
  refine descends_ends (fairness run hr) (moves := fun m => actions.zip (entry m).1.2.2.2)
    (own := fun m => (entry m).1.2.2.1) (place := fun m => place (entry m) (run m))
    (fun m => (went (entry m) (run m)).1)
    (fun m a k watched hk => ?_) (fun m a k watched hk hits => ?_)
    (fun m a => covered (entry m) a) (needs.length + 1)
    (fun m => (entry m).1.2.1) n (fun m _ => Nat.le_of_ble_eq_true (row (entry m)).1.1)
    (fun m hm => down m hm (by have := waits (m - n); rwa [Nat.add_sub_cancel' hm] at this))
  · obtain ⟨e, he, hits, _⟩ := leads _ _ _ hk
    obtain ⟨⟨home, hh, same⟩, far⟩ := only m a k watched hk
    rw [at' m, hits]
    constructor
    · intro own
      rw [own, hh] at he
      rw [← Option.some.inj he, same]
    · intro stay
      exact far _ (.head _) _ _ he hh (stay.trans same.symm)
  · obtain ⟨e, he, hits', _⟩ := leads _ _ _ hk
    rw [at' m, hits', at' (m + 1)] at hits
    exact (only m a k watched hk).2 _ (mem_away (List.of_mem_zip (went (entry m) (run m)).1).2) _ _
      he (went (entry m) (run m)).2.1 hits

def Need.possible {α : Type} (actions : List α) : Need α → Bool
  | .again group => actions.any group
  | _ => true

theorem needs_possible {σ α : Type} (init : σ) (step : σ → α → σ)
    (needs : List (Need α)) (actions : List α)
    (any : (!actions.isEmpty && needs.all (·.possible actions)) = true) :
    ∃ run, ∀ need ∈ needs, need.holds init step run := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at any
  have : Nonempty α := ⟨actions.head any.1⟩
  let on : Need α → σ → Prop
    | .again _, _ => True
    | .weak group, s | .strong group, s => enabled step (fun a => group a = true) s
  let served : Need α → σ → α → Prop
    | .again group, _, a => group a = true
    | .weak group, s, a | .strong group, s, a => group a = true ∧ step s a ≠ s
  obtain ⟨run, fair⟩ := served_possible init step
    (fun i s => ∃ need, needs[i]? = some need ∧ on need s)
    (fun i s a => ∃ need, needs[i]? = some need ∧ served need s a) (by
      intro i s ⟨need, found, want⟩
      cases need with
      | again group =>
        obtain ⟨a, _, ha⟩ := List.any_eq_true.mp
          (List.all_eq_true.mp any.2 _ (List.mem_of_getElem? found))
        exact ⟨a, _, found, ha⟩
      | weak group | strong group =>
        obtain ⟨a, ha⟩ := want
        exact ⟨a, _, found, ha⟩)
  refine ⟨run, fun need member => ?_⟩
  obtain ⟨i, found⟩ := List.getElem?_of_mem member
  have fair : (∀ n, ∃ m, n ≤ m ∧ on need (states init step run m)) →
      ∀ n, ∃ m, n ≤ m ∧ served need (states init step run m) (run m) := by
    intro often n
    obtain ⟨m, hm, need', found', h⟩ := fair i (fun n => by
      obtain ⟨m, hm, h⟩ := often n
      exact ⟨m, hm, need, found, h⟩) n
    cases found.symm.trans found'
    exact ⟨m, hm, h⟩
  have moved : ∀ {group : α → Bool}, (need = .weak group ∨ need = .strong group) →
      Temporal.strong init step (fun a => group a = true) run := by
    intro group kind often n
    rcases kind with rfl | rfl <;>
    · obtain ⟨m, hm, member, moves⟩ := fair often n
      exact ⟨m, hm, moves, run m, member, rfl⟩
  cases need with
  | again group => exact fair fun n => ⟨n, Nat.le_refl n, trivial⟩
  | weak group => exact weak_of_strong (moved (.inl rfl))
  | strong group => exact moved (.inr rfl)

theorem holds_again {σ α : Type} {init : σ} {step : σ → α → σ} {run : Nat → α}
    {action : α} [DecidableEq α] :
    (Need.again fun a => decide (a = action)).holds init step run ↔ fair action run := by
  simp only [Need.holds, decide_eq_true_eq, fair]

theorem holds_weak {σ α : Type} {init : σ} {step : σ → α → σ} {run : Nat → α}
    {group : α → Prop} [DecidablePred group] :
    (Need.weak fun a => decide (group a)).holds init step run ↔ weak init step group run := by
  simp only [Need.holds, decide_eq_true_eq]

theorem holds_strong {σ α : Type} {init : σ} {step : σ → α → σ} {run : Nat → α}
    {group : α → Prop} [DecidablePred group] :
    (Need.strong fun a => decide (group a)).holds init step run ↔ strong init step group run := by
  simp only [Need.holds, decide_eq_true_eq]

end Temporal
