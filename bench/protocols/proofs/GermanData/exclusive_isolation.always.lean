structure GermanData.Inv (s : GermanData.State) : Prop where
  idle : s.started = false → s.curCmd = .empty ∧ ∀ i, s.chan1 i = .empty ∧ s.shrSet i = false
  cacheShr : ∀ i, s.cache i ≠ .invalid → s.shrSet i = true
  chanShr : ∀ i, s.chan2 i ≠ .empty → s.shrSet i = true
  ackShr : ∀ i, s.invAck i = true → s.shrSet i = true
  ackClean : ∀ i, s.invAck i = true → s.cache i = .invalid ∧ s.chan2 i = .empty
  pend : ∀ i, (s.chan2 i = .inv ∨ s.invAck i = true) →
    s.invSet i = false ∧ (s.curCmd = .reqE ∨ (s.curCmd = .reqS ∧ s.exGntd = true))
  invShr : ∀ i, s.curCmd ≠ .empty → s.invSet i = true → s.shrSet i = true
  uniq : s.exGntd = true → ∀ i j, s.shrSet i = true → s.shrSet j = true → i = j
  exclGntd : ∀ i, (s.cache i = .exclusive ∨ s.chan2 i = .gntE) → s.exGntd = true
  exclChan : ∀ i, s.cache i = .exclusive → s.chan2 i ≠ .gntS ∧ s.chan2 i ≠ .gntE
  owner : s.exGntd = true → ∀ i, s.shrSet i = true →
    s.cache i = .exclusive ∨ s.chan2 i = .gntE ∨ s.invAck i = true
  mem : s.exGntd = false → s.memData = s.auxData
  cacheD : ∀ i, s.cache i ≠ .invalid → s.cacheData i = s.auxData
  chanD : ∀ i, (s.chan2 i = .gntS ∨ s.chan2 i = .gntE) → s.chan2Data i = s.auxData
  ackD : ∀ i, s.invAck i = true → s.exGntd = true → s.chan3Data i = s.auxData

theorem GermanData.inv_start : ∀ s d, GermanData.Inv s → GermanData.Inv (GermanData.step s (.start d)) := by
  intro s d h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  simp only [GermanData.step]
  repeat' split
  all_goals first
    | exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    | (constructor <;> grind)

theorem GermanData.inv_store : ∀ s i d, GermanData.Inv s → GermanData.Inv (GermanData.step s (.store i d)) := by
  intro s i d h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  simp only [GermanData.step]
  repeat' split
  all_goals first
    | exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    | (constructor <;> grind)

theorem GermanData.inv_sendReqS : ∀ s i, GermanData.Inv s → GermanData.Inv (GermanData.step s (.sendReqS i)) := by
  intro s i h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  simp only [GermanData.step]
  repeat' split
  all_goals first
    | exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    | (constructor <;> grind)

theorem GermanData.inv_sendReqE : ∀ s i, GermanData.Inv s → GermanData.Inv (GermanData.step s (.sendReqE i)) := by
  intro s i h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  simp only [GermanData.step]
  repeat' split
  all_goals first
    | exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    | (constructor <;> grind)

theorem GermanData.inv_recvGnt : ∀ s i, GermanData.Inv s → GermanData.Inv (GermanData.step s (.recvGnt i)) := by
  intro s i h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  simp only [GermanData.step]
  repeat' split
  all_goals first
    | exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    | (constructor <;> grind)

theorem GermanData.inv_sendInvAck : ∀ s i, GermanData.Inv s → GermanData.Inv (GermanData.step s (.sendInvAck i)) := by
  intro s i h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  simp only [GermanData.step]
  repeat' split
  all_goals first
    | exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    | (constructor <;> grind)

theorem GermanData.inv_recvReq : ∀ s i, GermanData.Inv s → GermanData.Inv (GermanData.step s (.recvReq i)) := by
  intro s i h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  simp only [GermanData.step]
  repeat' split
  all_goals first
    | exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    | (constructor <;> grind)

theorem GermanData.inv_sendInv : ∀ s i, GermanData.Inv s → GermanData.Inv (GermanData.step s (.sendInv i)) := by
  intro s i h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  simp only [GermanData.step]
  repeat' split
  all_goals first
    | exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    | (constructor <;> grind)

theorem GermanData.inv_recvInvAck : ∀ s i, GermanData.Inv s → GermanData.Inv (GermanData.step s (.recvInvAck i)) := by
  intro s i h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  simp only [GermanData.step]
  repeat' split
  all_goals first
    | exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    | (constructor <;> grind)

theorem GermanData.inv_sendGnt : ∀ s i, GermanData.Inv s → GermanData.Inv (GermanData.step s (.sendGnt i)) := by
  intro s i h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  simp only [GermanData.step]
  split
  case isFalse => exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  case isTrue g =>
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  have noEx : ∀ j, s.cache j ≠ .exclusive ∧ s.chan2 j ≠ .gntE := by grind
  have noPend : ∀ j, s.chan2 j ≠ .inv ∧ s.invAck j = false := by grind
  have hm := h11 g4
  cases hc : s.curCmd with
  | empty => exact absurd hc g1
  | reqS =>
    clear h5 h10 h14 h7
    simp only [reduceCtorEq, decide_false, if_true]
    constructor <;> grind
  | reqE =>
    have hs := g5 hc
    have hi : ∀ j, s.cache j = .invalid ∧ s.chan2 j = .empty := by grind
    clear h5 h10 h14 h7
    simp only [reduceCtorEq, decide_true, if_false]
    constructor <;> grind

theorem GermanData.inv_run (actions : List GermanData.Action) :
    GermanData.Inv (GermanData.run actions) := by
  have hstep : ∀ s a, GermanData.Inv s → GermanData.Inv (GermanData.step s a) := by
    intro s a h
    cases a with
    | start d => exact GermanData.inv_start s d h
    | store i d => exact GermanData.inv_store s i d h
    | sendReqS i => exact GermanData.inv_sendReqS s i h
    | sendReqE i => exact GermanData.inv_sendReqE s i h
    | recvGnt i => exact GermanData.inv_recvGnt s i h
    | sendInvAck i => exact GermanData.inv_sendInvAck s i h
    | recvReq i => exact GermanData.inv_recvReq s i h
    | sendInv i => exact GermanData.inv_sendInv s i h
    | recvInvAck i => exact GermanData.inv_recvInvAck s i h
    | sendGnt i => exact GermanData.inv_sendGnt s i h
  have hfold : ∀ (l : List GermanData.Action) s, GermanData.Inv s →
      GermanData.Inv (l.foldl GermanData.step s) := by
    intro l
    induction l with
    | nil => intro s h; exact h
    | cons a l ih => intro s h; exact ih _ (hstep s a h)
  refine hfold actions GermanData.init ?_
  constructor <;> simp [GermanData.init]

theorem GermanData.exclusive_isolation.always.holds : GermanData.exclusive_isolation.always := by
  intro actions
  have h := GermanData.inv_run actions
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  intro i hi
  have he := h8 i (.inl hi)
  have hs := h1 i (by simp [hi])
  exact ⟨he, fun j hj => by grind⟩
