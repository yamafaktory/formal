namespace LamportMutex.BoundedProof

def na : List Message → List Message
  | [] => []
  | .ack :: t => na t
  | .req c :: t => .req c :: na t
  | .rel :: t => .rel :: na t

def ac : List Message → Nat
  | [] => 0
  | .ack :: t => ac t + 1
  | .req _ :: t => ac t
  | .rel :: t => ac t

def aft (r : Nat) : List Message → Prop
  | [] => True
  | .ack :: t => (∀ c, .req c ∈ t → r < c) ∧ aft r t
  | .req _ :: t => aft r t
  | .rel :: t => aft r t

theorem na_app (l m : List Message) : na (l ++ m) = na l ++ na m := by
  induction l with
  | nil => rfl
  | cons x t ih => cases x <;> simp [na, ih]

theorem ac_app (l m : List Message) : ac (l ++ m) = ac l + ac m := by
  induction l with
  | nil => simp [ac]
  | cons x t ih => cases x <;> simp [ac, ih] <;> omega

theorem len_eq (l : List Message) : l.length = (na l).length + ac l := by
  induction l with
  | nil => rfl
  | cons x t ih => cases x <;> simp [na, ac, ih] <;> omega

theorem aft_ack (r : Nat) (l : List Message) (h : aft r l) : aft r (l ++ [.ack]) := by
  induction l with
  | nil => simp [aft]
  | cons x t ih => cases x <;> simp_all [aft]

theorem aft_rel (r : Nat) (l : List Message) (h : aft r l) : aft r (l ++ [.rel]) := by
  induction l with
  | nil => simp [aft]
  | cons x t ih => cases x <;> simp_all [aft]

theorem aft_req (r c : Nat) (l : List Message) (h : aft r l) (hc : 0 < ac l → r < c) :
    aft r (l ++ [.req c]) := by
  induction l with
  | nil => simp [aft]
  | cons x t ih =>
    cases x with
    | ack =>
      have hrc : r < c := hc (by simp [ac])
      simp only [List.cons_append, aft] at h ⊢
      refine ⟨?_, ih h.2 (fun _ => hrc)⟩
      intro d hd
      simp only [List.mem_append, List.mem_singleton, Message.req.injEq] at hd
      rcases hd with hd | hd
      · exact h.1 d hd
      · omega
    | req d => exact ih h hc
    | rel => exact ih h hc

theorem aft_zero (r : Nat) (l : List Message) (h : ac l = 0) : aft r l := by
  induction l with
  | nil => trivial
  | cons x t ih => cases x <;> simp_all [aft, ac]

/-- `p` asks `q`: r = req p p, v = req q p, a = ack p q, L = network p q, M = network q p. -/
structure PI (r v : Nat) (a : Bool) (L M : List Message) (k : Nat) : Prop where
  phase :
    (r = 0 ∧ a = false ∧ ac M = 0 ∧ (na L = [] ∨ na L = [.rel])) ∨
    (0 < r ∧ a = false ∧ ac M = 0 ∧ (na L = [.req r] ∨ na L = [.rel, .req r])) ∨
    (0 < r ∧ a = false ∧ ac M = 1 ∧ na L = [] ∧ v = r) ∨
    (0 < r ∧ a = true ∧ ac M = 0 ∧ na L = [] ∧ v = r)
  K : (a = true ∨ 0 < ac M) → r < k
  F : a = true → ∀ c, .req c ∈ M → r < c
  G : aft r M

theorem PI.request {v a L M k c} (h : PI 0 v a L M k) (hc : 0 < c) :
    PI c v false (L ++ [.req c]) M k := by
  have hM : ac M = 0 := by have := h.phase; grind
  refine ⟨?_, by simp [hM], by simp, aft_zero _ _ hM⟩
  have := h.phase
  simp only [na_app, na]
  grind

theorem PI.peerRequest {r v a L M k} (h : PI r v a L M k) :
    PI r v a L (M ++ [.req k]) k := by
  have hac : ac (M ++ [.req k]) = ac M := by simp [ac_app, ac]
  refine ⟨by rw [hac]; exact h.phase, by rw [hac]; exact h.K, ?_,
    aft_req _ _ _ h.G (fun hh => h.K (.inr hh))⟩
  intro ha c hc
  simp only [List.mem_append, List.mem_singleton, Message.req.injEq] at hc
  rcases hc with hc | hc
  · exact h.F ha c hc
  · rw [hc]; exact h.K (.inl ha)

theorem PI.leave {r v L M k} (h : PI r v true L M k) :
    PI 0 v false (L ++ [.rel]) M k := by
  have hM : ac M = 0 := by have := h.phase; grind
  refine ⟨?_, by simp [hM], by simp, aft_zero _ _ hM⟩
  have := h.phase
  simp only [na_app, na]
  grind

theorem PI.peerLeave {r v a L M k} (h : PI r v a L M k) : PI r v a L (M ++ [.rel]) k := by
  have hac : ac (M ++ [.rel]) = ac M := by simp [ac_app, ac]
  exact ⟨by rw [hac]; exact h.phase, by rw [hac]; exact h.K,
    fun ha c hc => h.F ha c (by simpa using hc), aft_rel _ _ h.G⟩

theorem PI.recvReq {r v a L M k c} (h : PI r v a (.req c :: L) M k) :
    PI r c a L (M ++ [.ack]) (if k < c then c + 1 else k + 1) := by
  have hp := h.phase
  simp only [na] at hp
  have hac : ac (M ++ [.ack]) = ac M + 1 := by simp [ac_app, ac]
  have hrc : c = r := by grind
  refine ⟨?_, ?_, fun ha d hd => h.F ha d (by simpa using hd), aft_ack _ _ h.G⟩
  · rw [hac]; grind
  · intro _; split <;> omega

theorem PI.peerRecvReq {r v a L M k c} (h : PI r v a L (.req c :: M) k) :
    PI r v a (L ++ [.ack]) M k := by
  refine ⟨?_, h.K, fun ha d hd => h.F ha d (List.mem_cons_of_mem _ hd), h.G⟩
  have := h.phase
  simpa [na_app, na, ac] using this

theorem PI.recvAck {r v a L M k} (h : PI r v a L (.ack :: M) k) : PI r v true L M k := by
  have hp := h.phase
  simp only [ac] at hp
  refine ⟨by grind, fun _ => h.K (.inr (by simp [ac])), fun _ => h.G.1, h.G.2⟩

theorem PI.peerRecvAck {r v a L M k} (h : PI r v a (.ack :: L) M k) : PI r v a L M k :=
  ⟨h.phase, h.K, h.F, h.G⟩

theorem PI.recvRel {r v a L M k} (h : PI r v a (.rel :: L) M k) : PI r 0 a L M k := by
  have hp := h.phase
  simp only [na] at hp
  exact ⟨by grind, h.K, h.F, h.G⟩

theorem PI.peerRecvRel {r v a L M k} (h : PI r v a L (.rel :: M) k) : PI r v a L M k :=
  ⟨h.phase, h.K, fun ha d hd => h.F ha d (List.mem_cons_of_mem _ hd), h.G⟩

theorem PI.mono {r v a L M k k'} (h : PI r v a L M k) (hk : k ≤ k') : PI r v a L M k' :=
  ⟨h.phase, fun hh => Nat.lt_of_lt_of_le (h.K hh) hk, h.F, h.G⟩

structure Good (s : State) : Prop where
  clk : ∀ p, 0 < s.clock p
  out : ∀ p q, (p = q ∨ ¬ p < s.n ∨ ¬ q < s.n) → s.network p q = []
  cn : ∀ p, s.crit p = true → p < s.n
  pi : ∀ p q, p ≠ q → p < s.n → q < s.n →
    PI (s.req p p) (s.req q p) (s.ack p q) (s.network p q) (s.network q p) (s.clock q)
  cr : ∀ p q, p ≠ q → p < s.n → q < s.n → s.crit p = true →
    s.ack p q = true ∧
      (s.req p q = 0 ∨ s.req p p < s.req p q ∨ (s.req p p = s.req p q ∧ p < q))

theorem good_ite (c : Prop) {_ : Decidable c} (s t : State) (h : Good s) (ht : c → Good t) :
    Good (if c then t else s) := by
  by_cases hc : c
  · rw [if_pos hc]; exact ht hc
  · rw [if_neg hc]; exact h

theorem good_request (s : State) (p : Proc) (h : Good s) : Good (step s (.request p)) := by
  simp only [step, index]
  refine good_ite _ _ _ h fun hg => ?_
  obtain ⟨hp, hr⟩ := hg
  refine ⟨h.clk, ?_, h.cn, ?_, ?_⟩
  · intro x y hxy
    have := h.out x y hxy
    simp only [broadcast, index]
    grind
  · intro x y hxy hx hy
    have hi := h.pi x y hxy hx hy
    dsimp only at hx hy
    by_cases hxp : x = p
    · subst hxp
      rw [hr] at hi
      have := hi.request (h.clk x)
      simpa [broadcast, index, hxy, Ne.symm hxy, hy] using this
    · by_cases hyp : y = p
      · subst hyp
        have := hi.peerRequest
        simpa [broadcast, index, hxy, Ne.symm hxy, hx] using this
      · simpa [broadcast, index, hxp, hyp] using hi
  · intro x y hxy hx hy hc
    have hi := (h.pi x y hxy hx hy).phase
    have := h.cr x y hxy hx hy hc
    dsimp only at hx hy ⊢
    grind

theorem good_enter (s : State) (p : Proc) (h : Good s) : Good (step s (.enter p)) := by
  simp only [step, index]
  refine good_ite _ _ _ h fun hg => ?_
  obtain ⟨hp, ha, hb⟩ := hg
  refine ⟨h.clk, h.out, ?_, h.pi, ?_⟩
  · intro x hx
    have := h.cn x
    dsimp only at hx ⊢
    grind
  · intro x y hxy hx hy hc
    have := h.cr x y hxy hx hy
    dsimp only at hx hy hc ⊢
    by_cases hxp : x = p
    · subst hxp
      exact ⟨ha y hy, hb y hy (Ne.symm hxy)⟩
    · simp only [hxp, if_false] at hc
      exact this hc

theorem good_leave (s : State) (p : Proc) (h : Good s) : Good (step s (.leave p)) := by
  simp only [step, index]
  refine good_ite _ _ _ h fun hg => ?_
  have hp := h.cn p hg
  refine ⟨h.clk, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have := h.out x y hxy
    simp only [broadcast, index]
    grind
  · intro x hx
    have := h.cn x
    dsimp only at hx ⊢
    grind
  · intro x y hxy hx hy
    have hi := h.pi x y hxy hx hy
    dsimp only at hx hy
    by_cases hxp : x = p
    · subst hxp
      rw [(h.cr x y hxy hx hy hg).1] at hi
      have := hi.leave
      simpa [broadcast, index, hxy, Ne.symm hxy, hy] using this
    · by_cases hyp : y = p
      · subst hyp
        have := hi.peerLeave
        simpa [broadcast, index, hxy, Ne.symm hxy, hx] using this
      · simpa [broadcast, index, hxp, hyp] using hi
  · intro x y hxy hx hy hc
    have := h.cr x y hxy hx hy
    dsimp only at hx hy hc ⊢
    grind

theorem good_recvReq (s : State) (p q : Proc) (h : Good s) :
    Good (step s (.receiveRequest p q)) := by
  simp only [step, index]
  refine good_ite _ _ _ h fun hg => ?_
  obtain ⟨hp, hq, hpq⟩ := hg
  split
  case h_2 => exact h
  case h_1 c rest hnet =>
  refine ⟨?_, ?_, h.cn, ?_, ?_⟩
  · intro x
    have := h.clk x
    dsimp only
    grind
  · intro x y hxy
    have := h.out x y hxy
    dsimp only at hxy ⊢
    grind
  · intro x y hxy hx hy
    have hi := h.pi x y hxy hx hy
    dsimp only at hx hy
    by_cases h1 : x = p ∧ y = q
    · obtain ⟨rfl, rfl⟩ := h1
      rw [hnet] at hi
      have := hi.peerRecvReq
      simpa [hxy, Ne.symm hxy] using this
    · by_cases h2 : x = q ∧ y = p
      · obtain ⟨rfl, rfl⟩ := h2
        rw [hnet] at hi
        have := hi.recvReq
        simpa [hxy, Ne.symm hxy] using this
      · have hm := hi.mono (k' := if y = p then (if s.clock p < c then c + 1 else s.clock p + 1)
            else s.clock y) (by grind)
        have e1 : ¬ (x = q ∧ y = p) := h2
        have e2 : ¬ (y = q ∧ x = p) := fun e => h1 ⟨e.2, e.1⟩
        have e3 : ¬ (y = p ∧ x = q) := fun e => h2 ⟨e.2, e.1⟩
        have e4 : ¬ (x = p ∧ x = q) := fun e => hpq (e.1.symm.trans e.2)
        simp only [h1, e1, e2, e3, e4, if_false]
        exact hm
  · intro x y hxy hx hy hc
    have := h.cr x y hxy hx hy hc
    have hF := (h.pi x y hxy hx hy).F this.1
    dsimp only at hx hy ⊢
    by_cases h1 : x = p ∧ y = q
    · obtain ⟨rfl, rfl⟩ := h1
      have := hF c (by rw [hnet]; simp)
      grind
    · grind

theorem good_recvAck (s : State) (p q : Proc) (h : Good s) :
    Good (step s (.receiveAck p q)) := by
  simp only [step, index]
  refine good_ite _ _ _ h fun hg => ?_
  obtain ⟨hp, hq, hpq⟩ := hg
  split
  case h_2 => exact h
  case h_1 rest hnet =>
  refine ⟨h.clk, ?_, h.cn, ?_, ?_⟩
  · intro x y hxy
    have := h.out x y hxy
    dsimp only at hxy ⊢
    grind
  · intro x y hxy hx hy
    have hi := h.pi x y hxy hx hy
    dsimp only at hx hy
    by_cases h1 : x = p ∧ y = q
    · obtain ⟨rfl, rfl⟩ := h1
      rw [hnet] at hi
      have := hi.recvAck
      simpa [hxy, Ne.symm hxy] using this
    · by_cases h2 : x = q ∧ y = p
      · obtain ⟨rfl, rfl⟩ := h2
        rw [hnet] at hi
        have := hi.peerRecvAck
        simpa [hxy, Ne.symm hxy] using this
      · have e3 : ¬ (y = q ∧ x = p) := fun e => h1 ⟨e.2, e.1⟩
        simp only [h1, h2, e3, if_false]
        exact hi
  · intro x y hxy hx hy hc
    have := h.cr x y hxy hx hy hc
    dsimp only at hx hy ⊢
    grind

theorem good_recvRel (s : State) (p q : Proc) (h : Good s) :
    Good (step s (.receiveRelease p q)) := by
  simp only [step, index]
  refine good_ite _ _ _ h fun hg => ?_
  obtain ⟨hp, hq, hpq⟩ := hg
  split
  case h_2 => exact h
  case h_1 rest hnet =>
  refine ⟨h.clk, ?_, h.cn, ?_, ?_⟩
  · intro x y hxy
    have := h.out x y hxy
    dsimp only at hxy ⊢
    grind
  · intro x y hxy hx hy
    have hi := h.pi x y hxy hx hy
    dsimp only at hx hy
    by_cases h1 : x = p ∧ y = q
    · obtain ⟨rfl, rfl⟩ := h1
      rw [hnet] at hi
      have := hi.peerRecvRel
      simpa [hxy, Ne.symm hxy] using this
    · by_cases h2 : x = q ∧ y = p
      · obtain ⟨rfl, rfl⟩ := h2
        rw [hnet] at hi
        have := hi.recvRel
        simpa [hxy, Ne.symm hxy] using this
      · have e2 : ¬ (y = q ∧ x = p) := fun e => h1 ⟨e.2, e.1⟩
        have e3 : ¬ (y = p ∧ x = q) := fun e => h2 ⟨e.2, e.1⟩
        have e4 : ¬ (x = p ∧ x = q) := fun e => hpq (e.1.symm.trans e.2)
        simp only [h2, e2, e3, e4, if_false]
        exact hi
  · intro x y hxy hx hy hc
    have := h.cr x y hxy hx hy hc
    dsimp only at hx hy ⊢
    grind

theorem good_init (n : Nat) : Good { init with n := n } := by
  refine ⟨by simp [init], by simp [init], by simp [init], ?_, by simp [init]⟩
  intro x y _ _ _
  exact ⟨by simp [init, na, ac], by simp [init, ac], by simp [init], by simp [init, aft]⟩

theorem init_step (a : Action) : step init a = init ∨ ∃ n, step init a = { init with n := n } := by
  cases a with
  | start n => exact .inr ⟨n, by simp [step, init]⟩
  | _ => left; simp [step, init]

theorem good_step (s : State) (a : Action) (h : Good s) (hi : s.n = 0 → s = init) :
    Good (step s a) := by
  by_cases h0 : s.n = 0
  · rw [hi h0]
    rcases init_step a with e | ⟨n, e⟩
    · rw [e]; exact good_init 0
    · rw [e]; exact good_init n
  · cases a with
    | start n => simp only [step, h0, if_false]; exact h
    | request p => exact good_request s p h
    | enter p => exact good_enter s p h
    | leave p => exact good_leave s p h
    | receiveRequest p q => exact good_recvReq s p q h
    | receiveAck p q => exact good_recvAck s p q h
    | receiveRelease p q => exact good_recvRel s p q h

theorem n_step (s : State) (a : Action) (h0 : s.n ≠ 0) : (step s a).n = s.n := by
  cases a <;> simp only [step] <;> (repeat' split) <;> first | rfl | contradiction

theorem zero_step (s : State) (a : Action) (hi : s.n = 0 → s = init) :
    (step s a).n = 0 → step s a = init := by
  intro hz
  by_cases h0 : s.n = 0
  · rw [hi h0] at hz ⊢
    rcases init_step a with e | ⟨n, e⟩
    · exact e
    · rw [e] at hz ⊢
      dsimp only at hz
      subst hz
      rfl
  · rw [n_step s a h0] at hz
    exact absurd hz h0

theorem good_fold (actions : List Action) (s : State) (h : Good s) (hi : s.n = 0 → s = init) :
    Good (actions.foldl step s) := by
  induction actions generalizing s with
  | nil => exact h
  | cons a t ih => exact ih _ (good_step s a h hi) (zero_step s a hi)

theorem good_all (actions : List Action) : Good (actions.foldl step init) :=
  good_fold actions init (good_init 0) (fun _ => rfl)

theorem good_mutex (s : State) (h : Good s) (p q : Proc)
    (hp : s.crit p = true) (hq : s.crit q = true) : p = q := by
  by_cases hpq : p = q
  · exact hpq
  exfalso
  have np := h.cn p hp
  have nq := h.cn q hq
  have a := h.cr p q hpq np nq hp
  have b := h.cr q p (Ne.symm hpq) nq np hq
  have c := (h.pi p q hpq np nq).phase
  have d := (h.pi q p (Ne.symm hpq) nq np).phase
  rw [a.1] at c
  rw [b.1] at d
  simp at c d
  omega

theorem good_bound (s : State) (h : Good s) (p q : Proc) : (s.network p q).length ≤ 3 := by
  by_cases hx : p = q ∨ ¬ p < s.n ∨ ¬ q < s.n
  · rw [h.out p q hx]; simp
  · have hpq : p ≠ q := fun e => hx (.inl e)
    have np : p < s.n := Decidable.byContradiction fun e => hx (.inr (.inl e))
    have nq : q < s.n := Decidable.byContradiction fun e => hx (.inr (.inr e))
    have c := (h.pi p q hpq np nq).phase
    have d := (h.pi q p (Ne.symm hpq) nq np).phase
    have e : (na (s.network p q)).length ≤ 2 := by
      rcases c with ⟨_, _, _, c | c⟩ | ⟨_, _, _, c | c⟩ | ⟨_, _, _, c, _⟩ | ⟨_, _, _, c, _⟩ <;>
        rw [c] <;> simp
    rw [len_eq]
    omega

end LamportMutex.BoundedProof

theorem LamportMutex.bounded_network.always.holds : LamportMutex.bounded_network.always := fun actions =>
  LamportMutex.BoundedProof.good_bound _ (LamportMutex.BoundedProof.good_all actions)
