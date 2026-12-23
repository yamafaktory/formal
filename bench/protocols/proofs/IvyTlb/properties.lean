/-!
# Safety and liveness of the TLB shootdown

One inductive invariant, `Inv`, gives both properties.

* `no_error`: a pmap lock has one holder, an action lock is held by its responder or by the one
  initiator that targets it, and a processor with a stale TLB has been told so (`notified`) and
  refreshes before it reaches `mainCheck` again.
* `non_starvation`: each step of a processor lowers `rank` until it makes progress, so one that
  never does comes to rest where it is `Blocked`. The holder of a pmap lock cannot rest
  (`lock_free`), hence every lock is free again and again, and fairness moves the processor on.

Keep both theorems in this file. The spec decides `cpu ∈ s.todo p`, which rests on `Nat.land`, and
con-ron, the second checker of formal, declines `Nat.land` unless the theorems it is given together
also rest on `Nat.mul`. The liveness proof does, the safety proof alone does not.
-/

namespace IvyTlb

/-! ## Locations -/

/-- The processor holds the lock of the pmap it writes. -/
def holdsP : Location → Bool
  | .initiatorForSend | .initiatorCheckCpuPmap | .initiatorLockAction
  | .initiatorSetActionNeeded | .initiatorUnlockAction | .initiatorInterrupt
  | .initiatorWaitForQuiescence | .initiatorUpdateEntry | .initiatorMaybeRefreshOwnTlb
  | .initiatorUnlockPmap => true
  | .boot | .mainCheck | .mainChoose | .mainHandleInterrupt | .initiatorDeactivate
  | .initiatorLockPmap | .initiatorReactivate | .responderCheck | .responderDeactivate
  | .responderLockAction | .responderRefreshTlb | .responderClearActionNeeded
  | .responderUnlockAction | .responderReactivate => false

/-- The initiator is in the loop that notifies the other processors. -/
def sending : Location → Bool
  | .initiatorForSend | .initiatorCheckCpuPmap | .initiatorLockAction
  | .initiatorSetActionNeeded | .initiatorUnlockAction | .initiatorInterrupt => true
  | .boot | .mainCheck | .mainChoose | .mainHandleInterrupt | .initiatorDeactivate
  | .initiatorLockPmap | .initiatorWaitForQuiescence | .initiatorUpdateEntry
  | .initiatorMaybeRefreshOwnTlb | .initiatorUnlockPmap | .initiatorReactivate | .responderCheck
  | .responderDeactivate | .responderLockAction | .responderRefreshTlb
  | .responderClearActionNeeded | .responderUnlockAction | .responderReactivate => false

/-- The initiator is past that loop and still holds the pmap lock. -/
def late : Location → Bool
  | .initiatorWaitForQuiescence | .initiatorUpdateEntry | .initiatorMaybeRefreshOwnTlb
  | .initiatorUnlockPmap => true
  | .boot | .mainCheck | .mainChoose | .mainHandleInterrupt | .initiatorDeactivate
  | .initiatorLockPmap | .initiatorForSend | .initiatorCheckCpuPmap | .initiatorLockAction
  | .initiatorSetActionNeeded | .initiatorUnlockAction | .initiatorInterrupt
  | .initiatorReactivate | .responderCheck | .responderDeactivate | .responderLockAction
  | .responderRefreshTlb | .responderClearActionNeeded | .responderUnlockAction
  | .responderReactivate => false

/-- The initiator has picked a processor, `currentcpu`. -/
def targets : Location → Bool
  | .initiatorCheckCpuPmap | .initiatorLockAction | .initiatorSetActionNeeded
  | .initiatorUnlockAction | .initiatorInterrupt => true
  | .boot | .mainCheck | .mainChoose | .mainHandleInterrupt | .initiatorDeactivate
  | .initiatorLockPmap | .initiatorForSend | .initiatorWaitForQuiescence | .initiatorUpdateEntry
  | .initiatorMaybeRefreshOwnTlb | .initiatorUnlockPmap | .initiatorReactivate | .responderCheck
  | .responderDeactivate | .responderLockAction | .responderRefreshTlb
  | .responderClearActionNeeded | .responderUnlockAction | .responderReactivate => false

/-- That processor uses the pmap the initiator writes. -/
def matched : Location → Bool
  | .initiatorLockAction | .initiatorSetActionNeeded | .initiatorUnlockAction
  | .initiatorInterrupt => true
  | .boot | .mainCheck | .mainChoose | .mainHandleInterrupt | .initiatorDeactivate
  | .initiatorLockPmap | .initiatorForSend | .initiatorCheckCpuPmap
  | .initiatorWaitForQuiescence | .initiatorUpdateEntry | .initiatorMaybeRefreshOwnTlb
  | .initiatorUnlockPmap | .initiatorReactivate | .responderCheck | .responderDeactivate
  | .responderLockAction | .responderRefreshTlb | .responderClearActionNeeded
  | .responderUnlockAction | .responderReactivate => false

/-- The initiator holds the action lock of `currentcpu`. -/
def holdsA : Location → Bool
  | .initiatorSetActionNeeded | .initiatorUnlockAction => true
  | .boot | .mainCheck | .mainChoose | .mainHandleInterrupt | .initiatorDeactivate
  | .initiatorLockPmap | .initiatorForSend | .initiatorCheckCpuPmap | .initiatorLockAction
  | .initiatorInterrupt | .initiatorWaitForQuiescence | .initiatorUpdateEntry
  | .initiatorMaybeRefreshOwnTlb | .initiatorUnlockPmap | .initiatorReactivate | .responderCheck
  | .responderDeactivate | .responderLockAction | .responderRefreshTlb
  | .responderClearActionNeeded | .responderUnlockAction | .responderReactivate => false

/-- The initiator has set `actionneeded` of `currentcpu`. -/
def marked : Location → Bool
  | .initiatorUnlockAction | .initiatorInterrupt => true
  | .boot | .mainCheck | .mainChoose | .mainHandleInterrupt | .initiatorDeactivate
  | .initiatorLockPmap | .initiatorForSend | .initiatorCheckCpuPmap | .initiatorLockAction
  | .initiatorSetActionNeeded | .initiatorWaitForQuiescence | .initiatorUpdateEntry
  | .initiatorMaybeRefreshOwnTlb | .initiatorUnlockPmap | .initiatorReactivate | .responderCheck
  | .responderDeactivate | .responderLockAction | .responderRefreshTlb
  | .responderClearActionNeeded | .responderUnlockAction | .responderReactivate => false

/-- The responder holds its own action lock. -/
def respA : Location → Bool
  | .responderRefreshTlb | .responderClearActionNeeded | .responderUnlockAction => true
  | .boot | .mainCheck | .mainChoose | .mainHandleInterrupt | .initiatorDeactivate
  | .initiatorLockPmap | .initiatorForSend | .initiatorCheckCpuPmap | .initiatorLockAction
  | .initiatorSetActionNeeded | .initiatorUnlockAction | .initiatorInterrupt
  | .initiatorWaitForQuiescence | .initiatorUpdateEntry | .initiatorMaybeRefreshOwnTlb
  | .initiatorUnlockPmap | .initiatorReactivate | .responderCheck | .responderDeactivate
  | .responderLockAction | .responderReactivate => false

/-- What `active` says, from the location alone. -/
def isActive : Location → Bool
  | .boot | .mainCheck | .mainChoose | .mainHandleInterrupt | .initiatorDeactivate
  | .responderCheck | .responderDeactivate => true
  | .initiatorLockPmap | .initiatorForSend | .initiatorCheckCpuPmap | .initiatorLockAction
  | .initiatorSetActionNeeded | .initiatorUnlockAction | .initiatorInterrupt
  | .initiatorWaitForQuiescence | .initiatorUpdateEntry | .initiatorMaybeRefreshOwnTlb
  | .initiatorUnlockPmap | .initiatorReactivate | .responderLockAction | .responderRefreshTlb
  | .responderClearActionNeeded | .responderUnlockAction | .responderReactivate => false

/-- The responder will look at `actionneeded`, or has seen it, and has not refreshed yet. -/
def answering : Location → Bool
  | .responderCheck | .responderDeactivate | .responderLockAction => true
  | .boot | .mainCheck | .mainChoose | .mainHandleInterrupt | .initiatorDeactivate
  | .initiatorLockPmap | .initiatorForSend | .initiatorCheckCpuPmap | .initiatorLockAction
  | .initiatorSetActionNeeded | .initiatorUnlockAction | .initiatorInterrupt
  | .initiatorWaitForQuiescence | .initiatorUpdateEntry | .initiatorMaybeRefreshOwnTlb
  | .initiatorUnlockPmap | .initiatorReactivate | .responderRefreshTlb
  | .responderClearActionNeeded | .responderUnlockAction | .responderReactivate => false

/-- The processor may still use its TLB before it looks at the interrupt. -/
def usesTlb : Location → Bool
  | .mainCheck | .mainChoose | .initiatorDeactivate => true
  | .boot | .mainHandleInterrupt | .initiatorLockPmap | .initiatorForSend
  | .initiatorCheckCpuPmap | .initiatorLockAction | .initiatorSetActionNeeded
  | .initiatorUnlockAction | .initiatorInterrupt | .initiatorWaitForQuiescence
  | .initiatorUpdateEntry | .initiatorMaybeRefreshOwnTlb | .initiatorUnlockPmap
  | .initiatorReactivate | .responderCheck | .responderDeactivate | .responderLockAction
  | .responderRefreshTlb | .responderClearActionNeeded | .responderUnlockAction
  | .responderReactivate => false

theorem targets_of_matched {l : Location} : matched l = true → targets l = true := by
  cases l <;> simp [matched, targets]

theorem sending_of_targets {l : Location} : targets l = true → sending l = true := by
  cases l <;> simp [sending, targets]

theorem holdsP_of_sending {l : Location} : sending l = true → holdsP l = true := by
  cases l <;> simp [sending, holdsP]

theorem holdsP_of_late {l : Location} : late l = true → holdsP l = true := by
  cases l <;> simp [late, holdsP]

theorem sending_of_late {l : Location} : late l = true → sending l = false := by
  cases l <;> simp [late, sending]

theorem matched_of_holdsA {l : Location} : holdsA l = true → matched l = true := by
  cases l <;> simp [matched, holdsA]

theorem matched_of_marked {l : Location} : marked l = true → matched l = true := by
  cases l <;> simp [matched, marked]

theorem usesTlb_of_inactive {l : Location} : isActive l = false → usesTlb l = false := by
  cases l <;> simp [isActive, usesTlb]

theorem holdsP_of_matched {l : Location} (h : matched l = true) : holdsP l = true :=
  holdsP_of_sending (sending_of_targets (targets_of_matched h))

theorem ite_fun {α β : Type} (c : Prop) [Decidable c] (f g : α → β) (x : α) :
    (if c then f else g) x = if c then f x else g x := by
  split <;> rfl

/-! ## The invariant -/

/-- `c` has been told to refresh its TLB and has not done so yet. -/
def notified (s : State) (c : Processor) : Prop :=
  s.actionneeded c = true ∧ respA (s.pc c) = false ∧
    (s.interrupt c = true ∨ answering (s.pc c) = true)

/-- While `i` holds the pmap lock, each other processor on that pmap is notified or still to do. -/
def Sent (s : State) (i c : Processor) : Prop :=
  holdsP (s.pc i) = true → s.pc c ≠ .boot → c ≠ i → s.userpmap c = s.writepmap i →
    notified s c ∨ (sending (s.pc i) = true ∧ c ∈ s.todo i) ∨
      (targets (s.pc i) = true ∧ c = s.currentcpu i)

/-- Once `i` has seen such a processor inactive, that processor does not use its TLB again. -/
def Quiet (s : State) (i c : Processor) : Prop :=
  late (s.pc i) = true → s.pc c ≠ .boot → c ≠ i → s.userpmap c = s.writepmap i →
    usesTlb (s.pc c) = false ∨ (s.pc i = .initiatorWaitForQuiescence ∧ c ∈ s.todo i)

/-- The TLB of `c` is right, or `c` refreshes it before it uses it. -/
def Fresh (s : State) (c : Processor) : Prop :=
  s.pc c ≠ .boot → s.tlb c = s.pentry (s.userpmap c) ∨
    (notified s c ∧ usesTlb (s.pc c) = false) ∨ s.pc c = .responderRefreshTlb ∨
      (s.pc c = .initiatorMaybeRefreshOwnTlb ∧ s.userpmap c = s.writepmap c)

/-- The invariant behind both properties. -/
structure Inv (s : State) : Prop where
  act : ∀ p, s.active p = isActive (s.pc p)
  boot : ∀ p, p ∈ s.booted ↔ s.pc p ≠ .boot
  proc : ∀ p, s.pc p ≠ .boot → s.processors p = true
  lock : ∀ p, holdsP (s.pc p) = true → s.plock (s.writepmap p) = true
  owner : ∀ m, s.plock m = true → ∃ p, holdsP (s.pc p) = true ∧ s.writepmap p = m
  uniq : ∀ p q, holdsP (s.pc p) = true → holdsP (s.pc q) = true →
    s.writepmap p = s.writepmap q → p = q
  todo : ∀ p c, c ∈ s.todo p → s.pc c ≠ .boot ∧ c ≠ p
  cur : ∀ p, targets (s.pc p) = true → s.pc (s.currentcpu p) ≠ .boot ∧ s.currentcpu p ≠ p
  mat : ∀ p, matched (s.pc p) = true → s.userpmap (s.currentcpu p) = s.writepmap p
  actR : ∀ c, respA (s.pc c) = true → s.actionlock c = true
  actI : ∀ i, holdsA (s.pc i) = true → s.actionlock (s.currentcpu i) = true
  actO : ∀ c, s.actionlock c = true →
    respA (s.pc c) = true ∨ ∃ i, holdsA (s.pc i) = true ∧ s.currentcpu i = c
  excl : ∀ i, holdsA (s.pc i) = true → respA (s.pc (s.currentcpu i)) = false
  need : ∀ i, marked (s.pc i) = true →
    s.actionneeded (s.currentcpu i) = true ∧ respA (s.pc (s.currentcpu i)) = false
  sent : ∀ i c, Sent s i c
  quiet : ∀ i c, Quiet s i c
  fresh : ∀ c, Fresh s c
  err : s.error = false

/-! ## Every action keeps the invariant

One theorem per field, from the fields it needs. -/

theorem Inv.move_act {s : State} (h : Inv s) (a : Action) :
    ∀ p, (move s a).active p = isActive ((move s a).pc p) := by
  have act := h.act
  clear h
  cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set]) <;>
    grind [isActive]

theorem Inv.move_boot {s : State} (h : Inv s) (a : Action) :
    ∀ p, p ∈ (move s a).booted ↔ (move s a).pc p ≠ .boot := by
  have boot := h.boot
  clear h
  cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set]) <;> grind

theorem Inv.move_proc {s : State} (h : Inv s) (a : Action)
    (hp : ∀ p, actor a = some p → s.processors p = true) :
    ∀ p, (move s a).pc p ≠ .boot → (move s a).processors p = true := by
  have proc := h.proc
  clear h
  cases a <;> simp only [actor] at hp <;> simp only [move] <;> (try split) <;>
    (try simp only [goto, set]) <;> grind

theorem Inv.move_lock {s : State} (h : Inv s) (a : Action) :
    ∀ p, holdsP ((move s a).pc p) = true → (move s a).plock ((move s a).writepmap p) = true := by
  have lock := h.lock
  have uniq := h.uniq
  clear h
  cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set]) <;>
    grind [holdsP]

theorem Inv.move_owner {s : State} (h : Inv s) (a : Action) :
    ∀ m, (move s a).plock m = true →
      ∃ p, holdsP ((move s a).pc p) = true ∧ (move s a).writepmap p = m := by
  have owner := h.owner
  clear h
  cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set]) <;>
    grind [holdsP]

theorem Inv.move_uniq {s : State} (h : Inv s) (a : Action) :
    ∀ p q, holdsP ((move s a).pc p) = true → holdsP ((move s a).pc q) = true →
      (move s a).writepmap p = (move s a).writepmap q → p = q := by
  have uniq := h.uniq
  have lock := h.lock
  clear h
  cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set]) <;>
    grind [holdsP]

theorem Inv.move_todo {s : State} (h : Inv s) (a : Action) :
    ∀ p c, c ∈ (move s a).todo p → (move s a).pc c ≠ .boot ∧ c ≠ p := by
  have todo := h.todo
  have boot := h.boot
  clear h
  cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set, others]) <;> grind

theorem Inv.move_cur {s : State} (h : Inv s) (a : Action) :
    ∀ p, targets ((move s a).pc p) = true →
      (move s a).pc ((move s a).currentcpu p) ≠ .boot ∧ (move s a).currentcpu p ≠ p := by
  have cur := h.cur
  have todo := h.todo
  clear h
  cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set]) <;>
    grind [targets]

theorem Inv.move_mat {s : State} (h : Inv s) (a : Action) :
    ∀ p, matched ((move s a).pc p) = true →
      (move s a).userpmap ((move s a).currentcpu p) = (move s a).writepmap p := by
  intro i
  have mat := h.mat i
  have cur := h.cur i
  clear h
  cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set]) <;>
    grind [matched, targets, targets_of_matched]

theorem Inv.move_actR {s : State} (h : Inv s) (a : Action) :
    ∀ c, respA ((move s a).pc c) = true → (move s a).actionlock c = true := by
  have actR := h.actR
  have excl := h.excl
  clear h
  cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set]) <;>
    grind [respA, holdsA]

theorem Inv.move_actI {s : State} (h : Inv s) (a : Action) :
    ∀ i, holdsA ((move s a).pc i) = true →
      (move s a).actionlock ((move s a).currentcpu i) = true := by
  intro i
  have actI := h.actI i
  have excl := h.excl i
  have uniq := h.uniq i
  have mat := h.mat
  clear h
  cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set]) <;>
    grind [respA, holdsA, holdsP, matched, holdsP_of_matched, matched_of_holdsA]

theorem Inv.move_actO {s : State} (h : Inv s) (a : Action) :
    ∀ c, (move s a).actionlock c = true → respA ((move s a).pc c) = true ∨
      ∃ i, holdsA ((move s a).pc i) = true ∧ (move s a).currentcpu i = c := by
  have actO := h.actO
  clear h
  cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set]) <;>
    grind [respA, holdsA]

theorem Inv.move_excl {s : State} (h : Inv s) (a : Action) :
    ∀ i, holdsA ((move s a).pc i) = true →
      respA ((move s a).pc ((move s a).currentcpu i)) = false := by
  intro i
  have excl := h.excl i
  have actR := h.actR (s.currentcpu i)
  have lock := h.lock i
  have mat := h.mat i
  clear h
  cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set]) <;>
    grind [respA, holdsA, holdsP, matched, holdsP_of_matched, matched_of_holdsA]

theorem Inv.move_need {s : State} (h : Inv s) (a : Action) :
    ∀ i, marked ((move s a).pc i) = true →
      (move s a).actionneeded ((move s a).currentcpu i) = true ∧
        respA ((move s a).pc ((move s a).currentcpu i)) = false := by
  intro i
  have need := h.need i
  have excl := h.excl i
  have lock := h.lock i
  have mat := h.mat i
  clear h
  cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set]) <;>
    grind [marked, respA, holdsA, holdsP, matched, holdsP_of_matched, matched_of_marked]

theorem Inv.move_sent {s : State} (h : Inv s) (a : Action) : ∀ i c, Sent (move s a) i c := by
  intro i c
  have sent := h.sent i c
  have need := h.need i
  have lock := h.lock i
  have boot := h.boot c
  clear h
  simp only [Sent, notified] at sent ⊢
  cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set, others]) <;>
    grind [marked, respA, holdsP, sending, targets, answering]

theorem Inv.move_quiet {s : State} (h : Inv s) (a : Action) : ∀ i c, Quiet (move s a) i c := by
  intro i c
  have quiet := h.quiet i c
  have sent := h.sent i c
  have act := h.act c
  have lock := h.lock i
  have boot := h.boot c
  clear h
  simp only [Quiet, Sent, notified] at quiet sent ⊢
  cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set, others]) <;>
    grind [isActive, respA, holdsP, late, sending, targets, answering, usesTlb, holdsP_of_late,
      sending_of_late, sending_of_targets, usesTlb_of_inactive]

theorem Inv.move_fresh {s : State} (h : Inv s) (a : Action) : ∀ c, Fresh (move s a) c := by
  intro c
  have fresh := h.fresh c
  have quiet := fun i => h.quiet i c
  have sent := fun i => h.sent i c
  clear h
  simp only [Fresh, Quiet, Sent, notified] at fresh quiet sent ⊢
  cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set, ite_fun]) <;>
    grind [respA, holdsP, late, sending, targets, answering, usesTlb, holdsP_of_late,
      sending_of_late, sending_of_targets]

theorem Inv.move_err {s : State} (h : Inv s) (a : Action) : (move s a).error = false := by
  have err := h.err
  have fresh := h.fresh
  have lock := h.lock
  have actI := h.actI
  have actR := h.actR
  have actO := h.actO
  have mat := h.mat
  clear h
  simp only [Fresh] at fresh
  cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto]) <;>
    grind [holdsP, holdsA, respA, matched, usesTlb, matched_of_holdsA, holdsP_of_matched]

theorem Inv.move {s : State} (h : Inv s) (a : Action)
    (hp : ∀ p, actor a = some p → s.processors p = true) : Inv (move s a) where
  act := h.move_act a
  boot := h.move_boot a
  proc := h.move_proc a hp
  lock := h.move_lock a
  owner := h.move_owner a
  uniq := h.move_uniq a
  todo := h.move_todo a
  cur := h.move_cur a
  mat := h.move_mat a
  actR := h.move_actR a
  actI := h.move_actI a
  actO := h.move_actO a
  excl := h.move_excl a
  need := h.move_need a
  sent := h.move_sent a
  quiet := h.move_quiet a
  fresh := h.move_fresh a
  err := h.move_err a

theorem Inv.begun (c : Choice) : Inv (begun c) := by
  constructor <;>
    simp [IvyTlb.begun, isActive, holdsP, targets, matched, respA, holdsA, marked, late,
      Sent, Quiet, Fresh]

theorem Inv.init : Inv init := by
  constructor <;>
    simp [IvyTlb.init, IvyTlb.begun, isActive, holdsP, targets, matched, respA, holdsA, marked,
      late, Sent, Quiet, Fresh]

/-- A step does nothing, starts the machine, or lets the actor of the action move. -/
theorem step_cases (s : State) (a : Action) :
    step s a = s ∨ (s.started = false ∧ ∃ c, a = .start c ∧ step s a = IvyTlb.begun c) ∨
      ∃ p, actor a = some p ∧ s.started = true ∧ s.processors p = true ∧ step s a = move s a := by
  cases a <;> simp only [IvyTlb.step, actor] <;> split <;> simp_all

theorem Inv.step {s : State} (h : Inv s) (a : Action) : Inv (step s a) := by
  rcases step_cases s a with e | ⟨_, c, _, e⟩ | ⟨p, hp, _, on, e⟩ <;> rw [e]
  · exact h
  · exact .begun c
  · exact h.move a fun q hq => by rw [hp] at hq; cases hq; exact on

theorem no_error.always.holds : no_error.always := by
  intro actions
  have : ∀ (l : List Action) (s : State), Inv s → Inv (l.foldl IvyTlb.step s) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih => exact fun _ h => ih _ (h.step a)
  exact (this actions _ .init).err

/-! ## Runs that have started -/

/-- The states of a run that has started. -/
abbrev stateAt (c : Choice) (run : Nat → Action) (n : Nat) : State :=
  Temporal.states (IvyTlb.begun c) step run n

theorem inv_at (c : Choice) (run : Nat → Action) (n : Nat) : Inv (stateAt c run n) := by
  induction n with
  | zero => exact .begun c
  | succ n ih => exact ih.step _

theorem static_step (s : State) (a : Action) (on : s.started = true) :
    (step s a).started = true ∧ (step s a).processors = s.processors ∧
      (step s a).maps = s.maps := by
  rcases step_cases s a with e | ⟨off, _⟩ | ⟨p, _, _, _, e⟩
  · rw [e]; exact ⟨on, rfl, rfl⟩
  · rw [on] at off; cases off
  · rw [e]
    clear e
    cases a <;> simp only [move] <;> (try split) <;> simp [goto, on]

theorem static_at (c : Choice) (run : Nat → Action) (n : Nat) :
    (stateAt c run n).started = true ∧ (stateAt c run n).processors = c.processors ∧
      (stateAt c run n).maps = c.maps := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    have h := static_step (stateAt c run n) (run n) ih.1
    exact ⟨h.1, h.2.1.trans ih.2.1, h.2.2.trans ih.2.2⟩

/-- A sequence that never goes up in a well-founded order is constant from some point on. -/
theorem settles {β : Type} {less : β → β → Prop} (wf : WellFounded less) (f : Nat → β) :
    ∀ n, (∀ k, n ≤ k → f (k + 1) = f k ∨ less (f (k + 1)) (f k)) →
      ∃ m, n ≤ m ∧ ∀ k, m ≤ k → f k = f m := by
  intro n
  generalize hb : f n = b
  induction b using wf.induction generalizing n with
  | _ b ih =>
    intro down
    by_cases h : ∃ k, n ≤ k ∧ f k ≠ b
    · -- the first change is a drop
      obtain ⟨k, hk, ne⟩ := h
      have : ∃ j, n ≤ j ∧ f j = b ∧ f (j + 1) ≠ b := by
        apply Classical.byContradiction
        intro no
        have all : ∀ d, f (n + d) = b := by
          intro d
          induction d with
          | zero => exact hb
          | succ d ihd =>
            apply Classical.byContradiction
            intro bad
            exact no ⟨n + d, by omega, ihd, bad⟩
        exact ne (by have := all (k - n); rwa [show n + (k - n) = k by omega] at this)
      obtain ⟨j, hj, same, moved⟩ := this
      rcases down j hj with e | lt
      · exact absurd (e.trans same) moved
      · obtain ⟨m, hm, const⟩ := ih _ (same ▸ lt) (j + 1) rfl fun k hk => down k (by omega)
        exact ⟨m, by omega, const⟩
    · refine ⟨n, Nat.le_refl n, fun k hk => ?_⟩
      apply Classical.byContradiction
      intro ne
      exact h ⟨k, hk, fun e => ne (e.trans hb.symm)⟩

/-! ## What one step does to a processor -/

/-- What only a step of `p` changes. -/
structure SameView (s t : State) (p : Processor) : Prop where
  pc : t.pc p = s.pc p
  todo : t.todo p = s.todo p
  writes : t.writepmap p = s.writepmap p
  cpu : t.currentcpu p = s.currentcpu p
  uses : t.userpmap p = s.userpmap p

theorem view_move (s : State) (a : Action) (p : Processor) (other : actor a ≠ some p) :
    SameView s (move s a) p := by
  cases a <;> simp only [actor] at other <;> simp only [move] <;> (try split) <;>
    constructor <;> (try simp only [goto, set]) <;> grind

/-- The step from `s` to `t` is one of `p`. -/
def Moves (p : Processor) (s t : State) : Prop :=
  Temporal.taken step (fun a => actor a = some p) s t

theorem Moves.elim {p : Processor} {s t : State} (h : Moves p s t) :
    ∃ a, actor a = some p ∧ t = move s a ∧ move s a ≠ s := by
  obtain ⟨ne, a, ha, rfl⟩ := h
  rcases step_cases s a with e | ⟨_, c, rfl, _⟩ | ⟨_, _, _, _, e⟩
  · exact absurd e ne
  · simp [actor] at ha
  · exact ⟨a, ha, e, e ▸ ne⟩

theorem view_or_moves (s : State) (a : Action) (on : s.started = true) (p : Processor) :
    SameView s (step s a) p ∨ Moves p s (step s a) := by
  rcases step_cases s a with e | ⟨off, _⟩ | ⟨q, hq, _, _, e⟩
  · rw [e]; exact .inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [on] at off; cases off
  · by_cases same : step s a = s
    · rw [same]; exact .inl ⟨rfl, rfl, rfl, rfl, rfl⟩
    · by_cases hqp : q = p
      · exact .inr ⟨same, a, hqp ▸ hq, rfl⟩
      · rw [e]
        refine .inl (view_move s a p ?_)
        rw [hq]
        exact fun h => hqp (Option.some.inj h)

/-- Lexicographic order on pairs. -/
def less (x y : Nat × Nat) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

theorem less_wf : WellFounded less := by
  constructor
  intro ⟨a, b⟩
  induction a using Nat.strongRecOn generalizing b with
  | ind a iha =>
    induction b using Nat.strongRecOn with
    | ind b ihb =>
      constructor
      intro ⟨x, y⟩ h
      rcases h with h | ⟨h1, h2⟩
      · exact iha x h y
      · simp only at h1 h2
        subst h1
        exact ihb y h2

theorem less_irrefl (x : Nat × Nat) : ¬ less x x := by
  unfold less; omega

/-- Where a processor stands between two times it makes progress. -/
def phase : Location → Nat
  | .boot => 20
  | .mainCheck => 19
  | .mainChoose => 18
  | .initiatorDeactivate => 17
  | .initiatorLockPmap => 16
  | .initiatorForSend | .initiatorCheckCpuPmap | .initiatorLockAction
  | .initiatorSetActionNeeded | .initiatorUnlockAction | .initiatorInterrupt => 15
  | .initiatorWaitForQuiescence => 14
  | .initiatorUpdateEntry => 13
  | .initiatorMaybeRefreshOwnTlb => 12
  | .initiatorUnlockPmap => 11
  | .initiatorReactivate => 10
  | .mainHandleInterrupt | .responderUnlockAction => 9
  | .responderReactivate => 8
  | .responderCheck => 7
  | .responderDeactivate => 6
  | .responderLockAction => 5
  | .responderRefreshTlb => 4
  | .responderClearActionNeeded => 3

/-- Where an initiator stands in one round of its loop. -/
def bonus : Location → Nat
  | .initiatorCheckCpuPmap => 9
  | .initiatorLockAction => 8
  | .initiatorSetActionNeeded => 7
  | .initiatorUnlockAction => 6
  | .initiatorInterrupt => 5
  | .boot | .mainCheck | .mainChoose | .initiatorDeactivate | .initiatorLockPmap
  | .initiatorForSend | .initiatorWaitForQuiescence | .initiatorUpdateEntry
  | .initiatorMaybeRefreshOwnTlb | .initiatorUnlockPmap | .initiatorReactivate
  | .mainHandleInterrupt | .responderUnlockAction | .responderReactivate | .responderCheck
  | .responderDeactivate | .responderLockAction | .responderRefreshTlb
  | .responderClearActionNeeded => 0

def rank (s : State) (p : Processor) : Nat × Nat :=
  (phase (s.pc p), 10 * (s.todo p).length + bonus (s.pc p))

theorem filter_shorter {l : List Processor} {x : Processor} (h : x ∈ l) :
    (l.filter (· ≠ x)).length < l.length :=
  List.length_filter_lt_length_iff_exists.mpr ⟨x, h, by simp⟩

theorem rank_move {s : State} {a : Action} {p : Processor} (hp : actor a = some p)
    (ne : move s a ≠ s) (before : ¬ progress p s) (after : ¬ progress p (move s a)) :
    less (rank (move s a) p) (rank s p) := by
  revert ne before after
  cases a <;> simp only [actor, Option.some.injEq, reduceCtorEq] at hp <;> (try subst hp) <;>
    simp only [move] <;> split <;> (try (intro ne; exact absurd rfl ne)) <;>
    simp only [goto, set, rank, less, progress] <;>
    grind [phase, bonus, filter_shorter]

/-- What keeps `p` from moving. -/
def Blocked (s : State) (p : Processor) : Prop :=
  (s.pc p = .boot ∧ ∀ m, s.maps m = true → s.plock m = true) ∨
  (s.pc p = .initiatorLockPmap ∧ s.plock (s.writepmap p) = true) ∨
  (s.pc p = .initiatorLockAction ∧ s.actionlock (s.currentcpu p) = true) ∨
  (s.pc p = .initiatorWaitForQuiescence ∧ s.todo p ≠ [] ∧
    ∀ q ∈ s.todo p, s.active q = true ∧ s.userpmap q = s.writepmap p) ∨
  (s.pc p = .responderLockAction ∧ s.plock (s.userpmap p) = true)

theorem step_move {s : State} {a : Action} {p : Processor} (on : s.started = true)
    (hp : s.processors p = true) (ha : actor a = some p) : step s a = move s a := by
  cases a <;> simp_all [step, actor]

theorem enabled_of {s : State} {p : Processor} (on : s.started = true)
    (hp : s.processors p = true) {group : Action → Prop} (a : Action) (ha : actor a = some p)
    (member : group a) (moved : (move s a).pc p ≠ s.pc p ∨ (move s a).todo p ≠ s.todo p) :
    Temporal.enabled step group s := by
  refine ⟨a, member, fun same => ?_⟩
  rw [step_move on hp ha] at same
  rw [same] at moved
  rcases moved with h | h <;> exact h rfl

theorem ready {s : State} {p : Processor} (on : s.started = true) (hp : s.processors p = true)
    (someMap : ∃ m, s.maps m = true) (free : ¬ Blocked s p) :
    Temporal.enabled step (fun a => actor a = some p) s := by
  obtain ⟨m₀, hm₀⟩ := someMap
  cases h : s.pc p
  case boot =>
    have : ∃ m, s.maps m = true ∧ s.plock m = false := by
      apply Classical.byContradiction
      intro no
      refine free (.inl ⟨h, fun m hm => ?_⟩)
      cases hl : s.plock m
      · exact absurd ⟨m, hm, hl⟩ no
      · rfl
    obtain ⟨m, hm, hl⟩ := this
    exact enabled_of on hp (.bootProcessor p m) rfl rfl
      (.inl (by simp [move, h, hm, hl, goto, set]))
  case mainCheck =>
    exact enabled_of on hp (.mainCheckTlb p) rfl rfl (.inl (by simp [move, h, goto, set]))
  case mainChoose =>
    exact enabled_of on hp (.chooseInitiator p) rfl rfl (.inl (by simp [move, h, goto, set]))
  case mainHandleInterrupt =>
    refine enabled_of on hp (.handleInterrupt p) rfl rfl (.inl ?_)
    simp only [move, h, goto, set, ↓reduceIte]
    split <;> simp
  case initiatorDeactivate =>
    exact enabled_of on hp (.beginShootdown p m₀) rfl rfl
      (.inl (by simp [move, h, hm₀, goto, set]))
  case initiatorLockPmap =>
    have hl : s.plock (s.writepmap p) = false := by
      cases hl : s.plock (s.writepmap p)
      · rfl
      · exact absurd (.inr (.inl ⟨h, hl⟩)) free
    exact enabled_of on hp (.acquirePmapLock p) rfl rfl (.inl (by simp [move, h, hl, goto, set]))
  case initiatorForSend =>
    cases ht : s.todo p with
    | nil =>
      exact enabled_of on hp (.exitShootdownCpuLoop p) rfl rfl
        (.inl (by simp [move, h, ht, goto, set]))
    | cons q l =>
      exact enabled_of on hp (.selectShootdownCpu p q) rfl rfl
        (.inl (by simp [move, h, ht, goto, set]))
  case initiatorCheckCpuPmap =>
    refine enabled_of on hp (.checkCpuPmap p) rfl rfl (.inl ?_)
    simp only [move, h, goto, set, ↓reduceIte]
    split <;> simp
  case initiatorLockAction =>
    have hl : s.actionlock (s.currentcpu p) = false := by
      cases hl : s.actionlock (s.currentcpu p)
      · rfl
      · exact absurd (.inr (.inr (.inl ⟨h, hl⟩))) free
    exact enabled_of on hp (.acquireActionLockForCpu p) rfl rfl
      (.inl (by simp [move, h, hl, goto, set]))
  case initiatorSetActionNeeded =>
    exact enabled_of on hp (.setActionNeeded p) rfl rfl (.inl (by simp [move, h, goto, set]))
  case initiatorUnlockAction =>
    exact enabled_of on hp (.unlockActionForCpu p) rfl rfl (.inl (by simp [move, h, goto, set]))
  case initiatorInterrupt =>
    exact enabled_of on hp (.interruptCpu p) rfl rfl (.inl (by simp [move, h, goto, set]))
  case initiatorWaitForQuiescence =>
    by_cases ht : s.todo p = []
    · exact enabled_of on hp (.exitQuiescenceLoop p) rfl rfl
        (.inl (by simp [move, h, ht, goto, set]))
    · have : ∃ q, q ∈ s.todo p ∧ (s.active q = false ∨ s.userpmap q ≠ s.writepmap p) := by
        apply Classical.byContradiction
        intro no
        refine free (.inr (.inr (.inr (.inl ⟨h, ht, fun q hq => ⟨?_, ?_⟩⟩))))
        · cases ha : s.active q
          · exact absurd ⟨q, hq, .inl ha⟩ no
          · rfl
        · apply Classical.byContradiction
          intro ne
          exact no ⟨q, hq, .inr ne⟩
      obtain ⟨q, hq, quiet⟩ := this
      refine enabled_of on hp (.waitForCpuQuiescence p q) rfl rfl (.inr fun same => ?_)
      have shorter := filter_shorter hq
      have guard : s.pc p = .initiatorWaitForQuiescence ∧ q ∈ s.todo p ∧
          ((!s.active q) = true ∨ s.userpmap q ≠ s.writepmap p) :=
        ⟨h, hq, quiet.imp (fun e => by simp [e]) id⟩
      simp only [move, guard, set, ne_eq, not_false_eq_true, and_self, true_and, ↓reduceIte] at same
      rw [show s.todo p = _ from same.symm] at shorter
      simp at shorter
  case initiatorUpdateEntry =>
    exact enabled_of on hp (.updatePageEntry p 0) rfl rfl (.inl (by simp [move, h, goto, set]))
  case initiatorMaybeRefreshOwnTlb =>
    exact enabled_of on hp (.maybeRefreshOwnTlb p) rfl rfl (.inl (by simp [move, h, goto, set]))
  case initiatorUnlockPmap =>
    exact enabled_of on hp (.unlockPmap p) rfl rfl (.inl (by simp [move, h, goto, set]))
  case initiatorReactivate =>
    exact enabled_of on hp (.reactivateInitiator p) rfl rfl (.inl (by simp [move, h, goto, set]))
  case responderCheck =>
    refine enabled_of on hp (.checkActionNeeded p) rfl rfl (.inl ?_)
    simp only [move, h, goto, set, ↓reduceIte]
    split <;> simp
  case responderDeactivate =>
    exact enabled_of on hp (.deactivateResponder p) rfl rfl (.inl (by simp [move, h, goto, set]))
  case responderLockAction =>
    have hl : s.plock (s.userpmap p) = false := by
      cases hl : s.plock (s.userpmap p)
      · rfl
      · exact absurd (.inr (.inr (.inr (.inr ⟨h, hl⟩)))) free
    exact enabled_of on hp (.acquireResponderActionLock p) rfl rfl
      (.inl (by simp [move, h, hl, goto, set]))
  case responderRefreshTlb =>
    exact enabled_of on hp (.refreshTlbFromPmap p) rfl rfl (.inl (by simp [move, h, goto, set]))
  case responderClearActionNeeded =>
    exact enabled_of on hp (.clearActionNeeded p) rfl rfl (.inl (by simp [move, h, goto, set]))
  case responderUnlockAction =>
    exact enabled_of on hp (.unlockResponderAction p) rfl rfl (.inl (by simp [move, h, goto, set]))
  case responderReactivate =>
    exact enabled_of on hp (.reactivateResponder p) rfl rfl (.inl (by simp [move, h, goto, set]))

/-- The initiator that holds a pmap lock keeps it as long as the lock stays taken. -/
theorem hold_step {s : State} (h : Inv s) (a : Action) {j : Processor}
    (hj : holdsP (s.pc j) = true) (taken : (step s a).plock (s.writepmap j) = true) :
    holdsP ((step s a).pc j) = true ∧ (step s a).writepmap j = s.writepmap j := by
  have boots := h.boot j
  rcases step_cases s a with e | ⟨_, c, _, e⟩ | ⟨p, _, _, _, e⟩ <;> rw [e] at taken ⊢
  · exact ⟨hj, rfl⟩
  · simp [IvyTlb.begun] at taken
  · clear e h
    revert taken
    cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set]) <;>
      grind [holdsP]

/-- While `j` waits for the action lock of `q`, nobody takes that lock once it is free. -/
theorem free_stays {s : State} (h : Inv s) (a : Action) {j q : Processor}
    (hj : s.pc j = .initiatorLockAction) (hq : s.currentcpu j = q)
    (hj' : (step s a).pc j = .initiatorLockAction) (free : s.actionlock q = false) :
    (step s a).actionlock q = false := by
  have held := h.lock j (by rw [hj]; rfl)
  have mine := h.mat j (by rw [hj]; rfl)
  have mats := h.mat
  have one := fun i => h.uniq i j
  rw [hq] at mine
  revert hj'
  rcases step_cases s a with e | ⟨_, c, _, e⟩ | ⟨p, _, _, _, e⟩ <;> rw [e]
  · exact fun _ => free
  · exact fun _ => rfl
  · clear e h
    cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set]) <;>
      grind [holdsP, matched]

/-- The action lock that `j` waits for is held by its responder. -/
theorem holder_responds {s : State} (h : Inv s) {j q : Processor}
    (hj : s.pc j = .initiatorLockAction) (hq : s.currentcpu j = q) (held : s.actionlock q = true) :
    respA (s.pc q) = true := by
  rcases h.actO q held with r | ⟨i, hi, e⟩
  · exact r
  · have mi := h.mat i (matched_of_holdsA hi)
    have mj := h.mat j (by rw [hj]; rfl)
    have same : i = j := h.uniq i j (holdsP_of_matched (matched_of_holdsA hi)) (by rw [hj]; rfl)
      (by rw [← mi, ← mj, e, hq])
    rw [same, hj] at hi
    cases hi

/-- A processor that has booted keeps its pmap. -/
theorem uses_stays (s : State) (a : Action) (on : s.started = true) {q : Processor}
    (hq : s.pc q ≠ .boot) : (step s a).userpmap q = s.userpmap q := by
  rcases step_cases s a with e | ⟨off, _⟩ | ⟨p, _, _, _, e⟩
  · rw [e]
  · rw [on] at off; cases off
  · rw [e]
    clear e
    cases a <;> simp only [move] <;> (try split) <;> (try simp only [goto, set]) <;> grind

/-- Where a responder stands while it holds its action lock. -/
def respLeft : Location → Nat
  | .responderRefreshTlb => 2
  | .responderClearActionNeeded => 1
  | .responderUnlockAction | .boot | .mainCheck | .mainChoose | .mainHandleInterrupt
  | .initiatorDeactivate | .initiatorLockPmap | .initiatorForSend | .initiatorCheckCpuPmap
  | .initiatorLockAction | .initiatorSetActionNeeded | .initiatorUnlockAction
  | .initiatorInterrupt | .initiatorWaitForQuiescence | .initiatorUpdateEntry
  | .initiatorMaybeRefreshOwnTlb | .initiatorUnlockPmap | .initiatorReactivate
  | .responderCheck | .responderDeactivate | .responderLockAction | .responderReactivate => 0

theorem resp_move {s : State} {a : Action} {q : Processor} (hq : actor a = some q)
    (ne : move s a ≠ s) (before : respA (s.pc q) = true) (after : respA ((move s a).pc q) = true) :
    respLeft ((move s a).pc q) < respLeft (s.pc q) := by
  revert ne after
  cases a <;> simp only [actor, Option.some.injEq, reduceCtorEq] at hq <;> (try subst hq) <;>
    simp only [move] <;> split <;> (try (intro ne; exact absurd rfl ne)) <;>
    simp only [goto, set] <;> grind [respA, respLeft]

/-- How far a notified processor is from waiting for the pmap lock as a responder. -/
def restless : Location → Nat
  | .boot => 8
  | .mainCheck => 7
  | .mainChoose => 6
  | .initiatorDeactivate => 5
  | .initiatorLockPmap | .initiatorForSend | .initiatorCheckCpuPmap | .initiatorLockAction
  | .initiatorSetActionNeeded | .initiatorUnlockAction | .initiatorInterrupt
  | .initiatorWaitForQuiescence | .initiatorUpdateEntry | .initiatorMaybeRefreshOwnTlb
  | .initiatorUnlockPmap | .initiatorReactivate => 4
  | .mainHandleInterrupt | .responderReactivate => 3
  | .responderCheck => 2
  | .responderDeactivate => 1
  | .responderLockAction | .responderRefreshTlb | .responderClearActionNeeded
  | .responderUnlockAction => 0

theorem calm_move {s : State} {a : Action} {q : Processor} (hq : actor a = some q)
    (before : notified s q) (after : notified (move s a) q) (ne : move s a ≠ s) :
    restless ((move s a).pc q) < restless (s.pc q) ∨
      (restless ((move s a).pc q) = restless (s.pc q) ∧ isActive (s.pc q) = false) := by
  revert ne after
  simp only [notified] at before ⊢
  cases a <;> simp only [actor, Option.some.injEq, reduceCtorEq] at hq <;> (try subst hq) <;>
    simp only [move] <;> split <;> (try (intro _ ne; exact absurd rfl ne)) <;>
    simp only [goto, set] <;> grind [respA, restless, isActive, answering]

/-! ## Liveness -/

section Fairness

variable {c : Choice} {run : Nat → Action}

/-- What `fairly` gives for one processor. -/
def FairFor (c : Choice) (run : Nat → Action) (p : Processor) : Prop :=
  Temporal.weak (IvyTlb.begun c) step (fun a => actor a = some p) run ∧
    Temporal.strong (IvyTlb.begun c) step (fun a => ∃ m, a = .bootProcessor p m) run ∧
    Temporal.strong (IvyTlb.begun c) step (· = .acquirePmapLock p) run ∧
    Temporal.strong (IvyTlb.begun c) step (· = .acquireResponderActionLock p) run

/-- `p` takes no step from time `n` on. -/
def Still (c : Choice) (run : Nat → Action) (p : Processor) (n : Nat) : Prop :=
  ∀ k, n ≤ k → ¬ Moves p (stateAt c run k) (stateAt c run (k + 1))

theorem moves_of_taken {p : Processor} {group : Action → Prop} {s t : State}
    (only : ∀ a, group a → actor a = some p) (h : Temporal.taken step group s t) : Moves p s t :=
  ⟨h.1, h.2.elim fun a ha => ⟨a, only a ha.1, ha.2⟩⟩

theorem Still.view {p : Processor} {n : Nat} (still : Still c run p n) :
    ∀ k, n ≤ k → SameView (stateAt c run n) (stateAt c run k) p := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ d ih =>
    rcases view_or_moves (stateAt c run (n + d)) (run (n + d)) (static_at c run _).1 p with v | mv
    · exact ⟨v.pc.trans ih.pc, v.todo.trans ih.todo, v.writes.trans ih.writes,
        v.cpu.trans ih.cpu, v.uses.trans ih.uses⟩
    · exact absurd mv (still (n + d) (by omega))

/-- A processor that is weakly fair and takes no more steps is blocked again and again. -/
theorem Still.blocked {p : Processor} {n : Nat} (still : Still c run p n)
    (hp : c.processors p = true) (someMap : ∃ m, c.maps m = true) (fair : FairFor c run p) :
    ∀ k, n ≤ k → ∃ j, k ≤ j ∧ Blocked (stateAt c run j) p := by
  intro k hk
  apply Classical.byContradiction
  intro no
  obtain ⟨j, hj, t⟩ := fair.1 k fun m hm => by
    obtain ⟨on, procs, maps⟩ := static_at c run m
    exact ready on (by rw [procs]; exact hp) (by rw [maps]; exact someMap)
      fun b => no ⟨m, hm, b⟩
  exact still j (Nat.le_trans hk hj) (moves_of_taken (fun _ h => h) t)

/-- A measure of `p` that each of its steps lowers, and that no other step changes, runs out. -/
theorem comes_to_rest {β : Type} {lower : β → β → Prop} (wf : WellFounded lower)
    (irrefl : ∀ x, ¬ lower x x) (f : Nat → β) (p : Processor) (n : Nat)
    (others : ∀ k, n ≤ k → SameView (stateAt c run k) (stateAt c run (k + 1)) p → f (k + 1) = f k)
    (own : ∀ k, n ≤ k → Moves p (stateAt c run k) (stateAt c run (k + 1)) →
      lower (f (k + 1)) (f k)) :
    ∃ m, n ≤ m ∧ Still c run p m := by
  obtain ⟨m, hm, const⟩ := settles wf f n fun k hk => by
    rcases view_or_moves (stateAt c run k) (run k) (static_at c run k).1 p with v | mv
    · exact .inl (others k hk v)
    · exact .inr (own k hk mv)
  refine ⟨m, hm, fun k hk mv => ?_⟩
  have low := own k (Nat.le_trans hm hk) mv
  rw [const k hk, const (k + 1) (by omega)] at low
  exact irrefl _ low

/-- A processor that makes no more progress comes to rest. -/
theorem rests {p : Processor} {n : Nat} (never : ∀ k, n ≤ k → ¬ progress p (stateAt c run k)) :
    ∃ m, n ≤ m ∧ Still c run p m :=
  comes_to_rest less_wf less_irrefl (fun k => rank (stateAt c run k) p) p n
    (fun k _ v => by simp only [rank, v.pc, v.todo])
    fun k hk mv => by
      obtain ⟨a, ha, e, ne⟩ := mv.elim
      have after := never (k + 1) (by omega)
      show less (rank (stateAt c run (k + 1)) p) (rank (stateAt c run k) p)
      rw [e] at after ⊢
      exact rank_move ha ne (never k hk) after

/-- A responder gives its action lock back. -/
theorem resp_ends {q : Processor} (hq : c.processors q = true) (someMap : ∃ m, c.maps m = true)
    (fair : FairFor c run q) (n : Nat) : ¬ ∀ k, n ≤ k → respA ((stateAt c run k).pc q) = true := by
  intro all
  obtain ⟨m, hm, still⟩ := comes_to_rest (c := c) (run := run) Nat.lt_wfRel.wf Nat.lt_irrefl
    (fun k => respLeft ((stateAt c run k).pc q)) q n (fun k _ v => by simp only [v.pc])
    fun k hk mv => by
      obtain ⟨a, ha, e, ne⟩ := mv.elim
      have after := all (k + 1) (by omega)
      show respLeft ((stateAt c run (k + 1)).pc q) < respLeft ((stateAt c run k).pc q)
      rw [e] at after ⊢
      exact resp_move ha ne (all k hk) after
  obtain ⟨j, hj, b⟩ := still.blocked hq someMap fair m (Nat.le_refl m)
  have r := all j (Nat.le_trans hm hj)
  rcases b with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at r <;> cases r

/-- A processor that stays notified is inactive from some point on. -/
theorem calms {q : Processor} (hq : c.processors q = true) (someMap : ∃ m, c.maps m = true)
    (fair : FairFor c run q) {n : Nat} (booted : ∀ k, n ≤ k → (stateAt c run k).pc q ≠ .boot)
    (told : ∀ k, n ≤ k → notified (stateAt c run k) q) :
    ∃ m, n ≤ m ∧ ∀ k, m ≤ k → isActive ((stateAt c run k).pc q) = false := by
  have own : ∀ k, n ≤ k → Moves q (stateAt c run k) (stateAt c run (k + 1)) →
      restless ((stateAt c run (k + 1)).pc q) < restless ((stateAt c run k).pc q) ∨
        (restless ((stateAt c run (k + 1)).pc q) = restless ((stateAt c run k).pc q) ∧
          isActive ((stateAt c run k).pc q) = false) := by
    intro k hk mv
    obtain ⟨a, ha, e, ne⟩ := mv.elim
    have after := told (k + 1) (by omega)
    rw [e] at after ⊢
    exact calm_move ha (told k hk) after ne
  obtain ⟨m, hm, const⟩ := settles Nat.lt_wfRel.wf
    (fun k => restless ((stateAt c run k).pc q)) n fun k hk => by
      rcases view_or_moves (stateAt c run k) (run k) (static_at c run k).1 q with v | mv
      · exact .inl (congrArg restless v.pc)
      · exact (own k hk mv).elim .inr fun h => .inl h.1
  refine ⟨m, hm, fun k hk => ?_⟩
  cases on : isActive ((stateAt c run k).pc q)
  · rfl
  · exfalso
    -- an active processor takes no step here, since each one lowers the measure
    have stuck : ∀ d, isActive ((stateAt c run (k + d)).pc q) = true ∧
        ¬ Moves q (stateAt c run (k + d)) (stateAt c run (k + d + 1)) := by
      intro d
      have step_of : isActive ((stateAt c run (k + d)).pc q) = true →
          ¬ Moves q (stateAt c run (k + d)) (stateAt c run (k + d + 1)) := by
        intro act mv
        have same : restless ((stateAt c run (k + d + 1)).pc q) =
            restless ((stateAt c run (k + d)).pc q) :=
          (const (k + d + 1) (by omega)).trans (const (k + d) (by omega)).symm
        rcases own (k + d) (by omega) mv with low | ⟨_, off⟩
        · omega
        · rw [act] at off; cases off
      induction d with
      | zero => exact ⟨on, step_of on⟩
      | succ d ih =>
        have ih := ih fun act mv => by
          have same : restless ((stateAt c run (k + d + 1)).pc q) =
              restless ((stateAt c run (k + d)).pc q) :=
            (const (k + d + 1) (by omega)).trans (const (k + d) (by omega)).symm
          rcases own (k + d) (by omega) mv with low | ⟨_, off⟩
          · omega
          · rw [act] at off; cases off
        rcases view_or_moves (stateAt c run (k + d)) (run (k + d)) (static_at c run _).1 q with
          v | mv
        · have act : isActive ((stateAt c run (k + (d + 1))).pc q) = true := by
            show isActive ((step (stateAt c run (k + d)) (run (k + d))).pc q) = true
            rw [v.pc]; exact ih.1
          exact ⟨act, step_of act⟩
        · exact absurd mv ih.2
    have still : Still c run q k := by
      intro j hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact (stuck d).2
    obtain ⟨j, hj, b⟩ := still.blocked hq someMap fair k (Nat.le_refl k)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    have act := (stuck d).1
    rcases b with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact booted (k + d) (by omega) h
    all_goals rw [h] at act; cases act

/-- Every pmap lock is free again and again. -/
theorem lock_free (someMap : ∃ m, c.maps m = true)
    (fair : ∀ p, c.processors p = true → FairFor c run p) (m : PMap) (n : Nat) :
    ∃ k, n ≤ k ∧ (stateAt c run k).plock m = false := by
  apply Classical.byContradiction
  intro never
  have all : ∀ k, n ≤ k → (stateAt c run k).plock m = true := by
    intro k hk
    cases hl : (stateAt c run k).plock m
    · exact absurd ⟨k, hk, hl⟩ never
    · rfl
  -- the initiator that holds the lock keeps it
  obtain ⟨j, hj, hw⟩ := (inv_at c run n).owner m (all n (Nat.le_refl n))
  have holds : ∀ k, n ≤ k → holdsP ((stateAt c run k).pc j) = true ∧
      (stateAt c run k).writepmap j = m := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction d with
    | zero => exact ⟨hj, hw⟩
    | succ d ih =>
      have next := hold_step (inv_at c run (n + d)) (run (n + d)) ih.1
        (by rw [ih.2]; exact all (n + d + 1) (by omega))
      exact ⟨next.1, next.2.trans ih.2⟩
  have procs : ∀ k q, (stateAt c run k).pc q ≠ .boot → c.processors q = true := by
    intro k q hq
    rw [← (static_at c run k).2.1]
    exact (inv_at c run k).proc q hq
  have onj : c.processors j = true := procs n j fun e => by rw [e] at hj; cases hj
  -- so it comes to rest
  obtain ⟨N, hN, still⟩ := rests (c := c) (run := run) (p := j) (n := n) fun k hk pr => by
    have h := (holds k hk).1
    rcases pr with e | e <;> rw [e] at h <;> cases h
  have view := still.view
  obtain ⟨k₀, hk₀, b⟩ := still.blocked onj someMap (fair j onj) N (Nat.le_refl N)
  have hold₀ := (holds k₀ (Nat.le_trans hN hk₀)).1
  rcases b with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, ne, waits⟩ | ⟨h, _⟩
  · rw [h] at hold₀; cases hold₀
  · rw [h] at hold₀; cases hold₀
  · -- it waits for the action lock of a responder, which gives it back
    have pcN : ∀ k, N ≤ k → (stateAt c run k).pc j = .initiatorLockAction := fun k hk =>
      (view k hk).pc.trans ((view k₀ hk₀).pc.symm.trans h)
    have cpu : ∀ k, N ≤ k → (stateAt c run k).currentcpu j = (stateAt c run N).currentcpu j :=
      fun k hk => (view k hk).cpu
    have held : ∀ k, N ≤ k →
        (stateAt c run k).actionlock ((stateAt c run N).currentcpu j) = true := by
      intro k hk
      cases free : (stateAt c run k).actionlock ((stateAt c run N).currentcpu j)
      · exfalso
        have stays : ∀ d,
            (stateAt c run (k + d)).actionlock ((stateAt c run N).currentcpu j) = false := by
          intro d
          induction d with
          | zero => exact free
          | succ d ih =>
            exact free_stays (inv_at c run (k + d)) (run (k + d)) (pcN _ (by omega))
              (cpu _ (by omega)) (pcN (k + d + 1) (by omega)) ih
        obtain ⟨i, hi, b⟩ := still.blocked onj someMap (fair j onj) k hk
        have pci := pcN i (Nat.le_trans hk hi)
        rcases b with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, l⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · rw [pci] at h; cases h
        · rw [pci] at h; cases h
        · rw [cpu i (Nat.le_trans hk hi)] at l
          have f := stays (i - k)
          rw [Nat.add_sub_cancel' hi, l] at f
          cases f
        · rw [pci] at h; cases h
        · rw [pci] at h; cases h
      · rfl
    have target := (inv_at c run N).cur j (by rw [pcN N (Nat.le_refl N)]; rfl)
    have onq := procs N _ target.1
    exact resp_ends onq someMap (fair _ onq) N fun k hk =>
      holder_responds (inv_at c run k) (pcN k hk) (cpu k hk) (held k hk)
  · -- it waits for a processor to be inactive, and a notified processor becomes so for good
    have pcN : ∀ k, N ≤ k → (stateAt c run k).pc j = .initiatorWaitForQuiescence := fun k hk =>
      (view k hk).pc.trans ((view k₀ hk₀).pc.symm.trans h)
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ ne
    have waiting : ∀ k, N ≤ k → q ∈ (stateAt c run k).todo j := by
      intro k hk
      rw [(view k hk).todo, ← (view k₀ hk₀).todo]
      exact hq
    have other : ∀ k, N ≤ k → (stateAt c run k).pc q ≠ .boot ∧ q ≠ j := fun k hk =>
      (inv_at c run k).todo j q (waiting k hk)
    have onq := procs N q (other N (Nat.le_refl N)).1
    have uses : ∀ k, k₀ ≤ k → (stateAt c run k).userpmap q = m := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction d with
      | zero => exact (waits q hq).2.trans (holds k₀ (Nat.le_trans hN hk₀)).2
      | succ d ih =>
        exact (uses_stays (stateAt c run (k₀ + d)) (run (k₀ + d)) (static_at c run _).1
          (other _ (by omega)).1).trans ih
    have told : ∀ k, k₀ ≤ k → notified (stateAt c run k) q := by
      intro k hk
      have hNk := Nat.le_trans hk₀ hk
      have hold := holds k (Nat.le_trans hN hNk)
      rcases (inv_at c run k).sent j q hold.1 (other k hNk).1 (other k hNk).2
        ((uses k hk).trans hold.2.symm) with t | ⟨bad, _⟩ | ⟨bad, _⟩
      · exact t
      · rw [pcN k hNk] at bad; cases bad
      · rw [pcN k hNk] at bad; cases bad
    obtain ⟨M, hM, calm⟩ := calms onq someMap (fair q onq)
      (fun k hk => (other k (Nat.le_trans hk₀ hk)).1) told
    obtain ⟨i, hi, b⟩ := still.blocked onj someMap (fair j onj) M
      (Nat.le_trans hk₀ hM)
    have hNi : N ≤ i := Nat.le_trans hk₀ (Nat.le_trans hM hi)
    have pci := pcN i hNi
    rcases b with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, active⟩ | ⟨h, _⟩
    · rw [pci] at h; cases h
    · rw [pci] at h; cases h
    · rw [pci] at h; cases h
    · have a := (active q (waiting i hNi)).1
      rw [(inv_at c run i).act q, calm i hi] at a
      cases a
    · rw [pci] at h; cases h
  · rw [h] at hold₀; cases hold₀

/-- A strongly fair group of steps of `p` that is enabled again and again is taken. -/
theorem Still.not_strong {p : Processor} {n : Nat} (still : Still c run p n)
    {group : Action → Prop} (only : ∀ a, group a → actor a = some p)
    (fair : Temporal.strong (IvyTlb.begun c) step group run)
    (often : ∀ k, n ≤ k → ∃ j, k ≤ j ∧ Temporal.enabled step group (stateAt c run j)) : False := by
  obtain ⟨j, hj, t⟩ := fair (fun k => by
    obtain ⟨j, hj, e⟩ := often (max n k) (Nat.le_max_left n k)
    exact ⟨j, Nat.le_trans (Nat.le_max_right n k) hj, e⟩) n
  exact still j hj (moves_of_taken only t)

theorem progresses (someMap : ∃ m, c.maps m = true)
    (fair : ∀ p, c.processors p = true → FairFor c run p) {p : Processor}
    (hp : c.processors p = true) (n : Nat) : ∃ k, n ≤ k ∧ progress p (stateAt c run k) := by
  apply Classical.byContradiction
  intro never
  obtain ⟨N, hN, still⟩ := rests (c := c) (run := run) (p := p) (n := n)
    fun k hk pr => never ⟨k, hk, pr⟩
  have view := still.view
  have on : ∀ k, (stateAt c run k).started = true ∧
      (stateAt c run k).processors p = true := fun k =>
    ⟨(static_at c run k).1, by rw [(static_at c run k).2.1]; exact hp⟩
  obtain ⟨_, boots, locks, responds⟩ := fair p hp
  have holding : ∀ l, holdsP l = true → (stateAt c run N).pc p = l → False := by
    intro l hl e
    obtain ⟨k, hk, free⟩ := lock_free someMap fair ((stateAt c run N).writepmap p) N
    have h := (inv_at c run k).lock p (by rw [(view k hk).pc, e]; exact hl)
    rw [(view k hk).writes, free] at h
    cases h
  obtain ⟨k₀, hk₀, b⟩ := still.blocked hp someMap (fair p hp) N (Nat.le_refl N)
  rcases b with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [(view k₀ hk₀).pc] at h
  · obtain ⟨m, hm⟩ := someMap
    refine still.not_strong (fun a ⟨m, e⟩ => by rw [e]; rfl) boots fun k hk => ?_
    obtain ⟨j, hj, free⟩ := lock_free ⟨m, hm⟩ fair m k
    have pcj := (view j (Nat.le_trans hk hj)).pc.trans h
    exact ⟨j, hj, enabled_of (on j).1 (on j).2 (.bootProcessor p m) rfl ⟨m, rfl⟩
      (.inl (by simp [move, pcj, (static_at c run j).2.2, hm, free, goto, set]))⟩
  · refine still.not_strong (fun a e => by rw [e]; rfl) locks fun k hk => ?_
    obtain ⟨j, hj, free⟩ := lock_free someMap fair ((stateAt c run N).writepmap p) k
    have pcj := (view j (Nat.le_trans hk hj)).pc.trans h
    have wj := (view j (Nat.le_trans hk hj)).writes
    exact ⟨j, hj, enabled_of (on j).1 (on j).2 (.acquirePmapLock p) rfl rfl
      (.inl (by simp [move, pcj, wj, free, goto, set]))⟩
  · exact holding _ rfl h
  · exact holding _ rfl h
  · refine still.not_strong (fun a e => by rw [e]; rfl) responds fun k hk => ?_
    obtain ⟨j, hj, free⟩ := lock_free someMap fair ((stateAt c run N).userpmap p) k
    have pcj := (view j (Nat.le_trans hk hj)).pc.trans h
    have uj := (view j (Nat.le_trans hk hj)).uses
    exact ⟨j, hj, enabled_of (on j).1 (on j).2 (.acquireResponderActionLock p) rfl rfl
      (.inl (by simp [move, pcj, uj, free, goto, set]))⟩

end Fairness

/-- The four fairness groups of each processor, in one sequence. -/
def group (i : Nat) (a : Action) : Prop :=
  if i % 4 = 0 then actor a = some (i / 4)
  else if i % 4 = 1 then ∃ m, a = .bootProcessor (i / 4) m
  else if i % 4 = 2 then a = .acquirePmapLock (i / 4)
  else a = .acquireResponderActionLock (i / 4)

theorem group_zero (p : Nat) : group (4 * p) = fun a => actor a = some p := by
  funext a
  have h : 4 * p % 4 = 0 := by omega
  have d : 4 * p / 4 = p := by omega
  simp only [group, h, d, ↓reduceIte]

theorem group_one (p : Nat) : group (4 * p + 1) = fun a => ∃ m, a = .bootProcessor p m := by
  funext a
  have h : (4 * p + 1) % 4 = 1 := by omega
  have d : (4 * p + 1) / 4 = p := by omega
  simp [group, h, d]

theorem group_two (p : Nat) : group (4 * p + 2) = (· = .acquirePmapLock p) := by
  funext a
  have h : (4 * p + 2) % 4 = 2 := by omega
  have d : (4 * p + 2) / 4 = p := by omega
  simp [group, h, d]

theorem group_three (p : Nat) : group (4 * p + 3) = (· = .acquireResponderActionLock p) := by
  funext a
  have h : (4 * p + 3) % 4 = 3 := by omega
  have d : (4 * p + 3) / 4 = p := by omega
  simp [group, h, d]

/-- Some run is fair to every processor. -/
theorem fair_run (c : Choice) : ∃ run, fairly (IvyTlb.begun c) run := by
  have : Nonempty Action := ⟨.mainCheckTlb 0⟩
  obtain ⟨run, h⟩ := Temporal.strong_possible (IvyTlb.begun c) step group
  exact ⟨run, fun p _ => ⟨Temporal.weak_of_strong (group_zero p ▸ h (4 * p)),
    group_one p ▸ h (4 * p + 1), group_two p ▸ h (4 * p + 2), group_three p ▸ h (4 * p + 3)⟩⟩

theorem non_starvation.holds : non_starvation := by
  intro c _ someMap _ p hp
  exact ⟨fair_run c, fun run fair n _ => progresses someMap fair hp n⟩

end IvyTlb
