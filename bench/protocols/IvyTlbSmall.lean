namespace IvyTlbSmall

abbrev Processor := Fin 2
abbrev PMap := Fin 2
abbrev PageEntry := Fin 2

inductive Location where
  | boot
  | mainCheck
  | mainChoose
  | mainHandleInterrupt
  | initiatorDeactivate
  | initiatorLockPmap
  | initiatorForSend
  | initiatorCheckCpuPmap
  | initiatorLockAction
  | initiatorSetActionNeeded
  | initiatorUnlockAction
  | initiatorInterrupt
  | initiatorWaitForQuiescence
  | initiatorUpdateEntry
  | initiatorMaybeRefreshOwnTlb
  | initiatorUnlockPmap
  | initiatorReactivate
  | responderCheck
  | responderDeactivate
  | responderLockAction
  | responderRefreshTlb
  | responderClearActionNeeded
  | responderUnlockAction
  | responderReactivate
  deriving DecidableEq

structure State where
  started : Bool
  processors : Processor → Bool
  maps : PMap → Bool
  booted : List Processor
  pc : Processor → Location
  userpmap : Processor → PMap
  writepmap : Processor → PMap
  actionlock : Processor → Bool
  actionneeded : Processor → Bool
  active : Processor → Bool
  interrupt : Processor → Bool
  currentcpu : Processor → Processor
  plock : PMap → Bool
  tlb : Processor → PageEntry
  pentry : PMap → PageEntry
  todo : Processor → List Processor
  error : Bool

structure Choice where
  processors : Processor → Bool
  maps : PMap → Bool
  userpmap : Processor → PMap
  writepmap : Processor → PMap
  currentcpu : Processor → Processor
  tlb : Processor → PageEntry
  pentry : PMap → PageEntry

inductive Action where
  | start (c : Choice)
  | bootProcessor (p : Processor) (m : PMap)
  | mainCheckTlb (p : Processor)
  | chooseInitiator (p : Processor)
  | skipInitiator (p : Processor)
  | handleInterrupt (p : Processor)
  | beginShootdown (p : Processor) (m : PMap)
  | acquirePmapLock (p : Processor)
  | selectShootdownCpu (p cpu : Processor)
  | exitShootdownCpuLoop (p : Processor)
  | checkCpuPmap (p : Processor)
  | acquireActionLockForCpu (p : Processor)
  | setActionNeeded (p : Processor)
  | unlockActionForCpu (p : Processor)
  | interruptCpu (p : Processor)
  | waitForCpuQuiescence (p cpu : Processor)
  | exitQuiescenceLoop (p : Processor)
  | updatePageEntry (p : Processor) (e : PageEntry)
  | maybeRefreshOwnTlb (p : Processor)
  | unlockPmap (p : Processor)
  | reactivateInitiator (p : Processor)
  | checkActionNeeded (p : Processor)
  | deactivateResponder (p : Processor)
  | acquireResponderActionLock (p : Processor)
  | refreshTlbFromPmap (p : Processor)
  | clearActionNeeded (p : Processor)
  | unlockResponderAction (p : Processor)
  | reactivateResponder (p : Processor)

def set {α β : Type} [DecidableEq α] (f : α → β) (i : α) (v : β) : α → β :=
  fun j => if j = i then v else f j

def begun (c : Choice) : State where
  started := true
  processors := c.processors
  maps := c.maps
  booted := []
  pc := fun _ => .boot
  userpmap := c.userpmap
  writepmap := c.writepmap
  actionlock := fun _ => false
  actionneeded := fun _ => false
  active := fun _ => true
  interrupt := fun _ => false
  currentcpu := c.currentcpu
  plock := fun _ => false
  tlb := c.tlb
  pentry := c.pentry
  todo := fun _ => []
  error := false

def init : State :=
  { begun ⟨fun _ => false, fun _ => false, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      fun _ => 0⟩ with started := false }

def goto (s : State) (p : Processor) (l : Location) : State := { s with pc := set s.pc p l }

def others (s : State) (p : Processor) : List Processor := s.booted.filter (· ≠ p)

def move (s : State) : Action → State
  | .start _ => s
  | .bootProcessor p m =>
    if s.pc p = .boot ∧ s.maps m ∧ !s.plock m then
      { goto s p .mainCheck with
        booted := p :: s.booted
        userpmap := set s.userpmap p m
        tlb := set s.tlb p (s.pentry m) }
    else s
  | .mainCheckTlb p =>
    if s.pc p = .mainCheck then
      { goto s p .mainChoose with error := s.error || s.tlb p != s.pentry (s.userpmap p) }
    else s
  | .chooseInitiator p =>
    if s.pc p = .mainChoose then goto s p .initiatorDeactivate else s
  | .skipInitiator p =>
    if s.pc p = .mainChoose then goto s p .mainHandleInterrupt else s
  | .handleInterrupt p =>
    if s.pc p = .mainHandleInterrupt then
      { goto s p (if s.interrupt p then .responderCheck else .mainCheck) with
        interrupt := set s.interrupt p false }
    else s
  | .beginShootdown p m =>
    if s.pc p = .initiatorDeactivate ∧ s.maps m then
      { goto s p .initiatorLockPmap with
        active := set s.active p false
        writepmap := set s.writepmap p m }
    else s
  | .acquirePmapLock p =>
    if s.pc p = .initiatorLockPmap ∧ !s.plock (s.writepmap p) then
      { goto s p .initiatorForSend with
        plock := set s.plock (s.writepmap p) true
        todo := set s.todo p (others s p) }
    else s
  | .selectShootdownCpu p cpu =>
    if s.pc p = .initiatorForSend ∧ cpu ∈ s.todo p then
      { goto s p .initiatorCheckCpuPmap with
        currentcpu := set s.currentcpu p cpu
        todo := set s.todo p ((s.todo p).filter (· ≠ cpu)) }
    else s
  | .exitShootdownCpuLoop p =>
    if s.pc p = .initiatorForSend ∧ s.todo p = [] then
      { goto s p .initiatorWaitForQuiescence with todo := set s.todo p (others s p) }
    else s
  | .checkCpuPmap p =>
    if s.pc p = .initiatorCheckCpuPmap then
      goto s p (if s.userpmap (s.currentcpu p) = s.writepmap p then .initiatorLockAction
        else .initiatorForSend)
    else s
  | .acquireActionLockForCpu p =>
    if s.pc p = .initiatorLockAction ∧ !s.actionlock (s.currentcpu p) then
      { goto s p .initiatorSetActionNeeded with
        actionlock := set s.actionlock (s.currentcpu p) true }
    else s
  | .setActionNeeded p =>
    if s.pc p = .initiatorSetActionNeeded then
      { goto s p .initiatorUnlockAction with
        actionneeded := set s.actionneeded (s.currentcpu p) true }
    else s
  | .unlockActionForCpu p =>
    if s.pc p = .initiatorUnlockAction then
      { goto s p .initiatorInterrupt with
        actionlock := set s.actionlock (s.currentcpu p) false
        error := s.error || !s.actionlock (s.currentcpu p) }
    else s
  | .interruptCpu p =>
    if s.pc p = .initiatorInterrupt then
      { goto s p .initiatorForSend with interrupt := set s.interrupt (s.currentcpu p) true }
    else s
  | .waitForCpuQuiescence p cpu =>
    if s.pc p = .initiatorWaitForQuiescence ∧ cpu ∈ s.todo p ∧
        (!s.active cpu ∨ s.userpmap cpu ≠ s.writepmap p) then
      { s with todo := set s.todo p ((s.todo p).filter (· ≠ cpu)) }
    else s
  | .exitQuiescenceLoop p =>
    if s.pc p = .initiatorWaitForQuiescence ∧ s.todo p = [] then goto s p .initiatorUpdateEntry
    else s
  | .updatePageEntry p e =>
    if s.pc p = .initiatorUpdateEntry then
      { goto s p .initiatorMaybeRefreshOwnTlb with pentry := set s.pentry (s.writepmap p) e }
    else s
  | .maybeRefreshOwnTlb p =>
    if s.pc p = .initiatorMaybeRefreshOwnTlb then
      { goto s p .initiatorUnlockPmap with
        tlb := if s.userpmap p = s.writepmap p then set s.tlb p (s.pentry (s.writepmap p))
          else s.tlb }
    else s
  | .unlockPmap p =>
    if s.pc p = .initiatorUnlockPmap then
      { goto s p .initiatorReactivate with
        plock := set s.plock (s.writepmap p) false
        error := s.error || !s.plock (s.writepmap p) }
    else s
  | .reactivateInitiator p =>
    if s.pc p = .initiatorReactivate then
      { goto s p .mainHandleInterrupt with active := set s.active p true }
    else s
  | .checkActionNeeded p =>
    if s.pc p = .responderCheck then
      goto s p (if s.actionneeded p then .responderDeactivate else .mainCheck)
    else s
  | .deactivateResponder p =>
    if s.pc p = .responderDeactivate then
      { goto s p .responderLockAction with active := set s.active p false }
    else s
  | .acquireResponderActionLock p =>
    if s.pc p = .responderLockAction ∧ !s.plock (s.userpmap p) then
      { goto s p .responderRefreshTlb with
        actionlock := set s.actionlock p true
        error := s.error || s.actionlock p }
    else s
  | .refreshTlbFromPmap p =>
    if s.pc p = .responderRefreshTlb then
      { goto s p .responderClearActionNeeded with tlb := set s.tlb p (s.pentry (s.userpmap p)) }
    else s
  | .clearActionNeeded p =>
    if s.pc p = .responderClearActionNeeded then
      { goto s p .responderUnlockAction with actionneeded := set s.actionneeded p false }
    else s
  | .unlockResponderAction p =>
    if s.pc p = .responderUnlockAction then
      { goto s p .responderReactivate with
        actionlock := set s.actionlock p false
        error := s.error || !s.actionlock p }
    else s
  | .reactivateResponder p =>
    if s.pc p = .responderReactivate then
      { goto s p .responderCheck with active := set s.active p true }
    else s

def actor : Action → Option Processor
  | .start _ => none
  | .bootProcessor p _ | .mainCheckTlb p | .chooseInitiator p | .skipInitiator p
  | .handleInterrupt p | .beginShootdown p _ | .acquirePmapLock p | .selectShootdownCpu p _
  | .exitShootdownCpuLoop p | .checkCpuPmap p | .acquireActionLockForCpu p | .setActionNeeded p
  | .unlockActionForCpu p | .interruptCpu p | .waitForCpuQuiescence p _ | .exitQuiescenceLoop p
  | .updatePageEntry p _ | .maybeRefreshOwnTlb p | .unlockPmap p | .reactivateInitiator p
  | .checkActionNeeded p | .deactivateResponder p | .acquireResponderActionLock p
  | .refreshTlbFromPmap p | .clearActionNeeded p | .unlockResponderAction p
  | .reactivateResponder p => some p

def step (s : State) (a : Action) : State :=
  match a, actor a with
  | .start c, _ => if s.started then s else begun c
  | a, some p => if s.started ∧ s.processors p then move s a else s
  | _, none => s

def no_error (s : State) : Prop := s.error = false

def Action.samples : List Action :=
  .start ⟨fun _ => true, fun _ => true, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ ::
  (List.finRange 2).flatMap fun p =>
    [.mainCheckTlb p, .chooseInitiator p, .skipInitiator p, .handleInterrupt p, .acquirePmapLock p,
      .exitShootdownCpuLoop p, .checkCpuPmap p, .acquireActionLockForCpu p, .setActionNeeded p,
      .unlockActionForCpu p, .interruptCpu p, .exitQuiescenceLoop p, .maybeRefreshOwnTlb p,
      .unlockPmap p, .reactivateInitiator p, .checkActionNeeded p, .deactivateResponder p,
      .acquireResponderActionLock p, .refreshTlbFromPmap p, .clearActionNeeded p,
      .unlockResponderAction p, .reactivateResponder p] ++
    (List.finRange 2).flatMap fun x =>
      [.bootProcessor p x, .beginShootdown p x, .selectShootdownCpu p x, .waitForCpuQuiescence p x,
        .updatePageEntry p x]

end IvyTlbSmall
