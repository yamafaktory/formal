namespace GermanRefines

abbrev Node := Nat

abbrev Data := Nat

inductive CacheState where
  | invalid
  | shared
  | exclusive
  deriving DecidableEq

inductive Request where
  | empty
  | reqS
  | reqE
  deriving DecidableEq

inductive Reply where
  | empty
  | inv
  | gntS
  | gntE
  deriving DecidableEq

structure State where
  started : Bool
  cache : Node → CacheState
  cacheData : Node → Option Data
  chan1 : Node → Request
  chan2 : Node → Reply
  chan2Data : Node → Option Data
  invAck : Node → Bool
  chan3Data : Node → Option Data
  invSet : Node → Bool
  shrSet : Node → Bool
  exGntd : Bool
  curCmd : Request
  curPtr : Option Node
  memData : Option Data
  auxData : Option Data

inductive Action where
  | start (d : Data)
  | store (i : Node) (d : Data)
  | sendReqS (i : Node)
  | sendReqE (i : Node)
  | recvGnt (i : Node)
  | sendInvAck (i : Node)
  | recvReq (i : Node)
  | sendInv (i : Node)
  | recvInvAck (i : Node)
  | sendGnt (i : Node)

def init : State :=
  ⟨false, fun _ => .invalid, fun _ => none, fun _ => .empty, fun _ => .empty, fun _ => none,
    fun _ => false, fun _ => none, fun _ => false, fun _ => false, false, .empty, none, none, none⟩

open Classical in
noncomputable def step (s : State) : Action → State
  | .start d =>
    if s.started = false then { s with started := true, memData := some d, auxData := some d } else s
  | .store i d =>
    if s.cache i = .exclusive then
      { s with
        cacheData := fun x => if x = i then some d else s.cacheData x
        auxData := some d }
    else s
  | .sendReqS i =>
    if s.started = true ∧ s.chan1 i = .empty ∧ s.cache i = .invalid then
      { s with chan1 := fun x => if x = i then .reqS else s.chan1 x }
    else s
  | .sendReqE i =>
    if s.started = true ∧ s.chan1 i = .empty ∧ s.cache i ≠ .exclusive then
      { s with chan1 := fun x => if x = i then .reqE else s.chan1 x }
    else s
  | .recvGnt i =>
    if s.chan2 i = .gntS ∨ s.chan2 i = .gntE then
      { s with
        cache := fun x => if x = i then (if s.chan2 i = .gntS then .shared else .exclusive)
          else s.cache x
        cacheData := fun x => if x = i then s.chan2Data i else s.cacheData x
        chan2 := fun x => if x = i then .empty else s.chan2 x
        chan2Data := fun x => if x = i then none else s.chan2Data x }
    else s
  | .sendInvAck i =>
    if s.chan2 i = .inv ∧ s.invAck i = false then
      { s with
        chan2 := fun x => if x = i then .empty else s.chan2 x
        chan2Data := fun x => if x = i then none else s.chan2Data x
        invAck := fun x => if x = i then true else s.invAck x
        chan3Data := fun x => if x = i then (if s.cache i = .exclusive then s.cacheData i else none)
          else s.chan3Data x
        cache := fun x => if x = i then .invalid else s.cache x
        cacheData := fun x => if x = i then none else s.cacheData x }
    else s
  | .recvReq i =>
    if s.curCmd = .empty ∧ s.chan1 i ≠ .empty then
      { s with
        curCmd := s.chan1 i
        curPtr := some i
        chan1 := fun x => if x = i then .empty else s.chan1 x
        invSet := s.shrSet }
    else s
  | .sendInv i =>
    if s.chan2 i = .empty ∧ s.invSet i = true ∧
        (s.curCmd = .reqE ∨ (s.curCmd = .reqS ∧ s.exGntd = true)) then
      { s with
        chan2 := fun x => if x = i then .inv else s.chan2 x
        invSet := fun x => if x = i then false else s.invSet x }
    else s
  | .recvInvAck i =>
    if s.invAck i = true ∧ s.curCmd ≠ .empty then
      if s.exGntd = true then
        { s with
          shrSet := fun x => if x = i then false else s.shrSet x
          exGntd := false
          memData := s.chan3Data i
          invAck := fun x => if x = i then false else s.invAck x
          chan3Data := fun x => if x = i then none else s.chan3Data x }
      else
        { s with
          shrSet := fun x => if x = i then false else s.shrSet x
          invAck := fun x => if x = i then false else s.invAck x }
    else s
  | .sendGnt i =>
    if s.curCmd ≠ .empty ∧ s.curPtr = some i ∧ s.chan2 i = .empty ∧ s.exGntd = false ∧
        (s.curCmd = .reqE → ∀ j, s.shrSet j = false) then
      { s with
        chan2 := fun x => if x = i then (if s.curCmd = .reqS then .gntS else .gntE) else s.chan2 x
        chan2Data := fun x => if x = i then s.memData else s.chan2Data x
        shrSet := fun x => if x = i then true else s.shrSet x
        exGntd := decide (s.curCmd = .reqE)
        curCmd := .empty
        curPtr := none }
    else s

structure Control where
  cache : Node → CacheState
  chan1 : Node → Request
  chan2 : Node → Reply
  chan3 : Node → Bool
  invSet : Node → Bool
  shrSet : Node → Bool
  exGntd : Bool
  curCmd : Request
  curPtr : Option Node

def Control.init : Control :=
  ⟨fun _ => .invalid, fun _ => .empty, fun _ => .empty, fun _ => false, fun _ => false,
    fun _ => false, false, .empty, none⟩

def set {α : Type} (f : Node → α) (i : Node) (value : α) : Node → α :=
  fun x => if x = i then value else f x

def Control.sendReq (c d : Control) (i : Node) : Prop :=
  c.chan1 i = .empty ∧
    ((c.cache i = .invalid ∧ d = { c with chan1 := set c.chan1 i .reqS }) ∨
      ((c.cache i = .invalid ∨ c.cache i = .shared) ∧ d = { c with chan1 := set c.chan1 i .reqE }))

def Control.recvReq (c d : Control) (i : Node) : Prop :=
  c.curCmd = .empty ∧ c.chan1 i ≠ .empty ∧
    d = { c with
      curCmd := c.chan1 i, curPtr := some i, chan1 := set c.chan1 i .empty, invSet := c.shrSet }

def Control.sendInv (c d : Control) (i : Node) : Prop :=
  c.chan2 i = .empty ∧ c.invSet i = true ∧
    (c.curCmd = .reqE ∨ (c.curCmd = .reqS ∧ c.exGntd = true)) ∧
    d = { c with chan2 := set c.chan2 i .inv, invSet := set c.invSet i false }

def Control.sendInvAck (c d : Control) (i : Node) : Prop :=
  c.chan2 i = .inv ∧ c.chan3 i = false ∧
    d = { c with
      chan2 := set c.chan2 i .empty, chan3 := set c.chan3 i true, cache := set c.cache i .invalid }

def Control.recvInvAck (c d : Control) (i : Node) : Prop :=
  c.chan3 i = true ∧ c.curCmd ≠ .empty ∧
    d = { c with chan3 := set c.chan3 i false, shrSet := set c.shrSet i false, exGntd := false }

def Control.sendGnt (c d : Control) (i : Node) : Prop :=
  c.curCmd ≠ .empty ∧ c.curPtr = some i ∧ c.chan2 i = .empty ∧ c.exGntd = false ∧
    (c.curCmd = .reqE → ∀ j, c.shrSet j = false) ∧
    d = { c with
      chan2 := set c.chan2 i (if c.curCmd = .reqS then .gntS else .gntE)
      shrSet := set c.shrSet i true
      exGntd := decide (c.curCmd = .reqE)
      curCmd := .empty
      curPtr := none }

def Control.recvGnt (c d : Control) (i : Node) : Prop :=
  (c.chan2 i = .gntS ∨ c.chan2 i = .gntE) ∧
    d = { c with
      cache := set c.cache i (if c.chan2 i = .gntS then .shared else .exclusive)
      chan2 := set c.chan2 i .empty }

def Control.next (c d : Control) : Prop :=
  ∃ i, c.sendReq d i ∨ c.recvReq d i ∨ c.sendInv d i ∨ c.sendInvAck d i ∨ c.recvInvAck d i ∨
    c.sendGnt d i ∨ c.recvGnt d i

def view (s : State) : Control :=
  ⟨s.cache, s.chan1, s.chan2, s.invAck, s.invSet, s.shrSet, s.exGntd, s.curCmd, s.curPtr⟩

def refines (s : State) : Prop :=
  (s.started = false → view s = Control.init) ∧
    ∀ a, view (step s a) = view s ∨ (view s).next (view (step s a))

end GermanRefines
