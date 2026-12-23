namespace GermanDataSmall

abbrev Node := Fin 2

abbrev Data := Fin 2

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

def step (s : State) : Action → State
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

def Action.samples : List Action :=
  [.start 0, .start 1] ++ (List.finRange 2).flatMap fun i =>
    [.store i 0, .store i 1, .sendReqS i, .sendReqE i, .recvGnt i, .sendInvAck i, .recvReq i,
      .sendInv i, .recvInvAck i, .sendGnt i]

def depth : Nat := 200

def data_prop (s : State) : Prop :=
  (s.exGntd = false → s.memData = s.auxData) ∧
    ∀ i, s.cache i ≠ .invalid → s.cacheData i = s.auxData

def transaction_consistency (s : State) : Prop := s.curCmd = .empty ↔ s.curPtr = none

def directory_accurate (s : State) : Prop := ∀ i, s.cache i ≠ .invalid → s.shrSet i = true

def exclusive_isolation (s : State) : Prop :=
  ∀ i, s.cache i = .exclusive →
    s.exGntd = true ∧ ∀ j, j ≠ i →
      s.cache j = .invalid ∧ s.chan2 j ≠ .gntS ∧ s.chan2 j ≠ .gntE ∧ s.invAck j = false

def writeback_carries_latest (s : State) : Prop :=
  ∀ i, s.invAck i = true → s.curCmd ≠ .empty → s.exGntd = true →
    s.chan3Data i = s.auxData ∧ ∀ j, j ≠ i →
      s.cache j ≠ .exclusive ∧ s.chan2 j ≠ .gntE ∧ s.invAck j = false

end GermanDataSmall
