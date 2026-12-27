import Formal.Temporal

namespace Clh

abbrev Node := Nat

inductive Phase where
  | idle
  | waiting
  | critical
  deriving DecidableEq

structure State where
  n : Nat
  pc : Node → Phase
  mine : Node → Nat
  pred : Node → Nat
  tail : Nat
  locked : Nat → Nat

inductive Action where
  | start (n : Nat)
  | ask (i : Node)
  | enter (i : Node)
  | leave (i : Node)

def begun (n : Nat) : State := ⟨n, fun _ => .idle, fun i => i + 1, fun _ => 0, 0, fun _ => 0⟩

def init : State := begun 0

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .ask i =>
    if i < s.n ∧ s.pc i = .idle then
      { s with pc := fun j => if j = i then .waiting else s.pc j
               pred := fun j => if j = i then s.tail else s.pred j
               tail := s.mine i
               locked := fun k => if k = s.mine i then 1 else s.locked k }
    else s
  | .enter i =>
    if i < s.n ∧ s.pc i = .waiting ∧ s.locked (s.pred i) = 0 then
      { s with pc := fun j => if j = i then .critical else s.pc j }
    else s
  | .leave i =>
    if i < s.n ∧ s.pc i = .critical then
      { s with pc := fun j => if j = i then .idle else s.pc j
               mine := fun j => if j = i then s.pred i else s.mine j
               locked := fun k => if k = s.mine i then 0 else s.locked k }
    else s

def mutual_exclusion (s : State) : Prop :=
  ∀ i j, s.pc i = .critical → s.pc j = .critical → i = j

def moves (i : Node) (a : Action) : Prop := a = .ask i ∨ a = .enter i ∨ a = .leave i

def served : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .waiting) (fun s => s.pc t = .critical)

end Clh
