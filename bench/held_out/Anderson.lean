import Formal.Temporal

namespace Anderson

abbrev Node := Nat

inductive Phase where
  | idle
  | waiting
  | critical
  deriving DecidableEq

structure State where
  n : Nat
  pc : Node → Phase
  slot : Node → Nat
  next : Nat
  may : Nat → Nat

inductive Action where
  | start (n : Nat)
  | ask (i : Node)
  | enter (i : Node)
  | leave (i : Node)

def begun (n : Nat) : State := ⟨n, fun _ => .idle, fun _ => 0, 0, fun j => if j = 0 then 1 else 0⟩

def init : State := begun 0

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .ask i =>
    if i < s.n ∧ s.pc i = .idle then
      { s with pc := fun j => if j = i then .waiting else s.pc j
               slot := fun j => if j = i then s.next else s.slot j
               next := if s.next + 1 = s.n then 0 else s.next + 1 }
    else s
  | .enter i =>
    if i < s.n ∧ s.pc i = .waiting ∧ s.may (s.slot i) = 1 then
      { s with pc := fun j => if j = i then .critical else s.pc j
               may := fun k => if k = s.slot i then 0 else s.may k }
    else s
  | .leave i =>
    if i < s.n ∧ s.pc i = .critical then
      { s with pc := fun j => if j = i then .idle else s.pc j
               may := fun k => if k = (if s.slot i + 1 = s.n then 0 else s.slot i + 1) then 1 else s.may k }
    else s

def mutual_exclusion (s : State) : Prop :=
  ∀ i j, s.pc i = .critical → s.pc j = .critical → i = j

def moves (i : Node) (a : Action) : Prop := a = .ask i ∨ a = .enter i ∨ a = .leave i

def served : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .waiting) (fun s => s.pc t = .critical)

end Anderson
