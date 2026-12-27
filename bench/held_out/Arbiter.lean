import Formal.Temporal

namespace Arbiter

abbrev Node := Nat

inductive Phase where
  | idle
  | waiting
  | critical
  deriving DecidableEq

structure State where
  n : Nat
  pc : Node → Phase
  turn : Nat

inductive Action where
  | start (n : Nat)
  | ask (i : Node)
  | enter (i : Node)
  | leave (i : Node)
  | pass (i : Node)

def begun (n : Nat) : State := ⟨n, fun _ => .idle, 0⟩

def init : State := begun 0

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .ask i => if i < s.n ∧ s.pc i = .idle then { s with pc := fun j => if j = i then .waiting else s.pc j } else s
  | .enter i =>
    if i < s.n ∧ s.pc i = .waiting ∧ s.turn = i then { s with pc := fun j => if j = i then .critical else s.pc j } else s
  | .leave i =>
    if i < s.n ∧ s.pc i = .critical then
      { s with pc := fun j => if j = i then .idle else s.pc j
               turn := if s.turn + 1 = s.n then 0 else s.turn + 1 }
    else s
  | .pass i => if i < s.n ∧ s.pc i = .idle ∧ s.turn = i then { s with turn := if s.turn + 1 = s.n then 0 else s.turn + 1 } else s

def mutual_exclusion (s : State) : Prop :=
  ∀ i j, s.pc i = .critical → s.pc j = .critical → i = j

def moves (i : Node) (a : Action) : Prop := a = .ask i ∨ a = .enter i ∨ a = .leave i ∨ a = .pass i

def served : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .waiting) (fun s => s.pc t = .critical)

end Arbiter
