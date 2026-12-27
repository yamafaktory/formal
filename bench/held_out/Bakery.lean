import Formal.Temporal

namespace Bakery

abbrev Node := Nat

inductive Phase where
  | idle
  | waiting
  | critical
  deriving DecidableEq

structure State where
  n : Nat
  pc : Node → Phase
  number : Node → Nat

inductive Action where
  | start (n : Nat)
  | ask (i : Node)
  | enter (i : Node)
  | leave (i : Node)

def begun (n : Nat) : State := ⟨n, fun _ => .idle, fun _ => 0⟩

def init : State := begun 0

def most (f : Node → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => max (f k) (most f k)

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .ask i =>
    if i < s.n ∧ s.pc i = .idle then
      { s with pc := fun j => if j = i then .waiting else s.pc j
               number := fun j => if j = i then most s.number s.n + 1 else s.number j }
    else s
  | .enter i =>
    if i < s.n ∧ s.pc i = .waiting ∧ ∀ j, j < s.n → s.number j = 0 ∨ s.number i ≤ s.number j then
      { s with pc := fun j => if j = i then .critical else s.pc j }
    else s
  | .leave i =>
    if i < s.n ∧ s.pc i = .critical then
      { s with pc := fun j => if j = i then .idle else s.pc j
               number := fun j => if j = i then 0 else s.number j }
    else s

def mutual_exclusion (s : State) : Prop :=
  ∀ i j, s.pc i = .critical → s.pc j = .critical → i = j

def moves (i : Node) (a : Action) : Prop := a = .ask i ∨ a = .enter i ∨ a = .leave i

def served : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .waiting) (fun s => s.pc t = .critical)

end Bakery
