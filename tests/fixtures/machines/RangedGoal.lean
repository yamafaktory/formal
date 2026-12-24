import Formal.Temporal

namespace RangedGoal

structure State where
  n : Nat

inductive Action where
  | inc
  | stay

def init : State := ⟨0⟩

def step (s : State) : Action → State
  | .inc => if s.n < 5 then ⟨s.n + 1⟩ else s
  | .stay => s

def reaches : Prop :=
  Temporal.reachable init step (fun s => ∃ l, 2 ≤ l ∧ l ≤ s.n ∧ l = 4)

def settles : Prop :=
  Temporal.eventually init step (Temporal.fair .inc) (fun s => ∃ l, 2 ≤ l ∧ l ≤ s.n ∧ l = 4)

def avoids (s : State) : Prop := ∀ i, 1 ≤ i → i < s.n → i ≠ 3

end RangedGoal
