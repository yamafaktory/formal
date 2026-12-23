import Formal.Temporal

namespace FairPair

structure Pair (α β : Type) where
  count : α
  lit : β

inductive Slot (α : Type) where
  | empty
  | full (value : α)
  deriving DecidableEq, Repr, BEq, Hashable

structure State where
  pair : Pair Nat Bool
  slot : Slot Nat

structure Small (s : State) : Prop where
  count : s.pair.count ≤ 3

inductive Action where
  | up
  | fill

def init : State := ⟨⟨0, false⟩, .empty⟩

def step (s : State) : Action → State
  | .up => if s.pair.count < 3 then { s with pair := ⟨s.pair.count + 1, s.pair.lit⟩ } else s
  | .fill => { s with slot := .full 1 }

def arrives : Prop :=
  Temporal.eventually init step (Temporal.fair Action.up) (fun s => s.pair.count = 3)

end FairPair
