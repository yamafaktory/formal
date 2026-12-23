import Formal.Temporal

namespace FairGrid

structure State where
  x : Nat
  y : Nat
  up : Bool

inductive Action where
  | right
  | climb
  | flip

def init : State := ⟨0, 0, false⟩

def step (s : State) : Action → State
  | .right => if s.x < 34 ∧ s.up = false then { s with x := s.x + 1 } else s
  | .climb => if s.y < 34 then { s with y := s.y + 1, up := false } else { s with up := true }
  | .flip => { s with up := !s.up }

def depth : Nat := 100

def arrives : Prop :=
  Temporal.eventually init step (Temporal.fair Action.climb) (fun s => s.y = 34)

end FairGrid
