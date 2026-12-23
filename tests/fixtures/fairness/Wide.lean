import Formal.Temporal

namespace Wide

inductive Action where
  | left (n : Nat)
  | right (n : Nat)
  deriving DecidableEq

def Action.samples : List Action := [.left 1, .right 1]

structure State where
  a : Nat
  b : Nat

def depth : Nat := 550

def init : State := ⟨0, 0⟩

def step (s : State) : Action → State
  | .left n => { s with a := s.a + n }
  | .right n => { s with b := s.b + n }

def small (s : State) : Prop := s.a + s.b < 500

def climbs : Prop :=
  Temporal.eventually init step (Temporal.weak init step (fun a => a matches .left _)) (fun s => s.a ≥ 1)

end Wide
