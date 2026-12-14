import Formal.Temporal

namespace FairClimb

inductive Action where
  | up
  | stay
  | toggle

structure State where
  level : Nat
  flag : Bool

def init : State := ⟨0, false⟩

def step (s : State) : Action → State
  | .up => { s with level := min (s.level + 1) 3 }
  | .stay => s
  | .toggle => { s with flag := !s.flag }

def reaches : Prop :=
  Temporal.eventually init step (Temporal.fair Action.up) (fun s => s.level = 3)

def top_follows : Prop :=
  Temporal.leadsTo init step (Temporal.fair Action.up) (fun s => s.flag = true)
    (fun s => s.level = 3)

end FairClimb
