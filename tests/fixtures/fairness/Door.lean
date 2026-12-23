import Formal.Temporal

namespace Door

inductive Action where
  | turn
  | enter
  deriving DecidableEq

structure State where
  opened : Bool
  inside : Bool

def init : State := ⟨false, false⟩

def step (s : State) : Action → State
  | .turn => if s.inside then s else { s with opened := !s.opened }
  | .enter => if s.opened then { s with inside := true } else s

def entering (a : Action) : Prop := a = .enter

def weak_is_enough : Prop :=
  Temporal.eventually init step
    (fun run => Temporal.weak init step (· = .turn) run ∧ Temporal.weak init step entering run)
    (fun s => s.inside = true)

def strong_is_enough : Prop :=
  Temporal.eventually init step
    (fun run => Temporal.weak init step (· = .turn) run ∧ Temporal.strong init step entering run)
    (fun s => s.inside = true)

def turning_is_needed : Prop :=
  Temporal.eventually init step (Temporal.strong init step entering) (fun s => s.inside = true)

end Door
