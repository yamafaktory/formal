import Formal.Temporal

namespace Cut

inductive Action where
  | stay
  | go

structure State where
  n : Nat

def states : Nat := 50

def depth : Nat := 1000

def init : State := ⟨0⟩

def step (s : State) : Action → State
  | .stay => s
  | .go => ⟨s.n + 1⟩

def going (a : Action) : Prop := a = .go

def climbs_weak : Prop :=
  Temporal.eventually init step (Temporal.weak init step (fun a => a matches .go)) (fun s => s.n = 1000)

def climbs_strong : Prop :=
  Temporal.eventually init step (Temporal.strong init step (fun a => a matches .go)) (fun s => s.n = 1000)

def climbs_fair : Prop :=
  Temporal.eventually init step (Temporal.fair Action.go) (fun s => s.n = 1000)

end Cut
