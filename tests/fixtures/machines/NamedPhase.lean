import Formal.Temporal

namespace NamedPhase

inductive Side where
  | left
  | right

inductive Phase where
  | idle
  | busy
  deriving DecidableEq

abbrev State := Side → Phase

inductive Action where
  | copy (side : Side)

def Action.samples : List Action := [.copy .left, .copy .right]

def step (s : State) : Action → State
  | .copy side => fun _ => s side

def agree : Prop := Temporal.stable (fun _ => True) step (fun s => s .left = s .right)

def lit : Prop := Temporal.stable (fun _ => True) step (fun s => s .left = .busy)

end NamedPhase
