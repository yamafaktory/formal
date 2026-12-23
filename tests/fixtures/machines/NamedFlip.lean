import Formal.Temporal

namespace NamedFlip

inductive Side where
  | left
  | right
  deriving DecidableEq

abbrev State := Side → Bool

inductive Action where
  | copy (side : Side)

def Action.samples : List Action := [.copy .left, .copy .right]

def step (s : State) : Action → State
  | .copy side => fun _ => s side

def agree : Prop := Temporal.stable (fun _ => True) step (fun s => ∀ a b : Side, s a = s b)

def lit : Prop := Temporal.stable (fun _ => True) step (fun s => s .left = true)

end NamedFlip
