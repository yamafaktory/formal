import Formal.Temporal

open Temporal

def checked : Nat := 3

def follows (n : Nat) : Nat := n

namespace FairNames

def b : Bool := true

def s : Nat := 3

structure Side where
  count : Nat
  last : Option Bool

structure State where
  left : Side
  right : Side

inductive Action where
  | send (n : Bool)
  | idle

def Action.samples : List Action := [.send true, .send false, .idle]

def init : State := ⟨⟨0, none⟩, ⟨0, none⟩⟩

def move (side : Side) (n : Bool) : Side :=
  if side.count < checked then ⟨follows (side.count + 1), some n⟩ else side

def step (state : State) : Action → State
  | .send false => { state with left := move state.left false }
  | .send true => { state with right := move state.right true }
  | .idle => state

def arrives : Prop :=
  Temporal.eventually init step (Temporal.fair (Action.send b)) (fun state => state.right.count = s)

end FairNames
