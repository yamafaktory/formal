import Formal.Temporal

namespace DieHard
structure State where
  big : Nat
  small : Nat
inductive Action where
  | fillSmall
  | fillBig
  | emptySmall
  | emptyBig
  | smallToBig
  | bigToSmall
def init : State := ⟨0, 0⟩
def step (s : State) : Action → State
  | .fillSmall => { s with small := 3 }
  | .fillBig => { s with big := 5 }
  | .emptySmall => { s with small := 0 }
  | .emptyBig => { s with big := 0 }
  | .smallToBig => let b := if s.big + s.small < 5 then s.big + s.small else 5; ⟨b, s.small - (b - s.big)⟩
  | .bigToSmall => let m := if s.big + s.small < 3 then s.big + s.small else 3; ⟨s.big - (m - s.small), m⟩
def typeOK (s : State) : Prop := s.small ≤ 3 ∧ s.big ≤ 5
def solved : Prop := Temporal.reachable init step (fun s => s.big = 4)

end DieHard
