namespace UnguardedEdge
structure State where
  edge : Nat → Nat → Bool
  any : Nat → Bool
  bad : Bool
inductive Action where
  | add (a b : Nat)
  | fire (b : Nat)
def init : State := ⟨fun _ _ => false, fun _ => false, false⟩
open Classical in
noncomputable def step (s : State) : Action → State
  | .add a b => { s with edge := fun x y => if x = a ∧ y = b then true else s.edge x y, any := fun y => if y = b then true else s.any y }
  | .fire b => if s.any b = true ∧ (∀ a, s.edge a b = false) then { s with bad := true } else s
def safe (s : State) : Prop := s.bad = false
end UnguardedEdge
