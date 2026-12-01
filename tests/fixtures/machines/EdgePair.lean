namespace EdgePair
structure State where
  edge : Nat → Nat → Bool
  any : Bool
  closed : Bool
  bad : Bool
inductive Action where
  | add (a b : Nat)
  | close
  | fire
def init : State := ⟨fun _ _ => false, false, false, false⟩
open Classical in
noncomputable def step (s : State) : Action → State
  | .add a b => if s.closed = false then { s with edge := fun x y => if x = a ∧ y = b then true else s.edge x y, any := true } else s
  | .close => if ∀ a b, s.edge a b = false then { s with closed := true } else s
  | .fire => if s.any = true ∧ s.closed = true ∧ (∃ a b, s.edge a b = true) then { s with bad := true } else s
def safe (s : State) : Prop := ¬ (s.any = true ∧ ∀ a b, s.edge a b = false)
end EdgePair
