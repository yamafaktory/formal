namespace UnguardedSets
structure State where
  p : Nat → Bool
  q : Nat → Bool
  any : Bool
  np : Bool
  nq : Bool
  bad : Bool
inductive Action where
  | addP (n : Nat)
  | addQ (n : Nat)
  | noP
  | noQ
  | fire
def init : State := ⟨fun _ => false, fun _ => false, false, false, false, false⟩
open Classical in
noncomputable def step (s : State) : Action → State
  | .addP n => if s.np = false then { s with p := fun x => if x = n then true else s.p x, any := true } else s
  | .addQ n => if s.nq = false then { s with q := fun x => if x = n then true else s.q x, any := true } else s
  | .noP => if ∀ n, s.p n = false then { s with np := true } else s
  | .noQ => if ∀ n, s.q n = false then { s with nq := true } else s
  | .fire => if s.any = true ∧ s.np = true ∧ s.nq = true then { s with bad := true } else s
def safe (s : State) : Prop := s.bad = false
end UnguardedSets
