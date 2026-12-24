namespace Firewall

structure State where
  started : Bool
  internal : Nat → Bool
  sent : Nat → Nat → Bool
  allowed_in : Nat → Bool
inductive Action where
  | place (n : Nat)
  | start
  | sendFromInternal (src dst : Nat)
  | sendToInternal (src dst : Nat)
def init : State := ⟨false, fun _ => false, fun _ _ => false, fun _ => false⟩
def step (s : State) : Action → State
  | .place n => if s.started = false then
      { s with internal := fun a => if a = n then true else s.internal a } else s
  | .start => { s with started := true }
  | .sendFromInternal src dst =>
      if s.started = true ∧ s.internal src = true ∧ s.internal dst = false then
      { s with sent := fun a b => if a = src ∧ b = dst then true else s.sent a b,
               allowed_in := fun a => if a = dst then true else s.allowed_in a } else s
  | .sendToInternal src dst =>
      if s.started = true ∧ s.internal src = false ∧ s.internal dst = true ∧
        s.allowed_in src = true then
      { s with sent := fun a b => if a = src ∧ b = dst then true else s.sent a b } else s
def safety (s : State) : Prop :=
  ∀ n d, s.sent n d = true → s.internal d = true → ∃ i, s.internal i = true ∧ s.sent i n = true

end Firewall
