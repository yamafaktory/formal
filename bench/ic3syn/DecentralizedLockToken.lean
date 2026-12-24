namespace DecentralizedLockToken

structure State where
  message : Nat → Nat → Bool
  has_lock : Nat → Bool
inductive Action where
  | send (src dst : Nat)
  | recv (src dst : Nat)
def init : State := ⟨fun _ _ => false, fun n => decide (n = 0)⟩
def step (s : State) : Action → State
  | .send src dst => if s.has_lock src = true then
      { message := fun a b => if a = src ∧ b = dst then true else s.message a b,
        has_lock := fun a => if a = src then false else s.has_lock a } else s
  | .recv src dst => if s.message src dst = true then
      { message := fun a b => if a = src ∧ b = dst then false else s.message a b,
        has_lock := fun a => if a = dst then true else s.has_lock a } else s
def safety (s : State) : Prop := ∀ x y, s.has_lock x = true → s.has_lock y = true → x = y

end DecentralizedLockToken
