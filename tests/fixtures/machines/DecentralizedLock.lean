namespace DecentralizedLock
structure State where
  has : Nat → Bool
  msg : Nat → Nat → Bool
  epoch : Nat → Nat
inductive Action where
  | take (y t : Nat)
  | release (x y t : Nat)
def init : State := ⟨fun x => x == 0, fun _ _ => false, fun _ => 0⟩
def step (s : State) : Action → State
  | .take y t => if s.msg y t = true ∧ s.epoch y < t then { s with has := fun x => if x = y then true else s.has x, epoch := fun x => if x = y then t else s.epoch x } else s
  | .release x y t => if s.has x = true ∧ s.epoch x < t then { s with has := fun z => if z = x then false else s.has z, msg := fun a b => if a = y ∧ b = t then true else s.msg a b } else s
def mutex (s : State) : Prop := ∀ x y, s.has x = true → s.has y = true → x = y
def manual_1 (s : State) : Prop := ∀ x y a b, x ≠ y → ¬ ((s.has x = true ∨ (s.msg x a = true ∧ s.epoch x < a)) ∧ (s.has y = true ∨ (s.msg y b = true ∧ s.epoch y < b)))
def manual_2 (s : State) : Prop := ∀ x a, ¬ (s.has x = true ∧ s.msg x a = true ∧ s.epoch x < a)
def manual_3 (s : State) : Prop := ∀ y a b, ¬ (a ≠ b ∧ s.msg y a = true ∧ s.msg y b = true ∧ s.epoch y < a ∧ s.epoch y < b)
end DecentralizedLock
