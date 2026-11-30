namespace RicartAgrawala
structure State where
  requested : Nat → Nat → Bool
  replied : Nat → Nat → Bool
  holds : Nat → Bool
inductive Action where
  | request (a b : Nat)
  | reply (a b : Nat)
  | leave (a : Nat)
  | enter (a : Nat)
def init : State := ⟨fun _ _ => false, fun _ _ => false, fun _ => false⟩
open Classical in
noncomputable def step (s : State) : Action → State
  | .request a b => if a ≠ b ∧ s.requested a b = false then { s with requested := fun x y => if x = a ∧ y = b then true else s.requested x y } else s
  | .reply a b => if a ≠ b ∧ s.replied a b = false ∧ s.holds b = false ∧ s.replied b a = false ∧ s.requested a b = true then
      { s with requested := fun x y => if x = a ∧ y = b then false else s.requested x y, replied := fun x y => if x = a ∧ y = b then true else s.replied x y } else s
  | .leave a => if s.holds a = true then { s with holds := fun x => if x = a then false else s.holds x, replied := fun x y => if x = a then false else s.replied x y } else s
  | .enter a => if ∀ n, n ≠ a → s.replied a n = true then { s with holds := fun x => if x = a then true else s.holds x } else s
def mutex (s : State) : Prop := ∀ a b, s.holds a = true → s.holds b = true → a = b
def one_way (s : State) : Prop := ∀ a b, a ≠ b → ¬(s.replied a b = true ∧ s.replied b a = true)
def all_replied (s : State) : Prop := ∀ a b, a ≠ b → s.holds a = true → s.replied a b = true
end RicartAgrawala
