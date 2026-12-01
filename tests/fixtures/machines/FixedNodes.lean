namespace FixedNodes
structure State where
  alive : Nat → Bool
  acting : Nat → Bool
  noted : Nat → Bool
inductive Action where
  | look (n : Nat)
  | act (n : Nat)
  | rest (n : Nat)
def init : State := ⟨fun _ => true, fun _ => false, fun _ => false⟩
def step (s : State) : Action → State
  | .look n => if s.alive ((n + 1) % 3) = false then { s with noted := fun x => if x = n then true else s.noted x } else s
  | .act n => if s.alive ((n + 1) % 3) = false then { s with acting := fun x => if x = n then true else s.acting x } else s
  | .rest n => { s with acting := fun x => if x = n then false else s.acting x }
def calm (s : State) : Prop := ∀ n, s.acting n = false
end FixedNodes
