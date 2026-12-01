namespace SortsMergedByTrue
structure State where
  vote : Nat → Nat → Bool
  done : Nat → Bool
  seen : Nat → Nat → Bool
inductive Action where
  | vote (n v : Nat)
  | see (n v : Nat)
def init : State := ⟨fun _ _ => false, fun _ => false, fun _ _ => false⟩
def step (s : State) : Action → State
  | .vote n v => if s.done n = false then { s with vote := fun x y => if x = n ∧ y = v then true else s.vote x y, done := fun x => if x = n then true else s.done x } else s
  | .see n v => if s.vote n v = true then { s with seen := fun x y => if x = n ∧ y = v then true else s.seen x y } else s
def one (s : State) : Prop := ∀ n v w, s.seen n v = true → s.seen n w = true → v = w
def odd (s : State) : Prop := ∀ n v, s.vote n v = true → n = v → s.done n = true
end SortsMergedByTrue
