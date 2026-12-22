namespace Lock

structure State where
  holds : Nat → Bool
  free : Bool

inductive Action where
  | take (n : Nat)
  | drop (n : Nat)

def Action.samples : List Action := [.take 1, .take 2, .drop 1, .drop 2]

def init : State := { holds := fun _ => false, free := true }

def step (s : State) : Action → State
  | .take n => if s.free then { holds := fun m => m == n || s.holds m, free := false } else s
  | .drop n => if s.holds n then { holds := fun m => m != n && s.holds m, free := true } else s

def one (s : State) : Prop := ∀ a b, s.holds a = true → s.holds b = true → a = b

def none (s : State) : Prop := s.free = true → ∀ a, s.holds a = false

end Lock
