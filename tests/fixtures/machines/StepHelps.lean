namespace StepHelps

structure State where
  n : Nat
  bad : Bool

inductive Action where
  | tick (k : Nat)
  | check

def init : State := ⟨0, false⟩

def step (s : State) : Action → State
  | .tick k => { s with n := s.n + 2 * k }
  | .check => if s.n % 2 = 1 then { s with bad := true } else s

def check_stays (s : State) : Prop := s.n % 2 = 0 ∧ (step s .check).bad = s.bad

def never_bad (s : State) : Prop := s.bad = false

end StepHelps
