namespace Counter

structure State where
  count : Nat

inductive Action where
  | twice
  | add (n : Nat)

def Action.samples : List Action := [.twice, .add 1, .add 2]

def init : State := ⟨0⟩

def step (s : State) : Action → State
  | .twice => ⟨s.count + 2⟩
  | .add n => ⟨s.count + 2 * n⟩

def even (s : State) : Prop := s.count % 2 = 0

end Counter
