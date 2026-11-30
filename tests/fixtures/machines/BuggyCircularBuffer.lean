namespace BuggyCircularBuffer
structure State where
  buffer : Nat → Nat
  head : Nat
  tail : Nat
  count : Nat
inductive Action where
  | put (x : Nat)
  | get
def init : State := ⟨fun _ => 0, 0, 0, 0⟩
def step (s : State) : Action → State
  | .put x => { s with buffer := fun i => if i = s.tail then x else s.buffer i, tail := (s.tail + 1) % 2, count := s.count + 1 }
  | .get => if 0 < s.count then { s with head := (s.head + 1) % 2, count := s.count - 1 } else s
def in_range (s : State) : Prop := s.head < 2 ∧ s.tail < 2
def safe (s : State) : Prop := s.count ≤ 2

end BuggyCircularBuffer
