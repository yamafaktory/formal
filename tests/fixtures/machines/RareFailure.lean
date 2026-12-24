namespace RareFailure

structure State where
  a : Fin 12
  b : Fin 12
  c : Fin 31

inductive Action where
  | up
  | side

def init : State := ⟨0, 0, 0⟩

def step (s : State) : Action → State
  | .up => { s with a := s.a + 1, c := if s.c = 30 then 30 else s.c + 1 }
  | .side => { s with b := s.b + s.a, c := if s.c = 30 then 30 else 0 }

def low (s : State) : Prop := s.a.val * s.b.val ≤ 121

def rare (s : State) : Prop := s.c ≠ 30

end RareFailure
