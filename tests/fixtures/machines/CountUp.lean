import Formal.Temporal

namespace CountUp

abbrev State := Fin 20

inductive Action where
  | inc

def step (s : State) : Action → State
  | .inc => if h : s.val + 1 < 20 then ⟨s.val + 1, h⟩ else s

def done (s : State) : Prop := s.val = 19

def settles : Prop := Temporal.stable (fun s => s.val = 0) step done

end CountUp
