import Formal.Temporal

namespace Lock

structure State where
  holder : Option Nat
  waiting : Nat

inductive Action where
  | request
  | acquire

def init : State := ⟨none, 0⟩

def step (s : State) : Action → State
  | .request => { s with waiting := if s.waiting < 3 then s.waiting + 1 else 3 }
  | .acquire => if 5 < s.waiting ∧ s.holder = none then ⟨some 1, s.waiting - 1⟩ else s

def all_wait : Prop := Temporal.reachable init step (fun s => s.waiting = 3)

def some_one_holds : Prop := Temporal.reachable init step (fun s => s.holder = some 1)

end Lock
