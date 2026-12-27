import Formal.Temporal

namespace WorkOnce

abbrev Thread := Nat

inductive Phase where
  | ready
  | working
  | done
  deriving DecidableEq

structure State where
  n : Nat
  pc : Thread → Phase

inductive Action where
  | start (n : Nat)
  | begin (i : Thread)
  | finish (i : Thread)

def begun (n : Nat) : State := ⟨n, fun _ => .ready⟩

def init : State := begun 0

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .begin i =>
    if i < s.n ∧ s.pc i = .ready ∧ (∀ j, j < s.n → s.pc j ≠ .working) then
      { s with pc := fun u => if u = i then .working else s.pc u }
    else s
  | .finish i =>
    if i < s.n ∧ s.pc i = .working then
      { s with pc := fun u => if u = i then .done else s.pc u }
    else s

def one_works (s : State) : Prop :=
  ∀ i j, s.pc i = .working → s.pc j = .working → i = j

def moves (i : Thread) (a : Action) : Prop := a = .begin i ∨ a = .finish i

def finishes : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .ready) (fun s => s.pc t = .done)

def left : Phase → Nat
  | .ready => 2
  | .working => 1
  | .done => 0

def finishes.measure (_ : Thread) (s : State) : Nat :=
  Temporal.total (fun u => left (s.pc u)) s.n

end WorkOnce
