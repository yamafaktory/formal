import Formal.Temporal

namespace WorkLog

abbrev Thread := Nat

inductive Phase where
  | ready
  | working
  | done
  deriving DecidableEq

structure State where
  n : Nat
  pc : Thread → Phase
  log : List Nat

inductive Action where
  | start (n : Nat)
  | begin (i : Thread)
  | finish (i : Thread)
  | rush (i : Thread) (note : Nat)
  | rest

def left : Phase → Nat
  | .ready => 2
  | .working => 1
  | .done => 0

def begun (n : Nat) : State := ⟨n, fun _ => .ready, []⟩

def init : State := begun 0

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .begin i =>
    if i < s.n ∧ s.pc i = .ready ∧ (∀ j, j < s.n → left (s.pc j) ≠ 1) then
      { s with pc := fun u => if u = i then .working else s.pc u }
    else s
  | .finish i =>
    if i < s.n ∧ s.pc i = .working then
      { s with pc := fun u => if u = i then .done else s.pc u }
    else s
  | .rush i note =>
    if i < s.n ∧ s.pc i = .ready then
      { s with pc := fun u => if u = i then .done else s.pc u, log := note :: s.log }
    else s
  | .rest => s

def one_works (s : State) : Prop :=
  ∀ i j, s.pc i = .working → s.pc j = .working → i = j

def moves (i : Thread) (a : Action) : Prop := a = .begin i ∨ a = .finish i ∨ ∃ note, a = .rush i note

def finishes : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .ready) (fun s => s.pc t = .done)

def finishes.measure (_ : Thread) (s : State) : Nat :=
  Temporal.total (fun u => left (s.pc u)) s.n + s.log.length

end WorkLog
