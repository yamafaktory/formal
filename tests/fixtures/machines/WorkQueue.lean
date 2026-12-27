import Formal.Temporal

namespace WorkQueue

inductive Phase where
  | ready
  | done
  deriving DecidableEq

structure State where
  n : Nat
  pc : Nat → Phase
  queue : List Nat

inductive Action where
  | start (n : Nat)
  | take (i note : Nat) (tools : List Nat)
  | finish (i : Nat)

def begun (n : Nat) : State := ⟨n, fun _ => .ready, [7, 8]⟩

def init : State := begun 0

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .take i _ tools =>
    if i < s.n ∧ s.queue ≠ [] ∧ tools ≠ [] then { s with queue := s.queue.tail } else s
  | .finish i =>
    if i < s.n ∧ s.pc i = .ready ∧ s.queue = [] then
      { s with pc := fun u => if u = i then .done else s.pc u }
    else s

def moves (i : Nat) (a : Action) : Prop := (∃ note tools, a = .take i note tools) ∨ a = .finish i

def left : Phase → Nat
  | .ready => 1
  | .done => 0

def finishes : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .ready) (fun s => s.pc t = .done)

def finishes.measure (_ : Nat) (s : State) : Nat :=
  Temporal.total (fun u => left (s.pc u)) s.n + s.queue.length

end WorkQueue
