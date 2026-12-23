import Formal.Temporal

namespace TwoThreadMutex

abbrev Tid := Fin 2

inductive Thread where
  | waiting
  | holding
  | terminated
  deriving DecidableEq

structure State where
  lock : Bool
  threads : Tid → Thread

inductive Action where
  | acquire (t : Tid)
  | release (t : Tid)

def init : State := ⟨false, fun _ => .waiting⟩

def step (s : State) : Action → State
  | .acquire t =>
    if s.lock = false ∧ s.threads t = .waiting then
      ⟨true, fun x => if x = t then .holding else s.threads x⟩
    else s
  | .release t =>
    if s.threads t = .holding then
      ⟨false, fun x => if x = t then .terminated else s.threads x⟩
    else s

def Action.samples : List Action := [.acquire 0, .acquire 1, .release 0, .release 1]

def termination : Prop :=
  Temporal.eventually init step
    (fun run => Temporal.fair (Action.acquire 0) run ∧ Temporal.fair (Action.acquire 1) run ∧
      Temporal.fair (Action.release 0) run ∧ Temporal.fair (Action.release 1) run)
    (fun s => s.threads 0 = .terminated ∧ s.threads 1 = .terminated)

end TwoThreadMutex
