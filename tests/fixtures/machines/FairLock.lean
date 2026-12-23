import Formal.Temporal

namespace FairLock

inductive Place where
  | idle
  | wants
  | holds
  deriving DecidableEq

structure State where
  place : Fin 2 → Place
  locked : Bool

inductive Action where
  | ask (i : Fin 2)
  | take (i : Fin 2)
  | leave (i : Fin 2)
  | tick

def Action.samples : List Action :=
  .tick :: (List.finRange 2).flatMap fun i => [.ask i, .take i, .leave i]

def init : State := ⟨fun _ => .idle, false⟩

def move (s : State) (i : Fin 2) (p : Place) : State :=
  { s with place := fun j => if j = i then p else s.place j }

def step (s : State) : Action → State
  | .ask i => if s.place i = .idle then move s i .wants else s
  | .take i => if s.place i = .wants ∧ !s.locked then { move s i .holds with locked := true } else s
  | .leave i => if s.place i = .holds then { move s i .idle with locked := false } else s
  | .tick => s

def first (a : Action) : Prop := a = .ask 0 ∨ a = .take 0 ∨ a = .leave 0

def second (a : Action) : Prop := a = .ask 1 ∨ a = .take 1 ∨ a = .leave 1

def strong_gets_in : Prop :=
  Temporal.leadsTo init step
    (fun run => Temporal.weak init step first run ∧ Temporal.weak init step second run ∧
      Temporal.strong init step (· = .take 0) run)
    (fun s => s.place 0 = .wants) (fun s => s.place 0 = .holds)

def ticking_changes_nothing : Prop :=
  Temporal.leadsTo init step
    (fun run => Temporal.fair .tick run ∧ Temporal.strong init step (· = .take 0) run ∧
      Temporal.weak init step second run)
    (fun s => s.place 0 = .wants) (fun s => s.place 0 = .holds)

def weak_gets_in : Prop :=
  Temporal.leadsTo init step
    (fun run => Temporal.weak init step first run ∧ Temporal.weak init step second run)
    (fun s => s.place 0 = .wants) (fun s => s.place 0 = .holds)

end FairLock
