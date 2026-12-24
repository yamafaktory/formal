import Formal.Temporal

namespace Peterson

abbrev Proc := Fin 2

inductive Location where
  | a0
  | a1
  | a2
  | a3a
  | a3b
  | cs
  | a4
  deriving DecidableEq

structure State where
  flag : Proc → Bool
  turn : Proc
  pc : Proc → Location

inductive Action where
  | run (p : Proc)

def Action.samples : List Action := [.run 0, .run 1]

def other (p : Proc) : Proc := if p = 0 then 1 else 0

def init : State := ⟨fun _ => false, 0, fun _ => .a0⟩

def goto (s : State) (p : Proc) (l : Location) : Proc → Location :=
  fun q => if q = p then l else s.pc q

def step (s : State) : Action → State
  | .run p =>
    match s.pc p with
    | .a0 => { s with pc := goto s p .a1 }
    | .a1 => { s with flag := fun q => if q = p then true else s.flag q, pc := goto s p .a2 }
    | .a2 => { s with turn := other p, pc := goto s p .a3a }
    | .a3a => { s with pc := goto s p (if s.flag (other p) = true then .a3b else .cs) }
    | .a3b => { s with pc := goto s p (if s.turn = other p then .a3a else .cs) }
    | .cs => { s with pc := goto s p .a4 }
    | .a4 => { s with flag := fun q => if q = p then false else s.flag q, pc := goto s p .a0 }

def mutual_exclusion (s : State) : Prop := ¬(s.pc 0 = .cs ∧ s.pc 1 = .cs)

def first_enters : Prop :=
  Temporal.leadsTo init step
    (fun run => Temporal.weak init step (· = .run 0) run ∧ Temporal.weak init step (· = .run 1) run)
    (fun s => s.pc 0 = .a3a ∨ s.pc 0 = .a3b) (fun s => s.pc 0 = .cs)

def second_enters : Prop :=
  Temporal.leadsTo init step
    (fun run => Temporal.weak init step (· = .run 0) run ∧ Temporal.weak init step (· = .run 1) run)
    (fun s => s.pc 0 = .a3a ∨ s.pc 0 = .a3b) (fun s => s.pc 1 = .cs)

end Peterson
