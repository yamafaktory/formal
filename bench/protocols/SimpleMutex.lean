namespace SimpleMutex

abbrev Proc := Fin 2

inductive Location where
  | a
  | b
  | cs
  | done
  deriving DecidableEq

structure State where
  trying : Proc → Bool
  pc : Proc → Location

inductive Action where
  | run (p : Proc)

def Action.samples : List Action := [.run 0, .run 1]

def other (p : Proc) : Proc := if p = 0 then 1 else 0

def init : State := ⟨fun _ => false, fun _ => .a⟩

def goto (s : State) (p : Proc) (l : Location) : Proc → Location :=
  fun q => if q = p then l else s.pc q

def step (s : State) : Action → State
  | .run p =>
    match s.pc p with
    | .a => ⟨fun q => if q = p then true else s.trying q, goto s p .b⟩
    | .b => if s.trying (other p) = false then { s with pc := goto s p .cs } else s
    | .cs => { s with pc := goto s p .done }
    | .done => s

def mutual_exclusion (s : State) : Prop := ¬(s.pc 0 = .cs ∧ s.pc 1 = .cs)

def inductive_invariant (s : State) : Prop :=
  ∀ p, ((s.pc p = .b ∨ s.pc p = .cs) → s.trying p = true) ∧
    (s.pc p = .cs → s.pc (other p) ≠ .cs)

def preserved : Prop := ∀ s a, inductive_invariant s → inductive_invariant (step s a)

end SimpleMutex
