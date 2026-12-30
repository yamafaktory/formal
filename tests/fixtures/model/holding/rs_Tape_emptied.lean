namespace TapeEmptied

def Int.samples : List Int := [0, 1, -1, 2, 255]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- Where the code refers to a value through cells, this holds the value itself. A change of it shows only in the values that a model gives. -/
structure Tape where
  cells : List Int
  moves : Int
  deriving DecidableEq, Repr, Inhabited

def Tape.fits (p : Tape) : Bool := p.cells.all (fun x0 => (u8 x0).isSome) && (u8 p.moves).isSome

/-- code: code.rs Tape.emptied -/
def Tape_emptied (input : Tape) : Option ((List Int) × Tape) := do
  let mut self : Tape := input
  self := { self with moves := 0 }
  let v'1 : (List Int) := self.cells
  self := { self with cells := ([] : (List Int)) }
  return (v'1, self)

def Tape_emptied.valid (input : Tape) : Bool := (Tape.fits input)

def Tape_emptied.inputs : List Tape := [(Tape.mk ([0]) (0)), (Tape.mk ([1]) (1))]

def Tape_emptied_never_stops : Prop := ∀ input : Tape, Tape_emptied.valid input = true → (Tape_emptied input).isSome = true

end TapeEmptied
