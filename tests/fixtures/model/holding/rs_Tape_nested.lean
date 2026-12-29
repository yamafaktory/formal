namespace TapeNested

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 9, 8, 10]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- Where the code refers to a value through cells, this holds the value itself. A change of it shows only in the values that a model gives. -/
structure Tape where
  cells : List Int
  moves : Int
  deriving DecidableEq, Repr, Inhabited

def Tape.fits (p : Tape) : Bool := p.cells.all (fun x0 => (u8 x0).isSome) && (u8 p.moves).isSome

/-- code: code.rs Tape.nested -/
def Tape_nested (input : Tape) : Option (Tape × Tape) := do
  let mut self : Tape := input
  let v'1 ← (u8 (self.moves + 2))
  self := { self with moves := v'1 }
  return (({ cells := self.cells, moves := 9 } : Tape), self)

def Tape_nested.valid (input : Tape) : Bool := (Tape.fits input)

def Tape_nested.inputs : List Tape := [(Tape.mk ([0]) (0)), (Tape.mk ([1]) (1))]

def Tape_nested_never_stops : Prop := ∀ input : Tape, Tape_nested.valid input = true → (Tape_nested input).isSome = true

end TapeNested
