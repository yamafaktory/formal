namespace TapeFirstCell

def Int.samples : List Int := [0, 1, -1, 2, 255]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- Where the code refers to a value through cells, this holds the value itself. A change of it shows only in the values that a model gives. -/
structure Tape where
  cells : List Int
  moves : Int
  deriving DecidableEq, Repr, Inhabited

def Tape.fits (p : Tape) : Bool := p.cells.all (fun x0 => (u8 x0).isSome) && (u8 p.moves).isSome

/-- code: code.rs Tape.first_cell
Its answer can refer to a value that it changes, and the model gives that value as it is when the function returns. -/
def Tape_first_cell (input : Tape) : Option ((Option Int) × Tape) := do
  let mut self : Tape := input
  return ((List.head? self.cells), self)

def Tape_first_cell.valid (input : Tape) : Bool := (Tape.fits input)

def Tape_first_cell.inputs : List Tape := [(Tape.mk ([0]) (0)), (Tape.mk ([1]) (1))]

def Tape_first_cell_never_stops : Prop := ∀ input : Tape, Tape_first_cell.valid input = true → (Tape_first_cell input).isSome = true

end TapeFirstCell
