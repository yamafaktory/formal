namespace TapeOpened

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4]

def Lang.take {α : Type} (xs : List α) (n : Int) : List α := xs.take n.toNat

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- Where the code refers to a value through cells, this holds the value itself. A change of it shows only in the values that a model gives. -/
structure Tape where
  cells : List Int
  moves : Int
  deriving DecidableEq, Repr, Inhabited

def Tape.fits (p : Tape) : Bool := p.cells.all (fun x0 => (u8 x0).isSome) && (u8 p.moves).isSome

/-- code: code.rs Tape.opened -/
def Tape_opened (input : (List Int) × Int) : Option (Tape × (List Int)) := do
  let mut cells : List Int := input.1
  let moves : Int := input.2
  let v'1 : (List Int) := cells
  let v'2 : (List Int) := v'1
  cells := (Lang.take v'2 3)
  return (({ cells := cells, moves := moves } : Tape), cells)

def Tape_opened.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def Tape_opened.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def Tape_opened_never_stops : Prop := ∀ input : (List Int) × Int, Tape_opened.valid input = true → (Tape_opened input).isSome = true

end TapeOpened
