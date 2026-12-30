namespace TapeEnded

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

/-- Where the code refers to a value through cells, this holds the value itself. A change of it shows only in the values that a model gives. -/
structure Tape where
  cells : List Int
  moves : Int
  deriving DecidableEq, Repr, Inhabited

def Tape.fits (p : Tape) : Bool := p.cells.all (fun x0 => (u8 x0).isSome) && (u8 p.moves).isSome

/-- code: code.rs Tape.ended -/
def Tape_ended (input : Tape) : Option Int := do
  let mut self : Tape := input
  self := { self with cells := (self.cells ++ [3]) }
  let v'1 ← (usize ((Int.ofNat (List.length self.cells)) + (usize.wrap self.moves)))
  return v'1

def Tape_ended.valid (input : Tape) : Bool := (Tape.fits input)

def Tape_ended.inputs : List Tape := [(Tape.mk ([0]) (0)), (Tape.mk ([1]) (1))]

def Tape_ended_never_stops : Prop := ∀ input : Tape, Tape_ended.valid input = true → (Tape_ended input).isSome = true

end TapeEnded
