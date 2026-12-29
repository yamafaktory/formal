namespace TapeGrown

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 9, 8, 10]

def Lang.inserted {α : Type} (xs : List α) (i : Int) (x : α) : Option (List α) :=
  if 0 ≤ i ∧ i ≤ Int.ofNat xs.length then some (xs.take i.toNat ++ x :: xs.drop i.toNat)
  else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- Where the code refers to a value through cells, this holds the value itself. A change of it shows only in the values that a model gives. -/
structure Tape where
  cells : List Int
  moves : Int
  deriving DecidableEq, Repr, Inhabited

def Tape.fits (p : Tape) : Bool := p.cells.all (fun x0 => (u8 x0).isSome) && (u8 p.moves).isSome

def grow (input : (List Int) × Int) : Option (List Int) := do
  let mut cells : List Int := input.1
  let «by» : Int := input.2
  cells := (cells ++ [«by»])
  let v'1 : (List Int) := cells
  let v'2 : Int := (Int.tdiv «by» 2)
  let v'3 : (List Int) := v'1
  let v'4 ← (Lang.inserted v'3 0 v'2)
  cells := v'4
  return cells

/-- code: code.rs Tape.grown -/
def Tape_grown (input : Tape × Int) : Option (Int × Tape) := do
  let mut self : Tape := input.1
  let «by» : Int := input.2
  let v'5 ← grow (self.cells, «by»)
  self := { self with cells := v'5 }
  let v'6 ← grow (self.cells, 9)
  self := { self with cells := v'6 }
  return ((Int.ofNat (List.length self.cells)), self)

def Tape_grown.valid (input : Tape × Int) : Bool := (Tape.fits input.1) && (u8 input.2).isSome

def Tape_grown.inputs : List (Tape × Int) := [((Tape.mk ([0]) (0)), 0), ((Tape.mk ([1]) (1)), 1)]

def Tape_grown_never_stops : Prop := ∀ input : Tape × Int, Tape_grown.valid input = true → (Tape_grown input).isSome = true

end TapeGrown
