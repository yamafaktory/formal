namespace TapeWrote

def Int.samples : List Int := [0, 1, -1, 2, 255, 5, 4, 6]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.oneBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- Where the code refers to a value through cells, this holds the value itself. A change of it shows only in the values that a model gives. -/
structure Tape where
  cells : List Int
  moves : Int
  deriving DecidableEq, Repr, Inhabited

def Tape.fits (p : Tape) : Bool := p.cells.all (fun x0 => (u8 x0).isSome) && (u8 p.moves).isSome

/-- code: code.rs Tape.wrote -/
def Tape_wrote (input : Tape × Int) : Option Tape := do
  let mut self : Tape := input.1
  let byte : Int := input.2
  let v'1 ← (Lang.item self.cells 0)
  self := { self with cells := (List.set self.cells (Int.toNat 0) byte) }
  let v'2 : Int := 5
  let v'3 : (List Int) := self.cells
  let v'4 : (Option Int) := (List.getLast? v'3)
  let v'5 ← v'4
  self := { self with cells := (List.set self.cells (Int.toNat ((Int.ofNat (List.length v'3)) - 1)) (Lang.oneBits v'5 v'2)) }
  let v'6 ← (u8 (self.moves + 1))
  self := { self with moves := v'6 }
  return self

def Tape_wrote.valid (input : Tape × Int) : Bool := (Tape.fits input.1) && (u8 input.2).isSome

def Tape_wrote.inputs : List (Tape × Int) := [((Tape.mk ([0]) (0)), 0), ((Tape.mk ([1]) (1)), 1)]

def Tape_wrote_never_stops : Prop := ∀ input : Tape × Int, Tape_wrote.valid input = true → (Tape_wrote input).isSome = true

end TapeWrote
