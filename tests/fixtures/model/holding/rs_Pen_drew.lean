namespace PenDrew

def Int.samples : List Int := [0, 1, -1, 2, 255]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- Where the code refers to a value through x0, this holds the value itself. A change of it shows only in the values that a model gives. -/
structure Pen where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def Pen.fits (p : Pen) : Bool := (u8 p.x0).isSome

/-- code: code.rs Pen.drew -/
def Pen_drew (input : Pen × Int) : Option (Int × Pen) := do
  let mut self : Pen := input.1
  let more : Int := input.2
  let before : Int := self.x0
  let v'1 ← (u8 (self.x0 + more))
  self := { self with x0 := v'1 }
  return (before, self)

def Pen_drew.valid (input : Pen × Int) : Bool := (Pen.fits input.1) && (u8 input.2).isSome

def Pen_drew.inputs : List (Pen × Int) := [((Pen.mk (0)), 0), ((Pen.mk (1)), 1)]

def Pen_drew_never_stops : Prop := ∀ input : Pen × Int, Pen_drew.valid input = true → (Pen_drew input).isSome = true

end PenDrew
