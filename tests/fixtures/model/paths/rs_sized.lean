namespace Sized

def Int.samples : List Int := [0, 1, -1, 2, 255, 3]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

structure Unit' (T : Type) where
  size : Int
  kind : Unit
  deriving DecidableEq, Repr, Inhabited

def Unit'.fits {T : Type} (fitsT : T → Bool) (p : Unit' T) : Bool := (u8 p.size).isSome

def Unit_twice'1 (input : Unit' (List Char)) : Option Int := do
  let self : Unit' (List Char) := input
  return (u8.wrap (self.size * 2))

def Unit_twice'2 (input : Unit' Int) : Option Int := do
  let self : Unit' Int := input
  return (u8.wrap (self.size * 2))

def Unit_new'3 (input : Int) : Option (Unit' (List Char)) := do
  let size : Int := input
  return ({ size := size, kind := () } : (Unit' (List Char)))

def Unit_new'4 (input : Int) : Option (Unit' Int) := do
  let size : Int := input
  return ({ size := size, kind := () } : (Unit' Int))

/-- code: code.rs sized -/
def sized (input : Int) : Option Int := do
  let n : Int := input
  let v'1 ← Unit_new'3 (n)
  let held : (Unit' (List Char)) := v'1
  let v'2 ← Unit_new'4 ((Int.tdiv n 2))
  let other : (Unit' Int) := v'2
  let v'3 ← Unit_twice'1 (held)
  let v'5 : Int := (Int.tdiv v'3 2)
  let v'4 ← Unit_twice'2 (other)
  let v'6 ← (u8 (v'5 + (Int.tdiv v'4 2)))
  return v'6

def sized.valid (input : Int) : Bool := (u8 input).isSome

def sized.inputs : List Int := [0, 1]

def sized_never_stops : Prop := ∀ input : Int, sized.valid input = true → (sized input).isSome = true

end Sized
