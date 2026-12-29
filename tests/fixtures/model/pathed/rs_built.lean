namespace Built

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 3, 5, 4, 6]

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

structure Weighed where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def Weighed.fits (p : Weighed) : Bool := (u32 p.x0).isSome

structure Mark where
  deriving DecidableEq, Repr, Inhabited

structure Sealed where
  x0 : Unit
  deriving DecidableEq, Repr, Inhabited

def Weighed_of (input : Int) : Option Weighed := do
  let n : Int := input
  return ({ x0 := n } : Weighed)

def first'1 (input : Int × Mark) : Option Int := do
  let value : Int := input.1
  let _other : Mark := input.2
  return value

def Sealed_sealed (input : Unit) : Option Sealed := do
  return ({ x0 := () } : Sealed)

def Sealed_opened (input : Sealed) : Option Int := do
  let self : Sealed := input
  return 5

def Mark_unit (input : Unit) : Option Mark := do
  return ({  } : Mark)

def Mark_weight (input : Mark) : Option Int := do
  let self : Mark := input
  return 4

/-- code: code.rs built -/
def built (input : Int) : Option Int := do
  let n : Int := input
  let v'1 ← Weighed_of (n)
  let v'2 ← first'1 (v'1.x0, ({  } : Mark))
  let kept : Int := v'2
  let v'5 : Int := (Int.tdiv kept 2)
  let v'3 ← Sealed_sealed ()
  let v'4 ← Sealed_opened (v'3)
  let v'6 ← (u32 (v'5 + v'4))
  let v'7 ← Mark_unit ()
  let v'8 ← Mark_weight (v'7)
  let v'9 ← (u32 (v'6 + v'8))
  return v'9

def built.valid (input : Int) : Bool := (u32 input).isSome

def built.inputs : List Int := [0, 1]

def built_never_stops : Prop := ∀ input : Int, built.valid input = true → (built input).isSome = true

end Built
