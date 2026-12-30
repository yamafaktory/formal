namespace Both

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 7, 6, 8]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def halved (input : Int) : Option Int := do
  let n : Int := input
  return (Int.tdiv n 2)

/-- code: code.rs both -/
def both (input : Int) : Option (Int × Int) := do
  let n : Int := input
  let v'1 ← halved (n)
  let v'2 : (Int × Int) := (v'1, (Int.tmod n 7))
  let a : Int := v'2.1
  let b : Int := v'2.2
  return (b, a)

def both.valid (input : Int) : Bool := (u8 input).isSome

def both.inputs : List Int := [0, 1]

def both_never_stops : Prop := ∀ input : Int, both.valid input = true → (both input).isSome = true

end Both
