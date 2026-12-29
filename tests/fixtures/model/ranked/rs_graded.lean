namespace Graded

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4, 7, 6, 8, 5]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Grade where
  deriving DecidableEq, Repr, Inhabited

/-- code: code.rs graded -/
def graded (input : Int) : Option Int := do
  let n : Int := input
  let v'8 : Int ← if (n == 3) then
    pure 1
  else
    let v'1 ← (u8 (3 * 7))
    let v'7 : Int ← if (n == v'1) then
      let v'2 ← (u8 (3 * 7))
      pure 2
    else
      let v'3 ← if true then
        let v'5 : Int := n
        let v'4 ← (u8 (3 * 7))
        pure (decide (v'5 > v'4))
      else
        pure false
      let v'6 : Int ← if v'3 then
        pure 3
      else
        pure 4
      pure v'6
    pure v'7
  return v'8

def graded.valid (input : Int) : Bool := (u8 input).isSome

def graded.inputs : List Int := [0, 1]

def graded_never_stops : Prop := ∀ input : Int, graded.valid input = true → (graded input).isSome = true

end Graded
