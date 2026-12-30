namespace Sign

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807]

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs sign -/
def sign (input : Int) : Option Int := do
  let x : Int := input
  let v'2 : Int ← if (decide (x < 0)) then
    pure (-1)
  else
    let v'1 : Int ← if (x == 0) then
      pure 0
    else
      pure 1
    pure v'1
  return v'2

def sign.valid (input : Int) : Bool := (i64 input).isSome

def sign.inputs : List Int := [0, 1]

def sign_never_stops : Prop := ∀ input : Int, sign.valid input = true → (sign input).isSome = true

end Sign
