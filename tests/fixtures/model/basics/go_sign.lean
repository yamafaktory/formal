namespace Sign

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807]

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.go sign -/
def sign (input : Int) : Option Int := do
  let x : Int := input
  if (decide (x < 0)) then
    return (-1)
  else
    if (x == 0) then
      return 0
    pure ()
  return 1

def sign.valid (input : Int) : Bool := (i64 input).isSome

def sign.inputs : List Int := [0, 1]

def sign_never_stops : Prop := ∀ input : Int, sign.valid input = true → (sign input).isSome = true

end Sign
