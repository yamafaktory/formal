namespace Sign

def Int.samples : List Int := [0, 1, -1, 2]

/-- code: code.py sign -/
def sign (input : Int) : Option Int := do
  let x : Int := input
  let mut s : Int := default
  if (decide (x < 0)) then
    s := (-1)
    pure ()
  else
    if (x == 0) then
      s := 0
      pure ()
    else
      s := 1
      pure ()
    pure ()
  return s

def sign.inputs : List Int := [0, 1]

def sign_never_stops : Prop := ∀ input : Int, (sign input).isSome = true

end Sign
