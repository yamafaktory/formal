namespace HalvedLate

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 7, 6, 8]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs halved_late -/
def halved_late (input : Int × Bool) : Option Int := do
  let n : Int := input.1
  let on : Bool := input.2
  let mut held : Int := default
  if on then
    held := (Int.tdiv n 2)
    pure ()
  else
    held := 7
    pure ()
  return held

def halved_late.valid (input : Int × Bool) : Bool := (u8 input.1).isSome

def halved_late.inputs : List (Int × Bool) := [(0, false), (1, true)]

def halved_late_never_stops : Prop := ∀ input : Int × Bool, halved_late.valid input = true → (halved_late input).isSome = true

end HalvedLate
