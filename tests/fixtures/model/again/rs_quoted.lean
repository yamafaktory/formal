namespace Quoted

def Int.samples : List Int := [0, 1, -1, 2, 255, 39, 38, 40, 92, 91, 93]

def Lang.isAscii (c : Int) : Bool := decide (c < 128)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs quoted -/
def quoted (input : Int) : Option Bool := do
  let c : Int := input
  let v'2 : Bool ← if (c == 39) then
    pure false
  else
    let v'1 : Bool ← if (c == 92) then
      pure false
    else
      pure (Lang.isAscii c)
    pure v'1
  return v'2

def quoted.valid (input : Int) : Bool := (u8 input).isSome

def quoted.inputs : List Int := [0, 1]

def quoted_never_stops : Prop := ∀ input : Int, quoted.valid input = true → (quoted input).isSome = true

end Quoted
