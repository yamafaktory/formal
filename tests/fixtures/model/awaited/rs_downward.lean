namespace Downward

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs downward -/
def downward (input : Int) : Option Int := do
  let n : Int := input
  if (n == 0) then
    return 1
  let v'1 ← downward ((Int.tdiv n 3))
  let v'2 ← (u8 (v'1 + 1))
  return v'2
partial_fixpoint

def downward.valid (input : Int) : Bool := (u8 input).isSome

def downward.inputs : List Int := [0, 1]

def downward_never_stops : Prop := ∀ input : Int, downward.valid input = true → (downward input).isSome = true

end Downward
