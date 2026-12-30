namespace Copied

def Int.samples : List Int := [0, 1, -1, 2, 255, 3]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs copied -/
def copied (input : Int) : Option (Int × Int) := do
  let n : Int := input
  let k : Int := (Int.tdiv n 2)
  let v'2 := fun (_ : Unit) => do
    let v'1 ← (u8 (k + 1))
    return v'1
  let v'3 ← (v'2 ())
  let held : Int := v'3
  return (held, k)

def copied.valid (input : Int) : Bool := (u8 input).isSome

def copied.inputs : List Int := [0, 1]

def copied_never_stops : Prop := ∀ input : Int, copied.valid input = true → (copied input).isSome = true

end Copied
