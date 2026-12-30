namespace Prefix

def Int.samples : List Int := [0, 1, -1, 2, 255]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

/-- code: code.rs prefix -/
def prefix' (input : Int × Int) : Option Int := do
  let «noncomputable» : Int := input.1
  let «omit» : Int := input.2
  return (u8.wrap («noncomputable» - «omit»))

def prefix'.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def prefix'.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def prefix'_never_stops : Prop := ∀ input : Int × Int, prefix'.valid input = true → (prefix' input).isSome = true

end Prefix
