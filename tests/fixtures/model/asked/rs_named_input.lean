namespace NamedInput

def Int.samples : List Int := [0, 1, -1, 2, 255]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs named_input -/
def named_input (input : (Int × Int) × Int) : Option (Int × Int × Int) := do
  let other : Int := input.2
  let input : Int × Int := input.1
  return (input.1, input.2, other)

def named_input.valid (input : (Int × Int) × Int) : Bool := (u8 input.1.1).isSome && (u8 input.1.2).isSome && (u8 input.2).isSome

def named_input.inputs : List ((Int × Int) × Int) := [((0, 0), 0), ((1, 1), 1)]

def named_input_never_stops : Prop := ∀ input : (Int × Int) × Int, named_input.valid input = true → (named_input input).isSome = true

end NamedInput
