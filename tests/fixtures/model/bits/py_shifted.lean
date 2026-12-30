namespace Shifted

def Int.samples : List Int := [0, 1, -1, 2]

def Lang.amount (n : Int) : Option Int := if n < 0 then none else some n

/-- code: code.py shifted -/
def shifted (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let «by» : Int := input.2
  let v'1 ← (Lang.amount «by»)
  return (a >>> (Int.toNat v'1))

def shifted.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def shifted_never_stops : Prop := ∀ input : Int × Int, (shifted input).isSome = true

end Shifted
