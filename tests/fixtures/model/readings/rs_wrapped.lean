namespace Wrapped

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807]

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs wrapped -/
def wrapped (input : Int) : Option Int := do
  let n : Int := input
  let held : Int := n
  let v'1 ← (i64 (held + 1))
  return v'1

def wrapped.valid (input : Int) : Bool := (i64 input).isSome

def wrapped.inputs : List Int := [0, 1]

def wrapped_never_stops : Prop := ∀ input : Int, wrapped.valid input = true → (wrapped input).isSome = true

end Wrapped
