namespace Midpoint

def Int.samples : List Int := [0, 1, -1, 2, -2147483648, 2147483647, 3]

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

/-- code: code.rs midpoint -/
def midpoint (input : Int × Int) : Option Int := do
  let low : Int := input.1
  let high : Int := input.2
  let v'1 ← (i32 (low + high))
  let v'2 ← (i32 (Int.tdiv v'1 2))
  return v'2

def midpoint.valid (input : Int × Int) : Bool := (i32 input.1).isSome && (i32 input.2).isSome

def midpoint.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def midpoint_never_stops : Prop := ∀ input : Int × Int, midpoint.valid input = true → (midpoint input).isSome = true

end Midpoint
