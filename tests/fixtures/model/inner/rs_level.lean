namespace Level

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 100, 99, 101]

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def shifted (input : Int) : Option Int := do
  let n : Int := input
  let v'1 ← (i64 (n + 100))
  return v'1

/-- code: code.rs level -/
def level (input : Int) : Option Int := do
  let n : Int := input
  let v'2 ← shifted (n)
  let v'3 ← (i64 (v'2 - 1))
  return v'3

def level.valid (input : Int) : Bool := (i64 input).isSome

def level.inputs : List Int := [0, 1]

def level_never_stops : Prop := ∀ input : Int, level.valid input = true → (level input).isSome = true

end Level
