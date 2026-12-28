namespace Attempt

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 3, 4]

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def attempt.run (input : (Option Int) × Int) : Option (Option Int) := do
  let x : Option Int := input.1
  let y : Int := input.2
  let v'1 : (Option Int) := x
  if (Option.isNone v'1) then
    return none
  let v : Int := (Option.getD v'1 default)
  let v'2 : (Option Int) := (i64 (v + y))
  if (Option.isNone v'2) then
    return none
  let w : Int := (Option.getD v'2 default)
  let v'3 : (Option Int) ← if (w == 3) then
    pure none
  else
    pure (some w)
  return v'3

/-- code: code.rs attempt -/
def attempt (input : (Option Int) × Int) : List (Option Int) := (attempt.run input).toList

def attempt.valid (input : (Option Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def attempt.inputs : List ((Option Int) × Int) := [(some 0, 0), (some 1, 1)]

def attempt_never_stops : Prop := ∀ input : (Option Int) × Int, attempt.valid input = true → (attempt.run input).isSome = true

end Attempt
