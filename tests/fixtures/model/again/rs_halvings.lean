namespace Halvings

def Int.samples : List Int := [0, 1, -1, 2, 18446744073709551615, 3]

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def u64 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs halvings -/
def halvings (input : Int) : Option Int := do
  let n : Int := input
  if (decide (n < 2)) then
    return 0
  let v'1 ← halvings ((Int.tdiv n 2))
  let mut more : Int := v'1
  if ((Int.tmod n 2) == 1) then
    let v'2 ← (u32 (more + 1))
    more := v'2
    pure ()
  return more
partial_fixpoint

def halvings.valid (input : Int) : Bool := (u64 input).isSome

def halvings.inputs : List Int := [0, 1]

def halvings_never_stops : Prop := ∀ input : Int, halvings.valid input = true → (halvings input).isSome = true

end Halvings
