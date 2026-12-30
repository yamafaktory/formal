namespace Jumps

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 4, 3, 5]

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs jumps -/
def jumps (input : (List Int) × Int) : Option (Int × Int) := do
  let xs : List Int := input.1
  let n : Int := input.2
  let mut seen : Int := 0
  let mut last : Int := 0
  let mut v'2 : Nat := 0
  for v'1 in xs do
    let x : Int := v'1
    for v'3 in (Lang.range 0 4) do
      let step : Int := v'3
      if (x == step) then
        v'2 := 2
        break
      let v'4 ← (i64 (x + step))
      if (v'4 == n) then
        v'2 := 1
        break
      let v'5 ← (i64 (seen + 1))
      seen := v'5
      pure ()
    if v'2 == 1 then
      break
    if v'2 == 2 then
      v'2 := 0
      continue
    last := x
    pure ()
  return (seen, last)

def jumps.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def jumps.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def jumps_never_stops : Prop := ∀ input : (List Int) × Int, jumps.valid input = true → (jumps input).isSome = true

end Jumps
