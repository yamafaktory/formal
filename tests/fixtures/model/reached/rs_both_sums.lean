namespace BothSums

def Int.samples : List Int := [0, 1, -1, 2, 255]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def u32.wrap (n : Int) : Int := (n - 0) % 2 ^ 32 + 0

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs both_sums -/
def both_sums (input : (List Int) × (List Int)) : Option (Int × Int) := do
  let items : List Int := input.1
  let other : List Int := input.2
  let v'1 : (Int × Int) := (0, 0)
  let mut sum : Int := v'1.1
  let mut same : Int := v'1.2
  for v'3 in items do
    let item : Int := v'3
    let v'4 ← (u32 (sum + (u32.wrap item)))
    sum := v'4
    pure ()
  for v'6 in items do
    let item : Int := v'6
    for v'8 in other do
      let held : Int := v'8
      if (item == held) then
        let v'9 ← (usize (same + 1))
        same := v'9
        pure ()
      pure ()
    pure ()
  return (sum, same)

def both_sums.valid (input : (List Int) × (List Int)) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && input.2.all (fun x0 => (u8 x0).isSome)

def both_sums.inputs : List ((List Int) × (List Int)) := [([0], [0]), ([1], [1])]

def both_sums_never_stops : Prop := ∀ input : (List Int) × (List Int), both_sums.valid input = true → (both_sums input).isSome = true

end BothSums
