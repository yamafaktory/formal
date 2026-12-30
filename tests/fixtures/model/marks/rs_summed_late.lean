namespace SummedLate

def Int.samples : List Int := [0, 1, -1, 2, 255]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def u32.wrap (n : Int) : Int := (n - 0) % 2 ^ 32 + 0

/-- code: code.rs summed_late -/
def summed_late (input : (List Int) × Int) : Option (Int × Int) := do
  let items : List Int := input.1
  let low : Int := input.2
  let mut total : Int := 0
  let mut last : Int := default
  for v'1 in items do
    let item : Int := v'1
    let mut part : Int := default
    if (decide (item > low)) then
      part := (u32.wrap item)
      pure ()
    else
      part := 1
      pure ()
    let v'2 ← (u32 (total + part))
    total := v'2
    pure ()
  last := (Option.getD (List.getLast? items) low)
  return (total, last)

def summed_late.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def summed_late.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def summed_late_never_stops : Prop := ∀ input : (List Int) × Int, summed_late.valid input = true → (summed_late input).isSome = true

end SummedLate
