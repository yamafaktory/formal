namespace TwoTaken

def Int.samples : List Int := [0, 1, -1, 2, 255]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

/-- code: code.rs two_taken -/
def two_taken (input : (List Int) × Int) : Option (Int × (List Int)) := do
  let mut items : List Int := input.1
  let count : Int := input.2
  let mut items'1 : (List Int) := items
  let v'2 : (List Int) := items'1
  let v'3 : (Option Int) := (List.getLast? v'2)
  items'1 := (List.dropLast v'2)
  let v'4 ← if (Option.isSome v'3) then
    let a : Int := (Option.getD v'3 default)
    let v'5 ← if (decide (a > count)) then
      let v'6 : (List Int) := items'1
      let v'7 : (Option Int) := (List.getLast? v'6)
      items'1 := (List.dropLast v'6)
      pure ((Option.isSome v'7), v'7)
    else
      pure (false, default)
    pure (v'5.1, v'5.2)
  else
    pure (false, default)
  if v'4.1 then
    let a : Int := (Option.getD v'3 default)
    let b : Int := (Option.getD v'4.2 default)
    return ((u8.wrap (a - b)), items'1)
  return (0, items'1)

def two_taken.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def two_taken.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def two_taken_never_stops : Prop := ∀ input : (List Int) × Int, two_taken.valid input = true → (two_taken input).isSome = true

end TwoTaken
