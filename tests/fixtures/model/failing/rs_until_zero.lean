namespace UntilZero

def Int.samples : List Int := [0, 1, -1, 2, 255]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs until_zero -/
def until_zero (input : List Int) : Option ((Option (List Int)) × Int) := do
  let items : List Int := input
  let mut met : Int := 0
  let mut v'1 : (List Int) := []
  let mut v'2 : (Option Unit) := none
  for v'3 in items do
    let item : Int := v'3
    let v'4 ← (u8 (met + 1))
    met := v'4
    let v'5 : (Option Int) ← if (item == 0) then
      pure none
    else
      pure (some item)
    let v'6 : (Option Int) := v'5
    if (Option.isNone v'6) then
      v'2 := (some ())
      break
    let some v'7 := v'6 | break
    v'1 := (v'1 ++ [v'7])
    pure ()
  let held : (Option (List Int)) := (if (Option.isSome v'2) then none else (some v'1))
  return (held, met)

def until_zero.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def until_zero.inputs : List (List Int) := [[0], [1]]

def until_zero_never_stops : Prop := ∀ input : List Int, until_zero.valid input = true → (until_zero input).isSome = true

end UntilZero
