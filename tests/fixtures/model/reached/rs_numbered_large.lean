namespace NumberedLarge

def Int.samples : List Int := [0, 1, -1, 2, 255, 250, 249, 251, 3]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs numbered_large -/
def numbered_large (input : (List Int) × Int) : Option ((List Int) × Int) := do
  let items : List Int := input.1
  let item : Int := input.2
  let mut n : Int := 250
  let mut v'1 : (List Int) := []
  for v'2 in items do
    let item'3 : Int := v'2
    let v'4 : Bool := (decide (item'3 > 2))
    if (!v'4) then
      continue
    let held : Int := v'2
    let v'5 ← (u8 (n + 2))
    n := v'5
    let v'6 ← (u8 ((Int.tdiv held 2) + item))
    let v'7 : Int := v'6
    v'1 := (v'1 ++ [v'7])
    pure ()
  let kept : (List Int) := v'1
  return (kept, n)

def numbered_large.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def numbered_large.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def numbered_large_never_stops : Prop := ∀ input : (List Int) × Int, numbered_large.valid input = true → (numbered_large input).isSome = true

end NumberedLarge
