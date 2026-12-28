namespace Rising

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.count {α : Type} (xs : List α) : Int := Int.ofNat xs.length

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs rising -/
def rising (input : List Int) : Option (Bool × Int × Int) := do
  let items : List Int := input
  let v'1 : (Int × Int) := (0, 0)
  let mut last : Int := v'1.1
  let mut met : Int := v'1.2
  let mut v'2 : Bool := true
  for v'3 in items do
    let item : Int := v'3
    let up : Bool := (decide (item ≥ last))
    last := item
    let v'4 : Bool := up
    if (v'4) then
      continue
    v'2 := false
    break
    pure ()
  let held : Bool := v'2
  let mut v'5 : (List Int) := []
  for v'6 in items do
    let item : Int := v'6
    let v'7 ← (u8 (met + 1))
    met := v'7
    let v'8 : Bool := (decide (item > met))
    if (!v'8) then
      continue
    v'5 := (v'5 ++ [v'6])
    pure ()
  let counted : Int := (Lang.count v'5)
  return (held, last, counted)

def rising.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def rising.inputs : List (List Int) := [[0], [1]]

def rising_never_stops : Prop := ∀ input : List Int, rising.valid input = true → (rising input).isSome = true

end Rising
