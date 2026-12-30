namespace AboveOrLow

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 100, 99, 101, 20, 19, 21]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def count_by'1 (input : (List Int) × Int) : Option Int := do
  let items : List Int := input.1
  let held'0'0 : Int := input.2
  let mut n : Int := 0
  for v'1 in items do
    let item : Int := v'1
    if ((fun (v'2 : Int) => (decide (v'2 > held'0'0))) item) then
      let v'3 ← (usize (n + 1))
      n := v'3
      pure ()
    pure ()
  return n

def count_by'2 (input : List Int) : Option Int := do
  let items : List Int := input
  let mut n : Int := 0
  for v'5 in items do
    let item : Int := v'5
    if ((fun (v'6 : Int) => ((Int.tmod v'6 2) == 0)) item) then
      let v'7 ← (usize (n + 1))
      n := v'7
      pure ()
    pure ()
  return n

def is_low (input : Int) : Option Bool := do
  let item : Int := input
  let v'10 ← (Lang.nonzero item)
  let v'11 ← (u8 (Int.tdiv 100 v'10))
  return (decide (v'11 > 20))

def count_by'3 (input : List Int) : Option Int := do
  let items : List Int := input
  let mut n : Int := 0
  for v'9 in items do
    let item : Int := v'9
    let v'12 ← is_low (item)
    if v'12 then
      let v'13 ← (usize (n + 1))
      n := v'13
      pure ()
    pure ()
  return n

/-- code: code.rs above_or_low -/
def above_or_low (input : (List Int) × Int) : Option (Int × Int) := do
  let items : List Int := input.1
  let item : Int := input.2
  let v'4 ← count_by'1 (items, item)
  let v'8 ← count_by'2 (items)
  let v'14 ← count_by'3 (items)
  let v'15 ← (usize (v'8 + v'14))
  return (v'4, v'15)

def above_or_low.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def above_or_low.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def above_or_low_never_stops : Prop := ∀ input : (List Int) × Int, above_or_low.valid input = true → (above_or_low input).isSome = true

end AboveOrLow
