namespace ByBreaks

def Int.samples : List Int := [0, 1, -1, 2, 255, 4, 3, 5, 6, 100, 99, 101]

def Lang.loopFrom {β : Type} (f : β → Option (ForInStep β)) (b : β) : Option β := do
  match ← f b with
  | .done b => some b
  | .yield b => loopFrom f b
partial_fixpoint

inductive Lang.Forever where
  | forever
instance : ForIn Option Lang.Forever Unit where
  forIn _ b f := Lang.loopFrom (f ()) b

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs by_breaks -/
def by_breaks (input : Int × (List Int)) : Option (Int × Int × (Option Int)) := do
  let n : Int := input.1
  let v : List Int := input.2
  let mut i : Int := 0
  let mut v'1 : Int := (0 : Int)
  for _ in Lang.Forever.forever do
    let v'2 ← (u8 (i + 1))
    i := v'2
    if (decide (i > (Int.tmod n 5))) then
      let v'3 ← (u8 (i * 2))
      v'1 := v'3
      break
    pure ()
  let first : Int := v'1
  let mut v'4 : Int := (0 : Int)
  let mut v'5 : Nat := 0
  for _ in [()] do
    for v'6 in v do
      let x : Int := v'6
      if (decide (x > n)) then
        v'4 := x
        v'5 := 1
        break
      pure ()
    if v'5 == 1 then
      break
    if v'5 == 2 then
      v'5 := 0
      continue
    if (decide (n > 100)) then
      v'4 := 1
      break
    v'4 := 2
    pure ()
  let second : Int := v'4
  let mut v'7 : (Option Int) := (none : (Option Int))
  let mut v'8 : Nat := 0
  for _ in Lang.Forever.forever do
    for v'9 in v do
      let x : Int := v'9
      if (x == n) then
        v'7 := (some x)
        v'8 := 1
        break
      pure ()
    if v'8 == 1 then
      break
    if v'8 == 2 then
      v'8 := 0
      continue
    v'7 := none
    break
  let third : (Option Int) := v'7
  return (first, second, third)

def by_breaks.valid (input : Int × (List Int)) : Bool := (u8 input.1).isSome && input.2.length == 4 && input.2.all (fun x0 => (u8 x0).isSome)

def by_breaks.inputs : List (Int × (List Int)) := [(0, [0, 0, 0, 0]), (1, [1, 2, 3, 4]), (2, [2, 4, 6, 8]), (3, [3, 6, 9, 12]), (4, [4, 8, 12, 16])]

def by_breaks_never_stops : Prop := ∀ input : Int × (List Int), by_breaks.valid input = true → (by_breaks input).isSome = true

end ByBreaks
