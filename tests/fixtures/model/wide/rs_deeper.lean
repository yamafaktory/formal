namespace Deeper

def Int.samples : List Int := [0, 1, -1, 2, 255, 6, 5, 7, 4, 3]

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def u32.wrap (n : Int) : Int := (n - 0) % 2 ^ 32 + 0

/-- code: code.rs deeper -/
def deeper (input : Int) : Option Int := do
  let n : Int := input
  let mut count : Int := 0
  let mut v'2 : Nat := 0
  for v'1 in (Lang.range 0 6) do
    let round : Int := v'1
    let mut v'4 : Nat := 0
    for v'3 in (Lang.range 0 5) do
      let step : Int := v'3
      for v'5 in (Lang.range 0 4) do
        let more : Int := v'5
        let v'6 ← (u32 (count + 1))
        count := v'6
        let v'7 ← (i32 (more + step))
        if (v'7 == round) then
          v'2 := 2
          break
        if ((Int.tmod count 5) == 0) then
          v'4 := 1
          break
        if (decide (count > (u32.wrap n))) then
          v'2 := 1
          break
        if (more == 2) then
          v'4 := 2
          break
        pure ()
      if v'2 == 1 then
        break
      if v'2 == 2 then
        break
      if v'4 == 1 then
        break
      if v'4 == 2 then
        v'4 := 0
        continue
      let v'8 ← (u32 (count + 3))
      count := v'8
      pure ()
    if v'2 == 1 then
      break
    if v'2 == 2 then
      v'2 := 0
      continue
    let v'9 ← (u32 (count + 2))
    count := v'9
    pure ()
  return count

def deeper.valid (input : Int) : Bool := (u8 input).isSome

def deeper.inputs : List Int := [0, 1]

def deeper_never_stops : Prop := ∀ input : Int, deeper.valid input = true → (deeper input).isSome = true

end Deeper
