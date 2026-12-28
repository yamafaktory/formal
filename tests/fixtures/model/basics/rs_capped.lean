namespace Capped

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 40, 39, 41, 7, 6, 8, 3, 4]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def i64.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

def sign (input : Int) : Option Int := do
  let x : Int := input
  let v'10 : Int ← if (decide (x < 0)) then
    pure (-1)
  else
    let v'9 : Int ← if (x == 0) then
      pure 0
    else
      pure 1
    pure v'9
  return v'10

def capped.run (input : (List Int) × Int) : Option (Option Int) := do
  let xs : List Int := input.1
  let cap : Int := input.2
  let mut out : Int := 0
  for v'1 in (Lang.range 0 (Int.ofNat (List.length xs))) do
    let i : Int := v'1
    let v'2 ← (Lang.item xs i)
    let v'7 ← if (!(decide (v'2 < 0))) then
      let v'4 : Int := out
      let v'3 ← (Lang.item xs i)
      let v'5 ← (Lang.nonzero v'3)
      let v'6 ← (i64 (Int.tdiv v'4 v'5))
      pure (decide (v'6 > 40))
    else
      pure true
    if v'7 then
      continue
    let v'8 ← (Lang.item xs i)
    let v'11 ← sign (cap)
    let v'12 ← (i64 (v'8 * v'11))
    let v'13 ← (i64 (out + v'12))
    out := v'13
    if (decide (out > cap)) then
      return none
    pure ()
  let v'15 : Int ← if (out != 7) then
    pure out
  else
    let v'14 ← (Lang.item xs 0)
    pure (i64.wrap (v'14 * 3))
  let r : Int := v'15
  return (some r)

/-- code: code.rs capped -/
def capped (input : (List Int) × Int) : List (Option Int) := (capped.run input).toList

def capped.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def capped.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def capped_never_stops : Prop := ∀ input : (List Int) × Int, capped.valid input = true → (capped.run input).isSome = true

end Capped
