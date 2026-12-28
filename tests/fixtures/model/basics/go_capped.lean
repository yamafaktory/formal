namespace Capped

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 40, 39, 41]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def i64.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

def sign (input : Int) : Option Int := do
  let x : Int := input
  if (decide (x < 0)) then
    return (-1)
  else
    if (x == 0) then
      return 0
    pure ()
  return 1

/-- code: code.go capped -/
def capped (input : (List Int) × Int) : Option Int := do
  let xs : List Int := input.1
  let cap : Int := input.2
  let mut out : Int := 0
  for v'1 in (Lang.range 0 (Int.ofNat (List.length xs))) do
    let mut i : Int := v'1
    let v'2 ← (Lang.item xs i)
    let v'6 ← if (!(decide (v'2 < 0))) then
      let v'4 : Int := out
      let v'3 ← (Lang.item xs i)
      let v'5 ← (Lang.nonzero v'3)
      pure (decide ((i64.wrap (Int.tdiv v'4 v'5)) > 40))
    else
      pure true
    if v'6 then
      continue
    let v'7 ← (Lang.item xs i)
    let v'8 ← sign (cap)
    out := (i64.wrap (out + (i64.wrap (v'7 * v'8))))
    if (decide (out > cap)) then
      return cap
    pure ()
  return out

def capped.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def capped.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def capped_never_stops : Prop := ∀ input : (List Int) × Int, capped.valid input = true → (capped input).isSome = true

end Capped
