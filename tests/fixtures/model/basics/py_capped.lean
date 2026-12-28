namespace Capped

def Int.samples : List Int := [0, 1, -1, 2, 40, 39, 41, 7, 6, 8]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

def sign (input : Int) : Option Int := do
  let x : Int := input
  let mut s : Int := default
  if (decide (x < 0)) then
    s := (-1)
    pure ()
  else
    if (x == 0) then
      s := 0
      pure ()
    else
      s := 1
      pure ()
    pure ()
  return s

/-- code: code.py capped -/
def capped (input : (List Int) × Int) : Option Int := do
  let xs : List Int := input.1
  let cap : Int := input.2
  let mut out : Int := 0
  for v'1 in (Lang.range 0 (Int.ofNat (List.length xs))) do
    let i : Int := v'1
    let v'2 ← (Lang.item xs (if i < 0 then i + Int.ofNat (List.length xs) else i))
    let v'6 ← if (!(decide (v'2 < 0))) then
      let v'4 : Int := out
      let v'3 ← (Lang.item xs (if i < 0 then i + Int.ofNat (List.length xs) else i))
      let v'5 ← (Lang.nonzero v'3)
      pure (decide ((Int.fdiv v'4 v'5) > 40))
    else
      pure true
    if v'6 then
      continue
    let v'7 ← (Lang.item xs (if i < 0 then i + Int.ofNat (List.length xs) else i))
    let v'8 ← sign (cap)
    out := (out + (v'7 * v'8))
    if (decide (out > cap)) then
      return cap
    pure ()
  let v'10 : Int ← if (out != 7) then
    pure out
  else
    let v'9 ← (Lang.item xs (if (-1) < 0 then (-1) + Int.ofNat (List.length xs) else (-1)))
    pure v'9
  return v'10

def capped.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def capped_never_stops : Prop := ∀ input : (List Int) × Int, (capped input).isSome = true

end Capped
