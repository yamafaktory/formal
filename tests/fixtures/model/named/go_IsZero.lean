namespace IsZero

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def Lang.cut {α : Type} (xs : List α) (a b : Int) : Option (List α) :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ Int.ofNat xs.length then some ((xs.take b.toNat).drop a.toNat) else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def Digits_Trimmed (input : List Int) : Option (List Int) := do
  let d : List Int := input
  for v'1 in (Lang.numbered d) do
    let i : Int := v'1.1
    let digit : Int := v'1.2
    if (digit != 0) then
      let v'2 ← (Lang.cut d i (Int.ofNat (List.length d)))
      return v'2
    pure ()
  return []

def Digits_Same (input : (List Int) × (List Int)) : Option Bool := do
  let d : List Int := input.1
  let other : List Int := input.2
  let v'3 ← Digits_Trimmed (d)
  let v'4 ← Digits_Trimmed (other)
  let v'5 : ((List Int) × (List Int)) := (v'3, v'4)
  let a : (List Int) := v'5.1
  let b : (List Int) := v'5.2
  if ((Int.ofNat (List.length a)) != (Int.ofNat (List.length b))) then
    return false
  for v'6 in (Lang.numbered a) do
    let i : Int := v'6.1
    let v'7 ← (Lang.item a i)
    let v'8 ← (Lang.item b i)
    if (v'7 != v'8) then
      return false
    pure ()
  return true

/-- code: code.go IsZero -/
def IsZero (input : List Int) : Option Bool := do
  let b : List Int := input
  let v'9 ← Digits_Same (b, [0, 0])
  return v'9

def IsZero.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def IsZero.inputs : List (List Int) := [[0], [1]]

def IsZero_never_stops : Prop := ∀ input : List Int, IsZero.valid input = true → (IsZero input).isSome = true

end IsZero
