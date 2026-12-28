namespace Masked

def Int.samples : List Int := [0, 1, -1, 2, 18446744073709551615]

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def Lang.digit (n : Int) : Bool := 48 ≤ n && n ≤ 57

def Lang.lower (n : Int) : Bool := 97 ≤ n && n ≤ 122

def Lang.code (c : Char) : Int := Int.ofNat c.toNat

def Lang.toUpper (c : Char) : Char := if lower (code c) then Char.ofNat (c.toNat - 32) else c

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs masked -/
def masked (input : (List Char) × Int) : Option (List Char) := do
  let text : List Char := input.1
  let keep : Int := input.2
  let mut out : (List Char) := []
  for v'1 in (Lang.numbered text) do
    let i : Int := v'1.1
    let c : Char := v'1.2
    if ((decide (i < keep)) || (c == '-')) then
      out := (out ++ [c])
      pure ()
    else
      if (Lang.digit (Lang.code c)) then
        out := (out ++ ("#é".toList))
        pure ()
      else
        out := (out ++ [(Lang.toUpper c)])
        pure ()
      pure ()
    pure ()
  return out

def masked.valid (input : (List Char) × Int) : Bool := (usize input.2).isSome

def masked.inputs : List ((List Char) × Int) := [([], 0), (['a', '1'], 1), (("#é".toList), 1), ((("#é".toList) ++ ['a', '1']), 1)]

def masked_never_stops : Prop := ∀ input : (List Char) × Int, masked.valid input = true → (masked input).isSome = true

end Masked
