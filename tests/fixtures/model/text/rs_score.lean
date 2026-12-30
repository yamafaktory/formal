namespace Score

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.utf8 (text : List Char) : List Int :=
  text.flatMap fun c =>
    let n := c.toNat
    let last (k : Nat) : Int := Int.ofNat (128 + n / 64 ^ k % 64)
    if n < 128 then [Int.ofNat n]
    else if n < 2048 then [Int.ofNat (192 + n / 64), last 0]
    else if n < 65536 then [Int.ofNat (224 + n / 4096), last 1, last 0]
    else [Int.ofNat (240 + n / 262144), last 2, last 1, last 0]

def Lang.seek {α : Type} [BEq α] (part : List α) : List α → Nat → Option Nat
  | [], n => if part.isEmpty then some n else none
  | x :: xs, n => if part.isPrefixOf (x :: xs) then some n else seek part xs (n + 1)

def Lang.holds {α : Type} [BEq α] (xs part : List α) : Bool := (seek part xs 0).isSome

def Lang.code (c : Char) : Int := Int.ofNat c.toNat

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def u32.wrap (n : Int) : Int := (n - 0) % 2 ^ 32 + 0

/-- code: code.rs score -/
def score (input : Char × (List Char)) : Option Int := do
  let c : Char := input.1
  let name : List Char := input.2
  let v'4 : Int ← if ((decide (c ≥ 'a')) && (decide (c ≤ 'f'))) then
    let v'1 ← (u32 ((u32.wrap (Lang.code c)) - (u32.wrap (Lang.code 'a'))))
    let v'2 ← (u32 (10 + v'1))
    pure v'2
  else
    let v'3 : Int ← if ((c == '\'') || (c == 'é')) then
      pure 1
    else
      pure 0
    pure v'3
  let base : Int := v'4
  let bytes : (List Int) := (Lang.utf8 name)
  let v'6 ← if (decide ((Int.ofNat (List.length bytes)) > 2)) then
    let v'5 ← (Lang.item bytes 1)
    pure (v'5 == 120)
  else
    pure false
  if (v'6 && (Lang.holds name ("x\"".toList))) then
    let v'8 : Int := base
    let v'7 ← (Lang.item bytes 2)
    let v'9 ← (u32 (v'8 + (u32.wrap v'7)))
    return v'9
  let v'11 : Int ← if (decide (name < ("m".toList))) then
    pure base
  else
    let v'10 ← (u32 (base + (u32.wrap (Int.ofNat (Lang.size name)))))
    pure v'10
  return v'11

def score.inputs : List (Char × (List Char)) := [('a', []), ('1', ['a', '1']), ('1', ("x\"".toList)), ('1', (("x\"".toList) ++ ['a', '1'])), ('1', ("m".toList)), ('1', (("m".toList) ++ ['a', '1']))]

def score_never_stops : Prop := ∀ input : Char × (List Char), (score input).isSome = true

end Score
