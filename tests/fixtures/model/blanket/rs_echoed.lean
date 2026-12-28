namespace Echoed

def Int.samples : List Int := [0, 1, -1, 2, 18446744073709551615, 100, 99, 101, 3]

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.repeatedText (text : List Char) (n : Int) : Option (List Char) :=
  if Int.ofNat (Lang.size text) * n ≤ 9223372036854775807 then
    some (if text.isEmpty then [] else (List.replicate n.toNat text).flatten)
  else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs echoed -/
def echoed (input : (List Char) × Int) : Option (List Char) := do
  let text : List Char := input.1
  let n : Int := input.2
  if ((decide (n > 100)) && (decide (n ≤ (Int.tdiv 18446744073709551615 2)))) then
    return []
  let v'1 ← (Lang.repeatedText text n)
  return v'1

def echoed.valid (input : (List Char) × Int) : Bool := (usize input.2).isSome

def echoed.inputs : List ((List Char) × Int) := [([], 0), (['a', '1'], 1)]

def echoed_never_stops : Prop := ∀ input : (List Char) × Int, echoed.valid input = true → (echoed input).isSome = true

end Echoed
