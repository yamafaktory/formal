namespace Vowels

def Lang.seek {α : Type} [BEq α] (part : List α) : List α → Nat → Option Nat
  | [], n => if part.isEmpty then some n else none
  | x :: xs, n => if part.isPrefixOf (x :: xs) then some n else seek part xs (n + 1)

def Lang.holds {α : Type} [BEq α] (xs part : List α) : Bool := (seek part xs 0).isSome

def Lang.code (c : Char) : Int := Int.ofNat c.toNat

def Lang.onlyCode : List Char → Option Int
  | [c] => some (code c)
  | _ => none

/-- code: code.py vowels -/
def vowels (input : List Char) : Option Int := do
  let text : List Char := input
  let mut n : Int := 0
  for v'1 in (text.map fun c => [c]) do
    let c : (List Char) := v'1
    if ((Lang.holds ("aeioué".toList) c) && (c != ("u".toList))) then
      let v'2 ← (Lang.onlyCode c)
      n := (n + v'2)
      pure ()
    pure ()
  return n

def vowels.inputs : List (List Char) := [[], ['a', '1'], ("aeioué".toList), (("aeioué".toList) ++ ['a', '1']), ("u".toList), (("u".toList) ++ ['a', '1'])]

def vowels_never_stops : Prop := ∀ input : List Char, (vowels input).isSome = true

end Vowels
