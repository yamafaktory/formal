namespace SplitLetters

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.splitFrom (part : List Char) : Nat → List Char → List Char → List (List Char)
  | 0, held, rest => [held.reverse ++ rest]
  | _, held, [] => [held.reverse]
  | fuel + 1, held, c :: rest =>
    if part.isPrefixOf (c :: rest) then
      held.reverse :: splitFrom part fuel [] ((c :: rest).drop part.length)
    else splitFrom part fuel (c :: held) rest

def Lang.splitAt (text part : List Char) : List (List Char) :=
  if part.isEmpty then [] :: text.map ([·]) ++ [[]] else splitFrom part text.length [] text

def Lang.splitAtChar (text : List Char) (c : Char) : List (List Char) := splitAt text [c]

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def letters_in (input : List (List Char)) : Option Int := do
  let words : List (List Char) := input
  let mut count : Int := 0
  for v'1 in words do
    let word : (List Char) := v'1
    let v'2 ← (usize (count + (Int.ofNat (Lang.size word))))
    count := v'2
    pure ()
  return count

/-- code: code.rs split_letters -/
def split_letters (input : List Char) : Option Int := do
  let text : List Char := input
  let v'3 ← letters_in ((Lang.splitAtChar text ','))
  return v'3

def split_letters.inputs : List (List Char) := [[], ['a', '1']]

def split_letters_never_stops : Prop := ∀ input : List Char, (split_letters input).isSome = true

end SplitLetters
