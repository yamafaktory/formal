namespace LettersIn

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs letters_in -/
def letters_in (input : List (List Char)) : Option Int := do
  let words : List (List Char) := input
  let mut count : Int := 0
  for v'1 in words do
    let word : (List Char) := v'1
    let v'2 ← (usize (count + (Int.ofNat (Lang.size word))))
    count := v'2
    pure ()
  return count

def letters_in.inputs : List (List (List Char)) := [[[]], [['a', '1']]]

def letters_in_never_stops : Prop := ∀ input : List (List Char), (letters_in input).isSome = true

end LettersIn
