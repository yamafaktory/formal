namespace SecondWord

def Int.samples : List Int := [0, 1, -1, 2, 18446744073709551615]

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs second_word -/
def second_word (input : Int × (List Char)) : Option (List Char) := do
  let first' : Int × (List Char) := input
  let word : (List Char) := first'.2
  return word

def second_word.valid (input : Int × (List Char)) : Bool := (usize input.1).isSome

def second_word.inputs : List (Int × (List Char)) := [(0, []), (1, ['a', '1'])]

def second_word_never_stops : Prop := ∀ input : Int × (List Char), second_word.valid input = true → (second_word input).isSome = true

end SecondWord
