namespace BothEnds

def Lang.count {α : Type} (xs : List α) : Int := Int.ofNat xs.length

/-- code: code.rs both_ends -/
def both_ends (input : List Char) : Option ((Option Char) × (Option Char) × Int) := do
  let text : List Char := input
  let mut letters : (List Char) := text
  let v'1 : (List Char) := letters
  let v'2 : (Option Char) := (List.getLast? v'1)
  letters := (List.dropLast v'1)
  let last : (Option Char) := v'2
  let v'3 : (List Char) := letters
  let v'4 : (Option Char) := (List.head? v'3)
  letters := (List.tail v'3)
  let first : (Option Char) := v'4
  return (first, last, (Lang.count letters))

def both_ends.inputs : List (List Char) := [[], ['a', '1']]

def both_ends_never_stops : Prop := ∀ input : List Char, (both_ends input).isSome = true

end BothEnds
