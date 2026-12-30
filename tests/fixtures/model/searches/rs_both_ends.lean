namespace BothEnds

def Lang.count {α : Type} (xs : List α) : Int := Int.ofNat xs.length

/-- code: code.rs both_ends -/
def both_ends (input : List Char) : Option ((Option Char) × (Option Char) × Int) := do
  let text : List Char := input
  let mut letters : (List Char) := text
  let v'1 : (List Char) := letters
  let v'2 : (List Char) := v'1
  let v'3 : (Option Char) := (List.getLast? v'2)
  letters := (List.dropLast v'2)
  let last : (Option Char) := v'3
  let v'4 : (List Char) := letters
  let v'5 : (List Char) := v'4
  let v'6 : (Option Char) := (List.head? v'5)
  letters := (List.tail v'5)
  let first : (Option Char) := v'6
  return (first, last, (Lang.count letters))

def both_ends.inputs : List (List Char) := [[], ['a', '1']]

def both_ends_never_stops : Prop := ∀ input : List Char, (both_ends input).isSome = true

end BothEnds
