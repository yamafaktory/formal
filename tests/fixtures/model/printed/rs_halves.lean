namespace Halves

def Int.samples : List Int := [0, 1, -1, 2, 18446744073709551615]

def Lang.afterBytes : List Char → Int → Option (List Char)
  | rest, 0 => some rest
  | [], _ => none
  | c :: rest, n =>
    if n < Int.ofNat c.utf8Size then none else afterBytes rest (n - Int.ofNat c.utf8Size)

def Lang.splitFrom (part : List Char) : Nat → List Char → List Char → List (List Char)
  | 0, held, rest => [held.reverse ++ rest]
  | _, held, [] => [held.reverse]
  | fuel + 1, held, c :: rest =>
    if part.isPrefixOf (c :: rest) then
      held.reverse :: splitFrom part fuel [] ((c :: rest).drop part.length)
    else splitFrom part fuel (c :: held) rest

def Lang.splitAt (text part : List Char) : List (List Char) :=
  if part.isEmpty then [] :: text.map ([·]) ++ [[]] else splitFrom part text.length [] text

def Lang.cutAt (text : List Char) (n : Int) : Option (List Char × List Char) := do
  let rest ← afterBytes text n
  some (text.take (text.length - rest.length), rest)

def Lang.splitBackAt (text : List Char) (c : Char) : List (List Char) := (splitAt text [c]).reverse

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs halves -/
def halves (input : (List Char) × Int) : Option ((List Char) × (List Char)) := do
  let text : List Char := input.1
  let «at» : Int := input.2
  let v'1 ← (Lang.cutAt text «at»)
  let left : (List Char) := v'1.1
  let right : (List Char) := v'1.2
  let last : (List Char) := (Option.getD (List.head? (Lang.splitBackAt right '/')) ("none".toList))
  return (left, last)

def halves.valid (input : (List Char) × Int) : Bool := (usize input.2).isSome

def halves.inputs : List ((List Char) × Int) := [([], 0), (['a', '1'], 1), (("none".toList), 1), ((("none".toList) ++ ['a', '1']), 1)]

def halves_never_stops : Prop := ∀ input : (List Char) × Int, halves.valid input = true → (halves input).isSome = true

end Halves
