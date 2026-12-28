namespace Numbered

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def Lang.withoutStart {α : Type} [BEq α] (xs part : List α) : Option (List α) :=
  if part.isPrefixOf xs then some (xs.drop part.length) else none

def Lang.withoutEnd {α : Type} [BEq α] (xs part : List α) : Option (List α) :=
  if part.isSuffixOf xs then some (xs.take (xs.length - part.length)) else none

def Lang.decimal (n : Int) : List Char := (toString n).toList

def Lang.splitFrom (part : List Char) : Nat → List Char → List Char → List (List Char)
  | 0, held, rest => [held.reverse ++ rest]
  | _, held, [] => [held.reverse]
  | fuel + 1, held, c :: rest =>
    if part.isPrefixOf (c :: rest) then
      held.reverse :: splitFrom part fuel [] ((c :: rest).drop part.length)
    else splitFrom part fuel (c :: held) rest

def Lang.splitAt (text part : List Char) : List (List Char) :=
  if part.isEmpty then [] :: text.map ([·]) ++ [[]] else splitFrom part text.length [] text

def Lang.lines (text : List Char) : List (List Char) :=
  let parts := splitAt text ['\n']
  let whole := parts.dropLast.map fun line => (withoutEnd line ['\r']).getD line
  whole ++ parts.getLast?.toList.filter (!·.isEmpty)

def Lang.dropStartsFrom (part : List Char) : Nat → List Char → List Char
  | 0, text => text
  | fuel + 1, text =>
    match withoutStart text part with
    | some rest => dropStartsFrom part fuel rest
    | none => text

def Lang.dropStarts (text part : List Char) : List Char := dropStartsFrom part text.length text

def Lang.dropStartChars (text : List Char) (c : Char) : List Char := dropStarts text [c]

def Lang.dropEnds (text part : List Char) : List Char :=
  (dropStarts text.reverse part.reverse).reverse

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs numbered -/
def numbered (input : List Char) : Option (List (List Char)) := do
  let text : List Char := input
  let mut found : (List (List Char)) := []
  for v'1 in (Lang.numbered (Lang.lines text)) do
    let i : Int := v'1.1
    let line : (List Char) := v'1.2
    let line'2 : (List Char) := (Lang.dropStartChars (Lang.dropEnds line ("ab".toList)) '-')
    let v'3 ← (usize (i + 1))
    found := (found ++ [((Lang.decimal v'3) ++ (". ".toList) ++ line'2)])
    pure ()
  return found

def numbered.inputs : List (List Char) := [[], ['a', '1'], ("ab".toList), (("ab".toList) ++ ['a', '1'])]

def numbered_never_stops : Prop := ∀ input : List Char, (numbered input).isSome = true

end Numbered
