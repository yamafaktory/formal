namespace ExtendedText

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

def Lang.withTexts (text : List Char) (more : List (List Char)) : List Char := text ++ more.flatten

/-- code: code.rs extended_text -/
def extended_text (input : List Char) : Option (List Char) := do
  let text : List Char := input
  let mut held : (List Char) := ("a".toList)
  let v'1 : (List Char) := held
  let v'2 : (List (List Char)) := (Lang.splitAtChar text ',')
  let v'3 : (List Char) := v'1
  held := (Lang.withTexts v'3 v'2)
  let v'4 : (List Char) := held
  let v'5 : (List Char) := (List.reverse text)
  let v'6 : (List Char) := v'4
  held := (List.append v'6 v'5)
  return held

def extended_text.inputs : List (List Char) := [[], ['a', '1'], ("a".toList), (("a".toList) ++ ['a', '1'])]

def extended_text_never_stops : Prop := ∀ input : List Char, (extended_text input).isSome = true

end ExtendedText
