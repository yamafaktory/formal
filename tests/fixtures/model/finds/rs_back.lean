namespace Back

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.splitFrom (part : List Char) : Nat → List Char → List Char → List (List Char)
  | 0, held, rest => [held.reverse ++ rest]
  | _, held, [] => [held.reverse]
  | fuel + 1, held, c :: rest =>
    if part.isPrefixOf (c :: rest) then
      held.reverse :: splitFrom part fuel [] ((c :: rest).drop part.length)
    else splitFrom part fuel (c :: held) rest

def Lang.splitAt (text part : List Char) : List (List Char) :=
  if part.isEmpty then [] :: text.map ([·]) ++ [[]] else splitFrom part text.length [] text

def Lang.splitWhere (text : List Char) (f : Char → Bool) : List (List Char) :=
  text.foldr (init := [[]]) fun c parts =>
    if f c then [] :: parts else (c :: parts.headD []) :: parts.tail

def Lang.splitBack (text part : List Char) : List (List Char) :=
  (splitAt text.reverse part.reverse).map List.reverse

def Lang.splitBackWhere (text : List Char) (f : Char → Bool) : List (List Char) :=
  (splitWhere text f).reverse

/-- code: code.rs back -/
def back (input : (List Char) × (List Char)) : Option ((List (List Char)) × (List (List Char))) := do
  let text : List Char := input.1
  let part : List Char := input.2
  return ((Lang.each (Lang.splitBack text part) (fun (v'1 : (List Char)) => v'1)), (Lang.each (Lang.splitBackWhere text (fun (v'2 : Char) => (List.contains ['a', 'é'] v'2))) (fun (v'3 : (List Char)) => v'3)))

def back.inputs : List ((List Char) × (List Char)) := [([], []), (['a', '1'], ['a', '1'])]

def back_never_stops : Prop := ∀ input : (List Char) × (List Char), (back input).isSome = true

end Back
