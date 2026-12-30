namespace Ended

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

def Lang.splitAfter (text part : List Char) : List (List Char) :=
  let parts := splitAt text part
  parts.dropLast.map (· ++ part) ++ parts.getLast?.toList.filter (!·.isEmpty)

def Lang.splitAfterWhere (text : List Char) (f : Char → Bool) : List (List Char) :=
  text.foldr (init := []) fun c parts =>
    if f c then [c] :: parts else
      match parts with
      | [] => [[c]]
      | part :: parts => (c :: part) :: parts

/-- code: code.rs ended -/
def ended (input : (List Char) × (List Char)) : Option ((List (List Char)) × (List (List Char))) := do
  let text : List Char := input.1
  let part : List Char := input.2
  return ((Lang.each (Lang.splitAfter text part) (fun (v'1 : (List Char)) => v'1)), (Lang.each (Lang.splitAfterWhere text (fun (v'2 : Char) => (List.contains ['a', 'é'] v'2))) (fun (v'3 : (List Char)) => v'3)))

def ended.inputs : List ((List Char) × (List Char)) := [([], []), (['a', '1'], ['a', '1'])]

def ended_never_stops : Prop := ∀ input : (List Char) × (List Char), (ended input).isSome = true

end Ended
