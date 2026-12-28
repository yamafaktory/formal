namespace Pieces

def Lang.space (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (8192 ≤ n && n ≤ 8202) ||
    [32, 133, 160, 5760, 8232, 8233, 8239, 8287, 12288].contains n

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

def Lang.fields (text : List Char) : List (List Char) :=
  (splitWhere text space).filter (!·.isEmpty)

def Lang.joined (texts : List (List Char)) (part : List Char) : List Char :=
  part.intercalate texts

/-- code: code.rs pieces -/
def pieces (input : (List Char) × (List Char)) : Option ((List (List Char)) × (List Char)) := do
  let text : List Char := input.1
  let part : List Char := input.2
  let parts : (List (List Char)) := (Lang.each (Lang.splitAt text part) (fun (v'1 : (List Char)) => v'1))
  let words : (List (List Char)) := (Lang.fields text)
  return (parts, (Lang.joined words part))

def pieces.inputs : List ((List Char) × (List Char)) := [([], []), (['a', '1'], ['a', '1'])]

def pieces_never_stops : Prop := ∀ input : (List Char) × (List Char), (pieces input).isSome = true

end Pieces
