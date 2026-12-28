namespace CountedParts

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.passed {α : Type} (x : Option α) (f : α → Bool) : Option α := x.filter f

def Lang.count {α : Type} (xs : List α) : Int := Int.ofNat xs.length

def Lang.splitFrom (part : List Char) : Nat → List Char → List Char → List (List Char)
  | 0, held, rest => [held.reverse ++ rest]
  | _, held, [] => [held.reverse]
  | fuel + 1, held, c :: rest =>
    if part.isPrefixOf (c :: rest) then
      held.reverse :: splitFrom part fuel [] ((c :: rest).drop part.length)
    else splitFrom part fuel (c :: held) rest

def Lang.splitAt (text part : List Char) : List (List Char) :=
  if part.isEmpty then [] :: text.map ([·]) ++ [[]] else splitFrom part text.length [] text

def Lang.matchPlaces (text part : List Char) : List (Int × List Char) :=
  ((splitAt text part).dropLast.foldl (init := ([], 0)) fun (found, passed) piece =>
    let here := passed + size piece
    (found ++ [(Int.ofNat here, part)], here + size part)).1

def Lang.matchesOf (text part : List Char) : List (List Char) :=
  (matchPlaces text part).map (·.2)

def Lang.matchesWhere (text : List Char) (f : Char → Bool) : List (List Char) :=
  (text.filter f).map ([·])

/-- code: code.rs counted_parts -/
def counted_parts (input : (List Char) × (List Char)) : Option (Int × Int) := do
  let text : List Char := input.1
  let part : List Char := input.2
  return ((Lang.count (Lang.matchesOf text part)), (Lang.count (Lang.matchesWhere text (fun (v'1 : Char) => (List.contains ['a', 'é'] v'1)))))

def counted_parts.inputs : List ((List Char) × (List Char)) := [([], []), (['a', '1'], ['a', '1'])]

def counted_parts_never_stops : Prop := ∀ input : (List Char) × (List Char), (counted_parts input).isSome = true

end CountedParts
