namespace Spots

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.passed {α : Type} (x : Option α) (f : α → Bool) : Option α := x.filter f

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

def Lang.placed (text : List Char) : List (Int × Char) :=
  text.zipIdx.map fun (c, i) => (Int.ofNat (size (text.take i)), c)

def Lang.matchPlaces (text part : List Char) : List (Int × List Char) :=
  ((splitAt text part).dropLast.foldl (init := ([], 0)) fun (found, passed) piece =>
    let here := passed + size piece
    (found ++ [(Int.ofNat here, part)], here + size part)).1

def Lang.matchPlacesWhere (text : List Char) (f : Char → Bool) : List (Int × List Char) :=
  (placed text).filterMap fun (n, c) => if f c then some (n, [c]) else none

/-- code: code.rs spots -/
def spots (input : (List Char) × (List Char)) : Option ((List (Int × (List Char))) × (List (Int × (List Char)))) := do
  let text : List Char := input.1
  let part : List Char := input.2
  return ((Lang.each (Lang.matchPlaces text part) (fun (v'1 : (Int × (List Char))) => (v'1.1, v'1.2))), (Lang.each (Lang.matchPlacesWhere text (fun (v'2 : Char) => (List.contains ['a', 'é'] v'2))) (fun (v'3 : (Int × (List Char))) => (v'3.1, v'3.2))))

def spots.inputs : List ((List Char) × (List Char)) := [([], []), (['a', '1'], ['a', '1'])]

def spots_never_stops : Prop := ∀ input : (List Char) × (List Char), (spots input).isSome = true

end Spots
