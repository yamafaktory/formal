namespace Letters

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.withoutStart {α : Type} [BEq α] (xs part : List α) : Option (List α) :=
  if part.isPrefixOf xs then some (xs.drop part.length) else none

def Lang.space (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (8192 ≤ n && n ≤ 8202) ||
    [32, 133, 160, 5760, 8232, 8233, 8239, 8287, 12288].contains n

def Lang.dropEnd {α : Type} (test : α → Bool) (xs : List α) : List α :=
  (xs.reverse.dropWhile test).reverse

def Lang.trim (text : List Char) : List Char := dropEnd space (text.dropWhile space)

def Lang.lower (n : Int) : Bool := 97 ≤ n && n ≤ 122

def Lang.code (c : Char) : Int := Int.ofNat c.toNat

def Lang.toUpper (c : Char) : Char := if lower (code c) then Char.ofNat (c.toNat - 32) else c

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.those {α : Type} (xs : List α) (f : α → Bool) : List α := xs.filter f

def Lang.thoseOrStop {α : Type} (xs : List α) (f : α → Option Bool) : Option (List α) :=
  xs.filterM f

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

def Lang.placed (text : List Char) : List (Int × Char) :=
  text.zipIdx.map fun (c, i) => (Int.ofNat (size (text.take i)), c)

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

def Lang.dropEndChars (text : List Char) (c : Char) : List Char := dropEnds text [c]

def Lang.dropAround (text : List Char) (c : Char) : List Char :=
  dropEndChars (dropStartChars text c) c

def Lang.joined (texts : List (List Char)) (part : List Char) : List Char :=
  part.intercalate texts

def Lang.replaced (text part other : List Char) : List Char := joined (splitAt text part) other

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs letters -/
def letters (input : (List Char) × (List Char)) : Option (List Char) := do
  let text : List Char := input.1
  let part : List Char := input.2
  let v'4 : (List (Int × Char)) := (Lang.placed text)
  let v'3 := fun (v'1 : (Int × Char)) => do
    let v'2 ← (usize (Int.tdiv v'1.1 2))
    return (((Int.tmod v'1.1 2) == 0) || (v'1.2 == 'é'))
  let v'5 ← (Lang.thoseOrStop v'4 v'3)
  let kept : (List Char) := (Lang.each v'5 (fun (v'6 : (Int × Char)) => (Lang.toUpper v'6.2)))
  let rest : (List (List Char)) := (Lang.each (Lang.splitWhere text (fun (v'7 : Char) => ((v'7 == ',') || (v'7 == ';')))) (fun (v'8 : (List Char)) => (Lang.trim v'8)))
  let rest'10 : (List (List Char)) := (Lang.those rest (fun (v'9 : (List Char)) => (!(List.isEmpty v'9))))
  return (((kept ++ (Lang.joined rest'10 ("+".toList))) ++ (Lang.replaced text part ("<>".toList))) ++ (Lang.dropAround text 'b'))

def letters.inputs : List ((List Char) × (List Char)) := [([], []), (['a', '1'], ['a', '1']), (("+".toList), ("+".toList)), ((("+".toList) ++ ['a', '1']), (("+".toList) ++ ['a', '1'])), (("<>".toList), ("<>".toList)), ((("<>".toList) ++ ['a', '1']), (("<>".toList) ++ ['a', '1']))]

def letters_never_stops : Prop := ∀ input : (List Char) × (List Char), (letters input).isSome = true

end Letters
