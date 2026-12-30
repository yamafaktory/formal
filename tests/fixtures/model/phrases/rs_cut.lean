namespace Cut

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.seek {α : Type} [BEq α] (part : List α) : List α → Nat → Option Nat
  | [], n => if part.isEmpty then some n else none
  | x :: xs, n => if part.isPrefixOf (x :: xs) then some n else seek part xs (n + 1)

def Lang.space (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (8192 ≤ n && n ≤ 8202) ||
    [32, 133, 160, 5760, 8232, 8233, 8239, 8287, 12288].contains n

def Lang.mapped {α β : Type} (x : Option α) (f : α → β) : Option β := x.map f

def Lang.chained {α β : Type} (x : Option α) (f : α → Option β) : Option β := x.bind f

def Lang.splitFrom (part : List Char) : Nat → List Char → List Char → List (List Char)
  | 0, held, rest => [held.reverse ++ rest]
  | _, held, [] => [held.reverse]
  | fuel + 1, held, c :: rest =>
    if part.isPrefixOf (c :: rest) then
      held.reverse :: splitFrom part fuel [] ((c :: rest).drop part.length)
    else splitFrom part fuel (c :: held) rest

def Lang.splitAt (text part : List Char) : List (List Char) :=
  if part.isEmpty then [] :: text.map ([·]) ++ [[]] else splitFrom part text.length [] text

def Lang.splitOnce (text part : List Char) : Option (List Char × List Char) :=
  (seek part text 0).map fun n => (text.take n, text.drop (n + part.length))

def Lang.splitOnceAt (text : List Char) (c : Char) : Option (List Char × List Char) :=
  splitOnce text [c]

def Lang.splitLast (text part : List Char) : Option (List Char × List Char) :=
  (splitOnce text.reverse part.reverse).map fun (b, a) => (a.reverse, b.reverse)

def Lang.joined (texts : List (List Char)) (part : List Char) : List Char :=
  part.intercalate texts

def Lang.replaced (text part other : List Char) : List Char := joined (splitAt text part) other

def Lang.replacedChar (text : List Char) (c : Char) (other : List Char) : List Char :=
  replaced text [c] other

def Lang.placeOfChar (text : List Char) (f : Char → Bool) : Option Int :=
  (text.findIdx? f).map fun n => Int.ofNat (size (text.take n))

/-- code: code.rs cut -/
def cut (input : (List Char) × (List Char)) : Option ((Option ((List Char) × (List Char))) × (Option Int)) := do
  let text : List Char := input.1
  let part : List Char := input.2
  let last : (Option ((List Char) × (List Char))) := (Lang.mapped (Lang.splitLast text part) (fun (v'1 : ((List Char) × (List Char))) => (v'1.1, (Lang.replacedChar v'1.2 'a' ("éa".toList)))))
  let first : (Option Int) := (Lang.chained (Lang.splitOnceAt text ':') (fun (v'2 : ((List Char) × (List Char))) => (Lang.placeOfChar v'2.2 (fun (v'3 : Char) => (Lang.space v'3)))))
  return (last, first)

def cut.inputs : List ((List Char) × (List Char)) := [([], []), (['a', '1'], ['a', '1']), (("éa".toList), ("éa".toList)), ((("éa".toList) ++ ['a', '1']), (("éa".toList) ++ ['a', '1']))]

def cut_never_stops : Prop := ∀ input : (List Char) × (List Char), (cut input).isSome = true

end Cut
