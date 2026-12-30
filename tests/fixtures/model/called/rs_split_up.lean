namespace SplitUp

def Lang.asciiSpace (n : Int) : Bool := [9, 10, 12, 13, 32].contains n

def Lang.code (c : Char) : Int := Int.ofNat c.toNat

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

def Lang.splitEnded (text part : List Char) : List (List Char) :=
  let parts := splitAt text part
  if parts.getLast? == some [] then parts.dropLast else parts

def Lang.splitEndedAt (text : List Char) (c : Char) : List (List Char) := splitEnded text [c]

def Lang.asciiFields (text : List Char) : List (List Char) :=
  (splitWhere text fun c => asciiSpace (code c)).filter fun part => !part.isEmpty

/-- code: code.rs split_up -/
def split_up (input : List Char) : Option ((List (List Char)) × (List (List Char))) := do
  let s : List Char := input
  let text : (List Char) := (s ++ (",b\t".toList) ++ s ++ (" ,".toList))
  return ((Lang.each (Lang.splitEndedAt text ',') (fun (v'1 : (List Char)) => v'1)), (Lang.each (Lang.asciiFields text) (fun (v'2 : (List Char)) => v'2)))

def split_up.inputs : List (List Char) := [[], ['a', '1']]

def split_up_never_stops : Prop := ∀ input : List Char, (split_up input).isSome = true

end SplitUp
