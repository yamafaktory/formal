namespace Few

def Int.samples : List Int := [0, 1, -1, 2, 18446744073709551615]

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

def Lang.joined (texts : List (List Char)) (part : List Char) : List Char :=
  part.intercalate texts

def Lang.splitUpTo (text : List Char) (n : Int) (part : List Char) : List (List Char) :=
  let parts := splitAt text part
  if n ≤ 0 then [] else if Int.ofNat parts.length ≤ n then parts else
    parts.take (n.toNat - 1) ++ [joined (parts.drop (n.toNat - 1)) part]

def Lang.splitBackUpTo (text : List Char) (n : Int) (part : List Char) : List (List Char) :=
  (splitUpTo text.reverse n part.reverse).map List.reverse

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs few -/
def few (input : (List Char) × (List Char) × Int) : Option ((List (List Char)) × (List (List Char))) := do
  let text : List Char := input.1
  let part : List Char := input.2.1
  let n : Int := input.2.2
  return ((Lang.each (Lang.splitUpTo text n part) (fun (v'1 : (List Char)) => v'1)), (Lang.each (Lang.splitBackUpTo text n part) (fun (v'2 : (List Char)) => v'2)))

def few.valid (input : (List Char) × (List Char) × Int) : Bool := (usize input.2.2).isSome

def few.inputs : List ((List Char) × (List Char) × Int) := [([], [], 0), (['a', '1'], ['a', '1'], 1)]

def few_never_stops : Prop := ∀ input : (List Char) × (List Char) × Int, few.valid input = true → (few input).isSome = true

end Few
