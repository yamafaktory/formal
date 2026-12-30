namespace LastSpot

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.seek {α : Type} [BEq α] (part : List α) : List α → Nat → Option Nat
  | [], n => if part.isEmpty then some n else none
  | x :: xs, n => if part.isPrefixOf (x :: xs) then some n else seek part xs (n + 1)

def Lang.splitOnce (text part : List Char) : Option (List Char × List Char) :=
  (seek part text 0).map fun n => (text.take n, text.drop (n + part.length))

def Lang.splitLast (text part : List Char) : Option (List Char × List Char) :=
  (splitOnce text.reverse part.reverse).map fun (b, a) => (a.reverse, b.reverse)

def Lang.splitOnceWhere (text : List Char) (f : Char → Bool) : Option (List Char × List Char) :=
  (text.findIdx? f).map fun n => (text.take n, text.drop (n + 1))

def Lang.splitLastWhere (text : List Char) (f : Char → Bool) : Option (List Char × List Char) :=
  (splitOnceWhere text.reverse f).map fun (b, a) => (a.reverse, b.reverse)

def Lang.lastPlace (text part : List Char) : Option Int :=
  (splitLast text part).map fun (before, _) => Int.ofNat (size before)

def Lang.lastPlaceWhere (text : List Char) (f : Char → Bool) : Option Int :=
  (splitLastWhere text f).map fun (before, _) => Int.ofNat (size before)

/-- code: code.rs last_spot -/
def last_spot (input : (List Char) × (List Char)) : Option ((Option Int) × (Option Int) × (Option Int)) := do
  let text : List Char := input.1
  let part : List Char := input.2
  return ((Lang.lastPlace text part), (Lang.lastPlaceWhere text (fun (v'1 : Char) => ('a' == v'1))), (Lang.lastPlaceWhere text (fun (v'2 : Char) => (List.contains ['b', 'é'] v'2))))

def last_spot.inputs : List ((List Char) × (List Char)) := [([], []), (['a', '1'], ['a', '1'])]

def last_spot_never_stops : Prop := ∀ input : (List Char) × (List Char), (last_spot input).isSome = true

end LastSpot
