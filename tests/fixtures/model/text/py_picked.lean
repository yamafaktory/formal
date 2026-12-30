namespace Picked

def Lang.seek {α : Type} [BEq α] (part : List α) : List α → Nat → Option Nat
  | [], n => if part.isEmpty then some n else none
  | x :: xs, n => if part.isPrefixOf (x :: xs) then some n else seek part xs (n + 1)

def Lang.holds {α : Type} [BEq α] (xs part : List α) : Bool := (seek part xs 0).isSome

def Lang.placeOf {α : Type} [BEq α] (xs part : List α) : Int :=
  match seek part xs 0 with
  | some n => Int.ofNat n
  | none => -1

/-- code: code.py picked -/
def picked (input : (List Char) × (List Char)) : Option Bool := do
  let name : List Char := input.1
  let other : List Char := input.2
  return ((decide (name < other)) || ((!(Lang.holds name ("ab".toList))) && (decide ((Lang.placeOf name other) > 0))))

def picked.inputs : List ((List Char) × (List Char)) := [([], []), (['a', '1'], ['a', '1']), (("ab".toList), ("ab".toList)), ((("ab".toList) ++ ['a', '1']), (("ab".toList) ++ ['a', '1']))]

def picked_never_stops : Prop := ∀ input : (List Char) × (List Char), (picked input).isSome = true

end Picked
