namespace Balanced

def Lang.loopFrom {β : Type} (f : β → Option (ForInStep β)) (b : β) : Option β := do
  match ← f b with
  | .done b => some b
  | .yield b => loopFrom f b
partial_fixpoint

inductive Lang.Forever where
  | forever
instance : ForIn Option Lang.Forever Unit where
  forIn _ b f := Lang.loopFrom (f ()) b

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs balanced -/
def balanced (input : List Char) : Option (Bool × Int) := do
  let text : List Char := input
  let mut «open» : (List Char) := []
  let mut letters : (List Char) := text
  let mut seen : Int := 0
  for _ in Lang.Forever.forever do
    let v'1 : (List Char) := letters
    let v'2 : (List Char) := v'1
    let v'3 : (Option Char) := (List.head? v'2)
    letters := (List.tail v'2)
    if (Option.isSome v'3) then
      let c : Char := (Option.getD v'3 default)
      let v'4 ← (usize (seen + 1))
      seen := v'4
      if ((c == '(') || (c == '[')) then
        «open» := («open» ++ [c])
        pure ()
      else
        if ((c == ')') || (c == ']')) then
          let v'5 : Char ← if (c == ')') then
            pure '('
          else
            pure '['
          let wanted : Char := v'5
          let v'6 : (List Char) := «open»
          let v'7 : (List Char) := v'6
          let v'8 : (Option Char) := (List.getLast? v'7)
          «open» := (List.dropLast v'7)
          if (v'8 != (some wanted)) then
            return (false, seen)
          pure ()
        else
          continue
        pure ()
      pure ()
    else
      break
    pure ()
  return ((List.isEmpty «open»), seen)

def balanced.inputs : List (List Char) := [[], ['a', '1']]

def balanced_never_stops : Prop := ∀ input : List Char, (balanced input).isSome = true

end Balanced
