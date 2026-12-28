namespace Runs

def Lang.loopFrom {β : Type} (f : β → Option (ForInStep β)) (b : β) : Option β := do
  match ← f b with
  | .done b => some b
  | .yield b => loopFrom f b
partial_fixpoint

inductive Lang.Forever where
  | forever
instance : ForIn Option Lang.Forever Unit where
  forIn _ b f := Lang.loopFrom (f ()) b

def Lang.nothing {α : Type} (_ : List α) : List α := []

/-- code: code.rs runs -/
def runs (input : List Char) : Option (List (List Char)) := do
  let text : List Char := input
  let mut letters : (List Char) := text
  let mut found : (List (List Char)) := []
  let mut held : (List Char) := []
  for _ in Lang.Forever.forever do
    let v'1 : (List Char) := letters
    let v'2 : (Option Char) := (List.head? v'1)
    letters := (List.tail v'1)
    if (Option.isSome v'2) then
      let c : Char := (Option.getD v'2 default)
      held := (held ++ [c])
      if ((List.head? letters) != (some c)) then
        found := (found ++ [held])
        let v'3 : (List Char) := held
        held := (Lang.nothing v'3)
        pure ()
      pure ()
    else
      break
    pure ()
  return found

def runs.inputs : List (List Char) := [[], ['a', '1']]

def runs_never_stops : Prop := ∀ input : List Char, (runs input).isSome = true

end Runs
