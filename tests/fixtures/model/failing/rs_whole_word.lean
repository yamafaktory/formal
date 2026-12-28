namespace WholeWord

def Lang.allHeld {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some x :: xs => (allHeld xs).map (x :: ·)

def whole_word.run (input : List (Option Char)) : Option (Option (List Char)) := do
  let items : List (Option Char) := input
  return (Lang.allHeld items)

/-- code: code.rs whole_word -/
def whole_word (input : List (Option Char)) : List (Option (List Char)) := (whole_word.run input).toList

def whole_word.inputs : List (List (Option Char)) := [[some 'a'], [some '1']]

def whole_word_never_stops : Prop := ∀ input : List (Option Char), (whole_word.run input).isSome = true

end WholeWord
