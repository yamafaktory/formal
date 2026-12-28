import Formal.Unicode

namespace Title

/-- code: code.rs title -/
def title (input : List Char) : Option (List Char) := do
  let text : List Char := input
  let mut held : (List Char) := []
  let mut start : Bool := true
  for v'1 in text do
    let letter : Char := v'1
    if start then
      let v'2 : (List Char) := (Formal.Unicode.toUpper letter)
      let v'3 : (List Char) := held
      held := (List.append v'3 v'2)
      pure ()
    else
      for v'4 in (Formal.Unicode.toLower letter) do
        let small : Char := v'4
        held := (held ++ [small])
        pure ()
      pure ()
    start := (!(Formal.Unicode.isAlphanumeric letter))
    pure ()
  return held

def title.inputs : List (List Char) := [[], ['a', '1']]

def title_never_stops : Prop := ∀ input : List Char, (title input).isSome = true

end Title
