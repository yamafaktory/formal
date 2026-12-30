namespace Greeted

/-- code: code.rs greeted -/
def greeted (input : List Char) : Option (List Char) := do
  let name : List Char := input
  let mut held : (List Char) := name
  held := (held ++ ['!'])
  return held

def greeted.inputs : List (List Char) := [[], ['a', '1']]

def greeted_never_stops : Prop := ∀ input : List Char, (greeted input).isSome = true

end Greeted
