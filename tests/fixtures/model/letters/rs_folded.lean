import Formal.Unicode

namespace Folded

/-- code: code.rs folded -/
def folded (input : List Char) : Option ((List Char) × (List Char)) := do
  let text : List Char := input
  return ((Formal.Unicode.lower text), (Formal.Unicode.upper text))

def folded.inputs : List (List Char) := [[], ['a', '1']]

def folded_never_stops : Prop := ∀ input : List Char, (folded input).isSome = true

end Folded
