import Formal.Unicode

namespace Kinds

/-- code: code.rs kinds -/
def kinds (input : Char) : Option (Bool × Bool × Bool × Bool × Bool) := do
  let letter : Char := input
  return ((Formal.Unicode.isAlphabetic letter), (Formal.Unicode.isNumeric letter), (Formal.Unicode.isAlphanumeric letter), (Formal.Unicode.isLowercase letter), (Formal.Unicode.isUppercase letter))

def kinds.inputs : List Char := ['a', '1']

def kinds_never_stops : Prop := ∀ input : Char, (kinds input).isSome = true

end Kinds
