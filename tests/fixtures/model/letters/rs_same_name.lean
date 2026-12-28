import Formal.Unicode

namespace SameName

def Lang.space (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (8192 ≤ n && n ≤ 8202) ||
    [32, 133, 160, 5760, 8232, 8233, 8239, 8287, 12288].contains n

def Lang.dropEnd {α : Type} (test : α → Bool) (xs : List α) : List α :=
  (xs.reverse.dropWhile test).reverse

def Lang.trim (text : List Char) : List Char := dropEnd space (text.dropWhile space)

/-- code: code.rs same_name -/
def same_name (input : (List Char) × (List Char)) : Option Bool := do
  let first : List Char := input.1
  let second : List Char := input.2
  return ((Formal.Unicode.lower (Lang.trim first)) == (Formal.Unicode.lower (Lang.trim second)))

def same_name.inputs : List ((List Char) × (List Char)) := [([], []), (['a', '1'], ['a', '1'])]

def same_name_never_stops : Prop := ∀ input : (List Char) × (List Char), (same_name input).isSome = true

end SameName
