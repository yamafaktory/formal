import Formal.Unicode

namespace Slug

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.those {α : Type} (xs : List α) (f : α → Bool) : List α := xs.filter f

def Lang.anyOf {α : Type} (xs : List α) (f : α → Bool) : Bool := xs.any f

def Lang.splitWhere (text : List Char) (f : Char → Bool) : List (List Char) :=
  text.foldr (init := [[]]) fun c parts =>
    if f c then [] :: parts else (c :: parts.headD []) :: parts.tail

/-- code: code.rs slug -/
def slug (input : List Char) : Option (List (List Char)) := do
  let text : List Char := input
  return (Lang.each (Lang.those (Lang.splitWhere text (fun (v'1 : Char) => (!(Formal.Unicode.isAlphanumeric v'1)))) (fun (v'2 : (List Char)) => (Lang.anyOf v'2 (fun (v'3 : Char) => (Formal.Unicode.isAlphabetic v'3))))) (fun (v'4 : (List Char)) => (Formal.Unicode.lower v'4)))

def slug.inputs : List (List Char) := [[], ['a', '1']]

def slug_never_stops : Prop := ∀ input : List Char, (slug input).isSome = true

end Slug
