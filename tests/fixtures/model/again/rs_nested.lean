namespace Nested

def Lang.withoutStart {α : Type} [BEq α] (xs part : List α) : Option (List α) :=
  if part.isPrefixOf xs then some (xs.drop part.length) else none

def Lang.withoutEnd {α : Type} [BEq α] (xs part : List α) : Option (List α) :=
  if part.isSuffixOf xs then some (xs.take (xs.length - part.length)) else none

def Lang.withoutStartChar (text : List Char) (c : Char) : Option (List Char) :=
  withoutStart text [c]

def Lang.withoutEndChar (text : List Char) (c : Char) : Option (List Char) :=
  withoutEnd text [c]

def Lang.thenHeld {α : Type} (b : Bool) (x : α) : Option α := if b then some x else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def nested.run (input : List Char) : Option (Option Int) := do
  let text : List Char := input
  let v'1 : (Option (List Char)) := (Lang.withoutStartChar text '(')
  if (!(Option.isSome v'1)) then
    return (Lang.thenHeld (List.isEmpty text) 0)
  let rest : (List Char) := (Option.getD v'1 default)
  let v'2 : (Option (List Char)) := (Lang.withoutEndChar rest ')')
  if (Option.isNone v'2) then
    return none
  let v'3 ← nested.run ((Option.getD v'2 default))
  let v'4 : (Option Int) := v'3
  if (Option.isNone v'4) then
    return none
  let inner : Int := (Option.getD v'4 default)
  let v'5 ← (usize (inner + 1))
  return (some v'5)
partial_fixpoint

/-- code: code.rs nested -/
def nested (input : List Char) : List (Option Int) := (nested.run input).toList

def nested.inputs : List (List Char) := [[], ['a', '1']]

def nested_never_stops : Prop := ∀ input : List Char, (nested.run input).isSome = true

end Nested
