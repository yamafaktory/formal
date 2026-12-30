import Formal.Unicode

namespace Loudly

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.good {α ε : Type} : Result α ε → Option α
  | .ok x => some x
  | .error _ => none

def Lang.bad {α ε : Type} : Result α ε → Option ε
  | .ok _ => none
  | .error x => some x

def Lang.isGood {α ε : Type} (r : Result α ε) : Bool := (good r).isSome

def Lang.isBad {α ε : Type} (r : Result α ε) : Bool := (bad r).isSome

def Lang.splitFrom (part : List Char) : Nat → List Char → List Char → List (List Char)
  | 0, held, rest => [held.reverse ++ rest]
  | _, held, [] => [held.reverse]
  | fuel + 1, held, c :: rest =>
    if part.isPrefixOf (c :: rest) then
      held.reverse :: splitFrom part fuel [] ((c :: rest).drop part.length)
    else splitFrom part fuel (c :: held) rest

def Lang.splitAt (text part : List Char) : List (List Char) :=
  if part.isEmpty then [] :: text.map ([·]) ++ [[]] else splitFrom part text.length [] text

def Lang.splitAtChar (text : List Char) (c : Char) : List (List Char) := splitAt text [c]

def Lang.wroteAll : List (Unit → Option (Result Unit Unit × List Char)) →
    Option (Result Unit Unit × List Char)
  | [] => some (.ok (), [])
  | f :: fs => do
    let one ← f ()
    if isBad one.1 then
      return one
    let rest ← wroteAll fs
    return (rest.1, one.2 ++ rest.2)

def Lang.fullyWritten (held : Result Unit Unit × List Char) : Option (List Char) :=
  if isGood held.1 then some held.2 else none

structure Loud (T : Type) where
  x0 : T
  deriving DecidableEq, Repr, Inhabited

def Loud.fits {T : Type} (fitsT : T → Bool) (p : Loud T) : Bool := (fitsT p.x0)

def loud (input : (List Char) × (List Char)) : Option ((Lang.Result Unit Unit) × (List Char)) := do
  let text : List Char := input.1
  let mut f : List Char := input.2
  for v'4 in text do
    let letter : Char := v'4
    f := (f ++ (Formal.Unicode.toUpper letter))
    pure ()
  return ((Lang.Result.ok ()), f)

def join_words'1 (input : (List Char) × (List Char)) : Option ((Lang.Result Unit Unit) × (List Char)) := do
  let text : List Char := input.1
  let mut f : List Char := input.2
  let mut first : Bool := true
  for v'1 in (Lang.splitAtChar text ' ') do
    let held : (List Char) := v'1
    if (!first) then
      f := (f ++ ("_".toList))
      let v'2 : (Lang.Result Unit Unit) := (Lang.Result.ok () : Lang.Result Unit Unit)
      let v'3 : (Lang.Result Unit Unit) := v'2
      if (Lang.isBad v'3) then
        return ((Lang.Result.error (Option.getD (Lang.bad v'3) default)), f)
      pure ()
    first := false
    let v'5 ← loud (held, f)
    f := v'5.2
    let v'6 : (Lang.Result Unit Unit) := v'5.1
    if (Lang.isBad v'6) then
      return ((Lang.Result.error (Option.getD (Lang.bad v'6) default)), f)
    pure ()
  return ((Lang.Result.ok ()), f)

def Loud_fmt (input : (Loud (List Char)) × (List Char)) : Option ((Lang.Result Unit Unit) × (List Char)) := do
  let self : Loud (List Char) := input.1
  let mut f : List Char := input.2
  let v'7 ← join_words'1 (self.x0, f)
  f := v'7.2
  return (v'7.1, f)

/-- code: code.rs loudly -/
def loudly (input : List Char) : Option (List Char) := do
  let text : List Char := input
  let v'8 ← (Lang.wroteAll [(fun _ => Loud_fmt (({ x0 := text } : (Loud (List Char))), []))])
  let v'9 ← (Lang.fullyWritten v'8)
  return v'9

def loudly.inputs : List (List Char) := [[], ['a', '1']]

def loudly_never_stops : Prop := ∀ input : List Char, (loudly input).isSome = true

end Loudly
