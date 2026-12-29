namespace PickyText

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.decimal (n : Int) : List Char := (toString n).toList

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

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Picky where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def Picky.fits (p : Picky) : Bool := (u8 p.x0).isSome

def Picky_fmt (input : Picky × (List Char)) : Option ((Lang.Result Unit Unit) × (List Char)) := do
  let self : Picky := input.1
  let mut f : List Char := input.2
  f := (f ++ (("<".toList) ++ (Lang.decimal self.x0)))
  if (self.x0 == 1) then
    return ((Lang.Result.error ()), f)
  let v'1 : (List Char) := f
  let v'2 : (List Char) := (">".toList)
  let v'3 : (List Char) := v'1
  f := (List.append v'3 v'2)
  return ((Lang.Result.ok () : Lang.Result Unit Unit), f)

/-- code: code.rs picky_text -/
def picky_text (input : Int) : Option (List Char) := do
  let n : Int := input
  let v'4 ← (Lang.wroteAll [(fun _ => some (.ok (), ("[".toList))), (fun _ => Picky_fmt (({ x0 := n } : Picky), [])), (fun _ => some (.ok (), ("]".toList)))])
  let v'5 ← (Lang.fullyWritten v'4)
  return v'5

def picky_text.valid (input : Int) : Bool := (u8 input).isSome

def picky_text.inputs : List Int := [0, 1]

def picky_text_never_stops : Prop := ∀ input : Int, picky_text.valid input = true → (picky_text input).isSome = true

end PickyText
