namespace PairText

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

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

structure Pair where
  left : Picky
  right : Int
  deriving DecidableEq, Repr, Inhabited

def Pair.fits (p : Pair) : Bool := (Picky.fits p.left) && (u8 p.right).isSome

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

def Pair_fmt (input : Pair × (List Char)) : Option ((Lang.Result Unit Unit) × (List Char)) := do
  let self : Pair := input.1
  let mut f : List Char := input.2
  let v'4 ← (Lang.wroteAll [(fun _ => Picky_fmt (self.left, [])), (fun _ => Picky_fmt (({ x0 := self.right } : Picky), [])), (fun _ => some (.ok (), ("|".toList)))])
  f := (f ++ v'4.2)
  if (Lang.isBad v'4.1) then
    f := (f ++ ("?".toList))
    pure ()
  return ((Lang.Result.ok ()), f)

/-- code: code.rs pair_text -/
def pair_text (input : Int × Int) : Option (List Char) := do
  let left : Int := input.1
  let right : Int := input.2
  let pair : Pair := ({ left := ({ x0 := left } : Picky), right := right } : Pair)
  let v'5 ← (Lang.wroteAll [(fun _ => Pair_fmt (pair, []))])
  let v'6 ← (Lang.fullyWritten v'5)
  let v'7 ← (Lang.wroteAll [(fun _ => Pair_fmt (pair, [])), (fun _ => some (.ok (), (" ".toList))), (fun _ => some (.ok (), (Lang.decimal (Int.ofNat (Lang.size v'6)))))])
  let v'8 ← (Lang.fullyWritten v'7)
  return v'8

def pair_text.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def pair_text.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def pair_text_never_stops : Prop := ∀ input : Int × Int, pair_text.valid input = true → (pair_text input).isSome = true

end PairText
