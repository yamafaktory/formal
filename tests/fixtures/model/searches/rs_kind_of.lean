namespace KindOf

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 3, 5, 4, 6, 8, 7, 9, 10, 11, 20, 19, 21, 30, 29, 31, 32, 40, 39, 41, 99, 98, 100]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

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

def Lang.mappedOrStop {α β : Type} (x : Option α) (f : α → Option β) : Option (Option β) :=
  match x with
  | some x => (f x).map some
  | none => some none

def Lang.halvedOrStop {α : Type} (above : α → Option Bool) (xs : List α) :
    Nat → Nat → Nat → Option Nat
  | 0, base, _ => some base
  | fuel + 1, base, size =>
    if size ≤ 1 then some base
    else match xs[base + size / 2]? with
      | none => none
      | some x => match above x with
        | none => none
        | some true => halvedOrStop above xs fuel base (size - size / 2)
        | some false => halvedOrStop above xs fuel (base + size / 2) (size - size / 2)

def Lang.searchedOrStop {α β : Type} (xs : List α) (less more : β → Bool)
    (f : α → Option β) : Option (Lang.Result Int Int) :=
  if xs.isEmpty then some (.error 0)
  else match halvedOrStop (fun x => (f x).map more) xs xs.length 0 xs.length with
    | none => none
    | some base => match xs[base]? with
      | none => none
      | some x => (f x).map fun order =>
        if less order then .error (Int.ofNat (base + 1))
        else if more order then .error (Int.ofNat base)
        else .ok (Int.ofNat base)

def Lang.searched {α β : Type} (xs : List α) (less more : β → Bool) (f : α → β) :
    Lang.Result Int Int :=
  (searchedOrStop xs less more fun x => some (f x)).getD (.error 0)

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

inductive Kind where
  | Low
  | High
  | Other (x0 : Int)
  deriving DecidableEq, Repr, Inhabited

def Kind.fits : Kind → Bool
  | .Low  => true
  | .High  => true
  | .Other y0 => (u32 y0).isSome

inductive Ordering where
  | Less
  | Equal
  | Greater
  deriving DecidableEq, Repr, Inhabited

def Ordering.isLess : Ordering → Bool
  | .Less => true
  | _ => false

def Ordering.isGreater : Ordering → Bool
  | .Greater => true
  | _ => false

/-- code: code.rs kind_of -/
def kind_of (input : Int) : Option (Int × Int × Kind) := do
  let n : Int := input
  let v'5 : (List (Int × Int × Kind)) := [(2, 5, Kind.Low), (8, 8, Kind.High), (10, 20, (Kind.Other 3)), (30, 31, Kind.Low), (40, 99, Kind.High)]
  let v'4 := fun (v'1 : (Int × Int × Kind)) => Id.run do
    let v'3 : Ordering ← if ((decide (v'1.1 ≤ n)) && (decide (n ≤ v'1.2.1))) then
      pure Ordering.Equal
    else
      let v'2 : Ordering ← if (decide (v'1.2.1 < n)) then
        pure Ordering.Less
      else
        pure Ordering.Greater
      pure v'2
    return v'3
  let v'6 : (Lang.Result Int Int) := (Lang.searched v'5 (fun o => (Ordering.isLess o)) (fun o => (Ordering.isGreater o)) v'4)
  let v'18 : (Int × Int × Kind) ← if (Lang.isGood v'6) then
    let «at» : Int := (Option.getD (Lang.good v'6) default)
    let v'7 ← (Lang.item [(2, 5, Kind.Low), (8, 8, Kind.High), (10, 20, (Kind.Other 3)), (30, 31, Kind.Low), (40, 99, Kind.High)] «at»)
    pure v'7
  else
    let «at» : Int := (Option.getD (Lang.bad v'6) default)
    let v'12 : Int ← if (decide («at» > 0)) then
      let v'9 : (List (Int × Int × Kind)) := [(2, 5, Kind.Low), (8, 8, Kind.High), (10, 20, (Kind.Other 3)), (30, 31, Kind.Low), (40, 99, Kind.High)]
      let v'8 ← (usize («at» - 1))
      let v'10 ← (Lang.item v'9 v'8)
      let v'11 ← (u32 (v'10.2.1 + 1))
      pure v'11
    else
      pure 0
    let v'16 : (Option (Int × Int × Kind)) := (Lang.item [(2, 5, Kind.Low), (8, 8, Kind.High), (10, 20, (Kind.Other 3)), (30, 31, Kind.Low), (40, 99, Kind.High)] «at»)
    let v'15 := fun (v'13 : (Int × Int × Kind)) => do
      let v'14 ← (u32 (v'13.1 - 1))
      return v'14
    let v'17 ← (Lang.mappedOrStop v'16 v'15)
    pure (v'12, (Option.getD v'17 4294967295), (Kind.Other 7))
  return v'18

def kind_of.valid (input : Int) : Bool := (u32 input).isSome

def kind_of.inputs : List Int := [0, 1]

def kind_of_never_stops : Prop := ∀ input : Int, kind_of.valid input = true → (kind_of input).isSome = true

end KindOf
