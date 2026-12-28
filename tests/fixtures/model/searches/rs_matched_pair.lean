namespace MatchedPair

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

def Kind.isLow : Kind → Bool
  | .Low => true
  | _ => false

def Kind.isHigh : Kind → Bool
  | .High => true
  | _ => false

def Kind.isOther : Kind → Bool
  | .Other _ => true
  | _ => false

def Kind.getOther : Kind → Int
  | .Other x0 => (x0)
  | _ => default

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

def kind_of (input : Int) : Option (Int × Int × Kind) := do
  let n : Int := input
  let v'6 : (List (Int × Int × Kind)) := [(2, 5, Kind.Low), (8, 8, Kind.High), (10, 20, (Kind.Other 3)), (30, 31, Kind.Low), (40, 99, Kind.High)]
  let v'5 := fun (v'2 : (Int × Int × Kind)) => Id.run do
    let v'4 : Ordering ← if ((decide (v'2.1 ≤ n)) && (decide (n ≤ v'2.2.1))) then
      pure Ordering.Equal
    else
      let v'3 : Ordering ← if (decide (v'2.2.1 < n)) then
        pure Ordering.Less
      else
        pure Ordering.Greater
      pure v'3
    return v'4
  let v'7 : (Lang.Result Int Int) := (Lang.searched v'6 (fun o => (Ordering.isLess o)) (fun o => (Ordering.isGreater o)) v'5)
  let v'19 : (Int × Int × Kind) ← if (Lang.isGood v'7) then
    let «at» : Int := (Option.getD (Lang.good v'7) default)
    let v'8 ← (Lang.item [(2, 5, Kind.Low), (8, 8, Kind.High), (10, 20, (Kind.Other 3)), (30, 31, Kind.Low), (40, 99, Kind.High)] «at»)
    pure v'8
  else
    let «at» : Int := (Option.getD (Lang.bad v'7) default)
    let v'13 : Int ← if (decide («at» > 0)) then
      let v'10 : (List (Int × Int × Kind)) := [(2, 5, Kind.Low), (8, 8, Kind.High), (10, 20, (Kind.Other 3)), (30, 31, Kind.Low), (40, 99, Kind.High)]
      let v'9 ← (usize («at» - 1))
      let v'11 ← (Lang.item v'10 v'9)
      let v'12 ← (u32 (v'11.2.1 + 1))
      pure v'12
    else
      pure 0
    let v'17 : (Option (Int × Int × Kind)) := (Lang.item [(2, 5, Kind.Low), (8, 8, Kind.High), (10, 20, (Kind.Other 3)), (30, 31, Kind.Low), (40, 99, Kind.High)] «at»)
    let v'16 := fun (v'14 : (Int × Int × Kind)) => do
      let v'15 ← (u32 (v'14.1 - 1))
      return v'15
    let v'18 ← (Lang.mappedOrStop v'17 v'16)
    pure (v'13, (Option.getD v'18 4294967295), (Kind.Other 7))
  return v'19

/-- code: code.rs matched_pair -/
def matched_pair (input : Int × Int) : Option Int := do
  let n : Int := input.1
  let m : Int := input.2
  let v'21 := fun (v'1 : Int) => do
    let v'20 ← kind_of (v'1)
    return v'20.2.2
  let v'22 ← (v'21 n)
  let v'25 := fun (v'23 : Int) => do
    let v'24 ← kind_of (v'23)
    return v'24.2.2
  let v'26 ← (v'25 m)
  let v'27 : (Kind × Kind) := (v'22, v'26)
  let v'33 : Int ← if (((Kind.isLow v'27.1)) && ((Kind.isHigh v'27.2))) then
    pure 1
  else
    let v'32 : Int ← if (((Kind.isLow v'27.1))) then
      pure 2
    else
      let v'31 : Int ← if (((Kind.isOther v'27.1)) && (((Kind.isLow v'27.2)) || ((Kind.isHigh v'27.2)))) then
        let held : Int := (Kind.getOther v'27.1)
        pure held
      else
        let v'28 ← if (((Kind.isHigh v'27.1)) && ((Kind.isOther v'27.2))) then
          let held : Int := (Kind.getOther v'27.2)
          pure (decide (held > 3))
        else
          pure false
        let v'30 : Int ← if v'28 then
          let held : Int := (Kind.getOther v'27.2)
          let v'29 ← (u32 (held + 1))
          pure v'29
        else
          pure 0
        pure v'30
      pure v'31
    pure v'32
  return v'33

def matched_pair.valid (input : Int × Int) : Bool := (u32 input.1).isSome && (u32 input.2).isSome

def matched_pair.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def matched_pair_never_stops : Prop := ∀ input : Int × Int, matched_pair.valid input = true → (matched_pair input).isSome = true

end MatchedPair
