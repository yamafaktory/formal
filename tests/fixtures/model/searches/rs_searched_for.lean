namespace SearchedFor

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807]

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

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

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

/-- code: code.rs searched_for -/
def searched_for (input : (List Int) × Int) : Option (Bool × Int) := do
  let items : List Int := input.1
  let n : Int := input.2
  let v'2 : (Lang.Result Int Int) := (Lang.searched items (fun o => (Ordering.isLess o)) (fun o => (Ordering.isGreater o)) (fun (v'1 : Int) => (if (decide (v'1 < n)) then Ordering.Less else if (decide (v'1 > n)) then Ordering.Greater else Ordering.Equal)))
  let v'3 : (Bool × Int) ← if (Lang.isGood v'2) then
    let «at» : Int := (Option.getD (Lang.good v'2) default)
    pure (true, «at»)
  else
    let «at» : Int := (Option.getD (Lang.bad v'2) default)
    pure (false, «at»)
  return v'3

def searched_for.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def searched_for.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def searched_for_never_stops : Prop := ∀ input : (List Int) × Int, searched_for.valid input = true → (searched_for input).isSome = true

end SearchedFor
