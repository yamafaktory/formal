namespace ChosenBy

def Int.samples : List Int := [0, 1, -1, 2, 255, 5, 4, 6, 3]

def Lang.oneBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.good {α ε : Type} : Result α ε → Option α
  | .ok x => some x
  | .error _ => none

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

def Lang.highestByKey {α : Type} (xs : List (Int × α)) : Option α :=
  (xs.foldl (fun held x => match held with
    | some y => some (if y.1 > x.1 then y else x)
    | none => some x) none).map (·.2)

def Lang.lowestByKey {α : Type} (xs : List (Int × α)) : Option α :=
  (xs.foldl (fun held x => match held with
    | some y => some (if y.1 > x.1 then x else y)
    | none => some x) none).map (·.2)

def Lang.highestBy {α : Type} (xs : List α) (f : α → Int) : Option α :=
  highestByKey (xs.map fun x => (f x, x))

def Lang.lowestBy {α : Type} (xs : List α) (f : α → Int) : Option α :=
  lowestByKey (xs.map fun x => (f x, x))

def Lang.highestWith {α β : Type} (xs : List α) (_ more : β → Bool) (f : α → α → β) : Option α :=
  xs.foldl (fun held x => match held with
    | some y => some (if more (f y x) then y else x)
    | none => some x) none

def Lang.lowestWith {α β : Type} (xs : List α) (_ more : β → Bool) (f : α → α → β) : Option α :=
  xs.foldl (fun held x => match held with
    | some y => some (if more (f y x) then x else y)
    | none => some x) none

def Lang.lastPlaceOf {α : Type} (xs : List α) (f : α → Bool) : Option Int :=
  (xs.reverse.findIdx? f).map fun n => Int.ofNat (xs.length - 1 - n)

def Lang.partitionPoint {α : Type} (xs : List α) (f : α → Bool) : Int :=
  match searched xs (fun b => b) (fun b => !b) f with
  | .ok n => n
  | .error n => n

def Lang.searchedFor (xs : List Int) (n : Int) : Lang.Result Int Int :=
  searched xs (fun x => decide (x < n)) (fun x => decide (x > n)) fun x => x

def Lang.reduced {α : Type} : List α → (α → α → α) → Option α
  | [], _ => none
  | x :: xs, f => some (xs.foldl f x)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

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

/-- code: code.rs chosen_by -/
def chosen_by (input : (List Int) × Int) : Option ((List (Option Int)) × (Option Int) × Int × (Option Int)) := do
  let v : List Int := input.1
  let n : Int := input.2
  let v'10 : (Option Int) := (Lang.highestBy v (fun (v'1 : Int) => (Int.tmod v'1 3)))
  let v'9 : (Option Int) := (Lang.lowestBy v (fun (v'2 : Int) => (Int.tmod v'2 3)))
  let v'8 : (List Int) := v
  let v'7 := fun (v'3 : Int) (v'4 : Int) => Id.run do
    let v'5 : Int := (Int.tmod v'3 4)
    let v'6 : Int := (Int.tmod v'4 4)
    return (if (decide (v'5 < v'6)) then Ordering.Less else if (decide (v'5 > v'6)) then Ordering.Greater else Ordering.Equal)
  return ([v'10, v'9, (Lang.highestWith v'8 (fun o => (Ordering.isLess o)) (fun o => (Ordering.isGreater o)) v'7), (Lang.lowestWith v (fun o => (Ordering.isLess o)) (fun o => (Ordering.isGreater o)) (fun (v'11 : Int) (v'12 : Int) => (if (decide (v'12 < v'11)) then Ordering.Less else if (decide (v'12 > v'11)) then Ordering.Greater else Ordering.Equal))), (Lang.reduced v (fun (v'13 : Int) (v'14 : Int) => (Lang.oneBits (u8.wrap (v'13 * 3)) v'14)))], (Lang.lastPlaceOf v (fun (v'15 : Int) => (decide (v'15 > n)))), (Lang.partitionPoint v (fun (v'16 : Int) => (decide (v'16 < n)))), (Lang.good (Lang.searchedFor v n)))

def chosen_by.valid (input : (List Int) × Int) : Bool := input.1.length == 5 && input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def chosen_by.inputs : List ((List Int) × Int) := [([0, 0, 0, 0, 0], 0), ([1, 2, 3, 4, 5], 1), ([2, 4, 6, 8, 10], 2), ([3, 6, 9, 12, 15], 3), ([4, 8, 12, 16, 20], 4)]

def chosen_by_never_stops : Prop := ∀ input : (List Int) × Int, chosen_by.valid input = true → (chosen_by input).isSome = true

end ChosenBy
