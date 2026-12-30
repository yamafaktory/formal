namespace Changed

def Int.samples : List Int := [0, 1, -1, 2, 255, 18446744073709551615, 5, 4, 6, 3]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.take {α : Type} (xs : List α) (n : Int) : List α := xs.take n.toNat

def Lang.sorted (xs : List Int) : List Int := xs.mergeSort

def Lang.sortedWith {α β : Type} (xs : List α) (less more : β → Bool) (f : α → α → β) :
    Option (List α) :=
  let before := fun (a b : α × Nat) => less (f a.1 b.1) || (!more (f a.1 b.1) && decide (a.2 < b.2))
  let sorted := xs.zipIdx.mergeSort fun a b => before a b
  let fair := xs.all fun a => xs.all fun b => less (f a b) == more (f b a)
  if fair && decide (sorted.Pairwise fun a b => before a b = true) then some (sorted.map (·.1))
  else none

def Lang.restFrom {α : Type} (xs : List α) (n : Int) : Option (List α) :=
  if n ≤ Int.ofNat xs.length then some (xs.drop n.toNat) else none

def Lang.turnedLeft {α : Type} (xs : List α) (n : Int) : Option (List α) :=
  if n ≤ Int.ofNat xs.length then some (xs.drop n.toNat ++ xs.take n.toNat) else none

def Lang.turnedRight {α : Type} (xs : List α) (n : Int) : Option (List α) :=
  if n ≤ Int.ofNat xs.length then turnedLeft xs (Int.ofNat xs.length - n) else none

def Lang.withoutSwapped {α : Type} (xs : List α) (n : Int) : List α :=
  match xs.getLast? with
  | some last => (xs.set n.toNat last).dropLast
  | none => []

def Lang.withoutRepeatsBy {α β : Type} [BEq β] (xs : List α) (f : α → β) : List α :=
  (xs.foldl (fun held x => match held with
    | y :: _ => if f y == f x then held else x :: held
    | [] => [x]) []).reverse

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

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

/-- code: code.rs changed -/
def changed (input : (List Int) × Int) : Option ((List (List Int)) × (List Int)) := do
  let v : List Int := input.1
  let n : Int := input.2
  let mut by_order : (List Int) := v
  let v'1 : (List Int) := by_order
  let v'2 : Unit := ()
  let v'3 : (List Int) := v'1
  let v'8 := fun (v'4 : Int) (v'5 : Int) => Id.run do
    let v'6 : Int := (Int.tmod v'5 4)
    let v'7 : Int := (Int.tmod v'4 4)
    return (if (decide (v'6 < v'7)) then Ordering.Less else if (decide (v'6 > v'7)) then Ordering.Greater else Ordering.Equal)
  let v'9 ← (Lang.sortedWith v'3 (fun o => (Ordering.isLess o)) (fun o => (Ordering.isGreater o)) v'8)
  by_order := v'9
  let mut left : (List Int) := v
  let v'10 : (List Int) := left
  let v'11 : (List Int) := v'10
  let v'12 ← (Lang.turnedLeft v'11 n)
  left := v'12
  let mut right : (List Int) := v
  let v'13 : (List Int) := right
  let v'14 : (List Int) := v'13
  let v'15 ← (Lang.turnedRight v'14 n)
  right := v'15
  let mut head : (List Int) := v
  let v'16 : (List Int) := head
  let v'17 : (List Int) := v'16
  let v'18 ← (Lang.restFrom v'17 n)
  let v'19 : (List Int) := v'18
  head := (Lang.take v'17 n)
  let tail : (List Int) := v'19
  let mut rest : (List Int) := v
  let v'20 : (List Int) := rest
  let v'21 : Unit := ()
  let v'22 : (List Int) := v'20
  rest := (Lang.withoutRepeatsBy v'22 (fun (v'23 : Int) => (Int.tdiv v'23 2)))
  let mut taken : (List Int) := v
  let v'24 : (List Int) := taken
  let v'25 : Int := (Int.tmod n 5)
  let v'26 : (List Int) := v'24
  let v'27 ← (Lang.item v'26 v'25)
  let v'28 : Int := v'27
  taken := (Lang.withoutSwapped v'26 v'25)
  let out : Int := v'28
  return ([by_order, left, right, head, tail, rest, taken], [out])

def changed.valid (input : (List Int) × Int) : Bool := input.1.length == 5 && input.1.all (fun x0 => (u8 x0).isSome) && (usize input.2).isSome

def changed.inputs : List ((List Int) × Int) := [([0, 0, 0, 0, 0], 0), ([1, 2, 3, 4, 5], 1), ([2, 4, 6, 8, 10], 2), ([3, 6, 9, 12, 15], 3), ([4, 8, 12, 16, 20], 4)]

def changed_never_stops : Prop := ∀ input : (List Int) × Int, changed.valid input = true → (changed input).isSome = true

end Changed
