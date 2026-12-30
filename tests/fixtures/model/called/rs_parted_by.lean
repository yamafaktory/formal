namespace PartedBy

def Int.samples : List Int := [0, 1, -1, 2, 255, 5, 4, 6, 3]

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.chunksFrom {α : Type} (n : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, xs => xs.take n :: chunksFrom n fuel (xs.drop n)

def Lang.chunks {α : Type} (xs : List α) (n : Int) : Option (List (List α)) :=
  if n ≤ 0 then none else some (chunksFrom n.toNat xs.length xs)

def Lang.takeWhile {α : Type} (xs : List α) (f : α → Bool) : List α := xs.takeWhile f

def Lang.skipWhile {α : Type} (xs : List α) (f : α → Bool) : List α := xs.dropWhile f

def Lang.mapWhile {α β : Type} : List α → (α → Option β) → List β
  | [], _ => []
  | x :: xs, f => match f x with
    | some y => y :: mapWhile xs f
    | none => []

def Lang.partsWhere {α : Type} (xs : List α) (f : α → Bool) : List (List α) :=
  xs.foldr (fun x parts => match parts with
    | part :: rest => if f x then [] :: part :: rest else (x :: part) :: rest
    | [] => [[x]]) [[]]

def Lang.sameList {α : Type} [BEq α] (xs ys : List α) : Bool := xs == ys

def Lang.isSorted (xs : List Int) : Bool := (xs.zip xs.tail).all fun (a, b) => decide (a ≤ b)

def Lang.isSortedBy {α : Type} (xs : List α) (f : α → Int) : Bool := isSorted (xs.map f)

def Lang.backChunks {α : Type} (xs : List α) (n : Int) : Option (List (List α)) :=
  (chunks xs.reverse n).map fun parts => parts.map List.reverse

def Lang.runsOf {α : Type} : List α → (α → α → Bool) → List (List α)
  | [], _ => []
  | [x], _ => [[x]]
  | x :: y :: xs, f => match runsOf (y :: xs) f with
    | part :: rest => if f x y then (x :: part) :: rest else [x] :: part :: rest
    | [] => [[x]]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs parted_by -/
def parted_by (input : (List Int) × Int) : Option ((List (List Int)) × (List (List Int)) × (List (List Int)) × (List Bool)) := do
  let v : List Int := input.1
  let n : Int := input.2
  let v'11 : (List (List Int)) := [(Lang.takeWhile v (fun (v'1 : Int) => (decide (v'1 < n)))), (Lang.skipWhile v (fun (v'2 : Int) => (decide (v'2 < n)))), (Lang.mapWhile v (fun (v'3 : Int) => (u8 (v'3 - 1))))]
  let v'10 : (List (List Int)) := (Lang.each (Lang.partsWhere v (fun (v'4 : Int) => (v'4 == n))) (fun (v'5 : (List Int)) => v'5))
  let v'6 ← (Lang.backChunks v 2)
  return (v'11, v'10, (Lang.each (List.append v'6 (Lang.runsOf v (fun (v'7 : Int) (v'8 : Int) => (decide (v'7 ≤ v'8))))) (fun (v'9 : (List Int)) => v'9)), [(Lang.isSorted v), (Lang.isSortedBy v (fun (v'12 : Int) => (Int.tmod v'12 2))), (Lang.sameList v [n])])

def parted_by.valid (input : (List Int) × Int) : Bool := input.1.length == 5 && input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def parted_by.inputs : List ((List Int) × Int) := [([0, 0, 0, 0, 0], 0), ([1, 2, 3, 4, 5], 1), ([2, 4, 6, 8, 10], 2), ([3, 6, 9, 12, 15], 3), ([4, 8, 12, 16, 20], 4)]

def parted_by_never_stops : Prop := ∀ input : (List Int) × Int, parted_by.valid input = true → (parted_by input).isSome = true

end PartedBy
