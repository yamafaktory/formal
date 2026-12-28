namespace Merged

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 3, 4, 10, 9, 11]

def Lang.eachOrStop {α β : Type} (xs : List α) (f : α → Option β) : Option (List β) := xs.mapM f

def Lang.inOrder {α : Type} [Ord α] (xs : List α) : Bool :=
  (xs.zip (xs.drop 1)).all fun (x, y) => compare x y == .lt

def Lang.withItem {α : Type} [Ord α] : List α → α → List α
  | [], x => [x]
  | y :: rest, x => match compare x y with
    | .lt => x :: y :: rest
    | .eq => y :: rest
    | .gt => y :: withItem rest x

def Lang.withItems {α : Type} [Ord α] (xs ys : List α) : List α := ys.foldl withItem xs

def Lang.setOf {α : Type} [Ord α] (xs : List α) : List α := withItems [] xs

def Lang.withoutItem {α : Type} [BEq α] (xs : List α) (x : α) : List α :=
  xs.filter fun y => !(y == x)

def Lang.united {α : Type} [Ord α] (xs ys : List α) : List α := withItems xs ys

def Lang.onlyFirst {α : Type} [BEq α] (xs ys : List α) : List α := xs.filter fun x => !ys.contains x

def Lang.subset {α : Type} [BEq α] (xs ys : List α) : Bool := xs.all ys.contains

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs merged -/
def merged (input : (List Int) × (List Int)) : Option (List Int) := do
  let left : List Int := input.1
  let xs : List Int := input.2
  let right : (List Int) := (Lang.setOf xs)
  let mut both : (List Int) := left
  let v'1 : (List Int) := both
  both := (Lang.united v'1 right)
  let v'2 : (List Int) := both
  let v'3 : Bool := (List.contains v'2 3)
  both := (Lang.withoutItem v'2 3)
  let gone : Bool := v'3
  let apart : (List Int) := (Lang.onlyFirst left right)
  for v'4 in apart do
    let x : Int := v'4
    let v'5 : (List Int) := both
    let v'6 : Bool := (List.contains v'5 x)
    both := (Lang.withoutItem v'5 x)
    pure ()
  if (gone && (Lang.subset left right)) then
    return apart
  let v'10 : (List Int) := both
  let v'9 := fun (v'7 : Int) => do
    let v'8 ← (i64 (Int.tdiv v'7 10))
    return (Int.tmod v'7 10)
  let v'11 ← (Lang.eachOrStop v'10 v'9)
  return v'11

def merged.valid (input : (List Int) × (List Int)) : Bool := (Lang.inOrder input.1) && input.1.all (fun x0 => (i64 x0).isSome) && input.2.all (fun x0 => (i64 x0).isSome)

def merged.inputs : List ((List Int) × (List Int)) := [((Lang.setOf [0, 0]), [0]), ((Lang.setOf [0, 1]), [1]), ((Lang.setOf [0, 2]), [2]), ((Lang.setOf [0, 3]), [3]), ((Lang.setOf [0, 4]), [4])]

def merged_never_stops : Prop := ∀ input : (List Int) × (List Int), merged.valid input = true → (merged input).isSome = true

end Merged
