namespace HalfSet

def Int.samples : List Int := [0, 1, -1, 2, 255, 254, 256, 3]

def Lang.mapped {α β : Type} (x : Option α) (f : α → β) : Option β := x.map f

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.withItem {α : Type} [Ord α] : List α → α → List α
  | [], x => [x]
  | y :: rest, x => match compare x y with
    | .lt => x :: y :: rest
    | .eq => y :: rest
    | .gt => y :: withItem rest x

def Lang.withItems {α : Type} [Ord α] (xs ys : List α) : List α := ys.foldl withItem xs

def Lang.setOf {α : Type} [Ord α] (xs : List α) : List α := withItems [] xs

def Lang.allHeld {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some x :: xs => (allHeld xs).map (x :: ·)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def half_set.run (input : List Int) : Option (Option (List Int)) := do
  let items : List Int := input
  let v'4 : (List Int) := items
  let v'3 := fun (v'1 : Int) => Id.run do
    let v'2 : (Option Int) ← if (v'1 == 255) then
      pure none
    else
      pure (some (Int.tdiv v'1 2))
    return v'2
  return (Lang.mapped (Lang.allHeld (Lang.each v'4 v'3)) (fun (v'5 : (List Int)) => (Lang.setOf v'5)))

/-- code: code.rs half_set -/
def half_set (input : List Int) : List (Option (List Int)) := (half_set.run input).toList

def half_set.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def half_set.inputs : List (List Int) := [[0], [1]]

def half_set_never_stops : Prop := ∀ input : List Int, half_set.valid input = true → (half_set.run input).isSome = true

end HalfSet
