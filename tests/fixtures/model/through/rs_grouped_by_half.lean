namespace GroupedByHalf

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 7, 6, 8, 4]

def Lang.heldElse {α : Type} (x : Option α) (f : Unit → α) : α := x.getD (f ())

def Lang.withEntry {κ ν : Type} [Ord κ] : List (κ × ν) → κ → ν → List (κ × ν)
  | [], k, v => [(k, v)]
  | (l, w) :: rest, k, v => match compare k l with
    | .lt => (k, v) :: (l, w) :: rest
    | .eq => (l, v) :: rest
    | .gt => (l, w) :: withEntry rest k v

def Lang.lookup {κ ν : Type} [BEq κ] (xs : List (κ × ν)) (k : κ) : Option ν := xs.lookup k

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs grouped_by_half -/
def grouped_by_half (input : List Int) : Option (List (Int × (List Int))) := do
  let items : List Int := input
  let mut groups : (List (Int × (List Int))) := []
  for v'1 in items do
    let item : Int := v'1
    let v'2 : Int := item
    let v'3 : Int := (Int.tdiv item 2)
    let v'4 : (Option (List Int)) := (Lang.lookup groups v'3)
    let v'5 : (List Int) := (Option.getD v'4 ([] : (List Int)))
    groups := (Lang.withEntry groups v'3 v'5)
    groups := (Lang.withEntry groups v'3 (v'5 ++ [v'2]))
    pure ()
  let v'6 : Int := 7
  let v'7 : (Option (List Int)) := (Lang.lookup groups v'6)
  let v'8 : (List Int) := (Lang.heldElse v'7 (fun (_ : Unit) => [1]))
  groups := (Lang.withEntry groups v'6 v'8)
  let v'9 : (List Int) := v'8
  let mut first : (List Int) := v'9
  first := (first ++ [2])
  groups := (Lang.withEntry groups v'6 first)
  let v'10 : (List Int) := first
  let mut again : (List Int) := v'10
  again := (again ++ [3])
  first := again
  groups := (Lang.withEntry groups v'6 first)
  return groups

def grouped_by_half.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def grouped_by_half.inputs : List (List Int) := [[0], [1]]

def grouped_by_half_never_stops : Prop := ∀ input : List Int, grouped_by_half.valid input = true → (grouped_by_half input).isSome = true

end GroupedByHalf
