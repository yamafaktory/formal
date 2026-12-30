namespace Placed

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 18446744073709551615, 7, 6, 8]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs placed -/
def placed (input : (List Int) × Int) : Option (List Int) := do
  let xs : List Int := input.1
  let «at» : Int := input.2
  let mut ys : (List Int) := xs
  let v'1 : Int := «at»
  let v'2 ← (Lang.item ys v'1)
  ys := (List.set ys (Int.toNat v'1) 7)
  let v'3 ← (Lang.item xs «at»)
  let v'4 ← (Lang.item ys 0)
  let v'5 ← (i64 (v'4 + v'3))
  ys := (List.set ys (Int.toNat 0) v'5)
  let v'6 ← (Lang.item xs 0)
  ys := (ys ++ [v'6])
  return ys

def placed.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (usize input.2).isSome

def placed.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def placed_never_stops : Prop := ∀ input : (List Int) × Int, placed.valid input = true → (placed input).isSome = true

end Placed
