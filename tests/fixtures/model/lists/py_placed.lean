namespace Placed

def Int.samples : List Int := [0, 1, -1, 2, 7, 6, 8]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.between {α : Type} (xs : List α) (a b : Int) : List α :=
  let from_end (n : Int) : Nat := (if n < 0 then n + Int.ofNat xs.length else n).toNat
  (xs.take (from_end b)).drop (from_end a)

/-- code: code.py placed -/
def placed (input : (List Int) × Int) : Option (List Int) := do
  let xs : List Int := input.1
  let «at» : Int := input.2
  let mut ys : (List Int) := (Lang.between xs 0 (Int.ofNat (List.length xs)))
  let zs : (List Int) := (ys ++ [«at»])
  let v'1 : Int := (if «at» < 0 then «at» + Int.ofNat (List.length ys) else «at»)
  let v'2 ← (Lang.item ys v'1)
  ys := (List.set ys (Int.toNat v'1) 7)
  ys := (ys ++ zs)
  let v'3 : Int := (if (-1) < 0 then (-1) + Int.ofNat (List.length ys) else (-1))
  let v'4 ← (Lang.item ys v'3)
  ys := (List.set ys (Int.toNat v'3) (v'4 - 1))
  return ys

def placed.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def placed_never_stops : Prop := ∀ input : (List Int) × Int, (placed input).isSome = true

end Placed
