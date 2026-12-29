namespace RestMarked

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

def Lang.cut {α : Type} (xs : List α) (a b : Int) : Option (List α) :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ Int.ofNat xs.length then some ((xs.take b.toNat).drop a.toNat) else none

def Lang.putBack {α : Type} (xs : List α) (at' : Int) (ys : List α) : List α :=
  xs.take at'.toNat ++ ys ++ xs.drop (at'.toNat + ys.length)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

/-- code: code.rs rest_marked -/
def rest_marked (input : (List Int) × Int) : Option (List Int) := do
  let mut items : List Int := input.1
  let count : Int := input.2
  let mut items'1 : (List Int) := items
  let v'2 ← (Lang.cut items'1 1 (Int.ofNat (List.length items'1)))
  for v'3 in (Lang.range 0 (Int.ofNat (List.length v'2))) do
    let v'4 ← (Lang.cut items'1 1 (Int.ofNat (List.length items'1)))
    let v'5 ← (Lang.item v'4 v'3)
    let mut item : Int := v'5
    item := (u8.wrap (item + count))
    items'1 := (Lang.putBack items'1 1 (List.set v'4 (Int.toNat v'3) item))
    pure ()
  return items'1

def rest_marked.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def rest_marked.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def rest_marked_never_stops : Prop := ∀ input : (List Int) × Int, rest_marked.valid input = true → (rest_marked input).isSome = true

end RestMarked
