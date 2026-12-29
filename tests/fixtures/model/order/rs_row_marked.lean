namespace RowMarked

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

def Lang.flat {α : Type} (xs : List (List α)) : List α := xs.flatten

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs row_marked -/
def row_marked (input : (List Int) × Int) : Option (List Int) := do
  let items : List Int := input.1
  let count : Int := input.2
  let mut rows : (List (List Int)) := [items, [count]]
  let v'1 ← (Lang.item rows 0)
  for v'2 in (Lang.range 0 (Int.ofNat (List.length v'1))) do
    let v'3 ← (Lang.item rows 0)
    let v'4 ← (Lang.item v'3 v'2)
    let mut item : Int := v'4
    item := count
    rows := (List.set rows (Int.toNat 0) (List.set v'3 (Int.toNat v'2) item))
    pure ()
  return (Lang.flat rows)

def row_marked.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def row_marked.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def row_marked_never_stops : Prop := ∀ input : (List Int) × Int, row_marked.valid input = true → (row_marked input).isSome = true

end RowMarked
