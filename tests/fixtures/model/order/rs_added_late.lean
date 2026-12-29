namespace AddedLate

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs added_late -/
def added_late (input : (List Int) × Int) : Option ((List Int) × Int) := do
  let mut items : List Int := input.1
  let count : Int := input.2
  let mut items'1 : (List Int) := items
  let mut «at» : Int := 0
  let v'2 ← (usize («at» + 1))
  «at» := v'2
  let v'3 : Int := «at»
  let v'4 ← (Lang.item items'1 v'3)
  let v'5 ← (u8 (v'4 + count))
  items'1 := (List.set items'1 (Int.toNat v'3) v'5)
  return (items'1, «at»)

def added_late.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def added_late.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def added_late_never_stops : Prop := ∀ input : (List Int) × Int, added_late.valid input = true → (added_late input).isSome = true

end AddedLate
