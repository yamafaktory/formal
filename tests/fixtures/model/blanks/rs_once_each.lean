namespace OnceEach

def Int.samples : List Int := [0, 1, -1, 2, 255, 5, 4, 6]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def step_on (input : Int) : Option (Int × Int) := do
  let mut i : Int := input
  let v'2 ← (usize (i + 1))
  i := v'2
  return (i, i)

/-- code: code.rs once_each -/
def once_each (input : List (List Int)) : Option ((List (List Int)) × Int) := do
  let mut rows : List (List Int) := input
  let mut rows'1 : (List (List Int)) := rows
  let mut i : Int := 0
  let v'2 ← step_on (i)
  i := v'2.2
  let v'3 : Int := v'2.1
  let v'4 ← (Lang.item rows'1 v'3)
  let v'5 : (List Int) := v'4
  rows'1 := (List.set rows'1 (Int.toNat v'3) (List.reverse v'5))
  let v'6 ← step_on (i)
  i := v'6.2
  let v'7 ← (usize (v'6.1 - 1))
  let v'8 ← (Lang.item rows'1 v'7)
  rows'1 := (List.set rows'1 (Int.toNat v'7) (v'8 ++ [5]))
  return (rows'1, i)

def once_each.valid (input : List (List Int)) : Bool := input.all (fun x0 => x0.all (fun x1 => (u8 x1).isSome))

def once_each.inputs : List (List (List Int)) := [[[0]], [[1]]]

def once_each_never_stops : Prop := ∀ input : List (List Int), once_each.valid input = true → (once_each input).isSome = true

end OnceEach
