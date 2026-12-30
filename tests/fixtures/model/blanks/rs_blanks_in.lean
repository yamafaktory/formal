namespace BlanksIn

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4]

def Lang.those {α : Type} (xs : List α) (f : α → Bool) : List α := xs.filter f

def Lang.count {α : Type} (xs : List α) : Int := Int.ofNat xs.length

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def alike'1 (input : List Int) : Option Int := do
  let items : List Int := input
  return (Lang.count (Lang.those items (fun (v'1 : Int) => (v'1 == (0 : Int)))))

def alike'2 (input : List (List Char)) : Option Int := do
  let items : List (List Char) := input
  return (Lang.count (Lang.those items (fun (v'4 : (List Char)) => (v'4 == ([] : (List Char))))))

/-- code: code.rs blanks_in -/
def blanks_in (input : (List Int) × (List (List Char))) : Option (Int × Int) := do
  let items : List Int := input.1
  let texts : List (List Char) := input.2
  let table : (List (List Int)) := ((List.replicate 3 (List.replicate 2 0)) : (List (List Int)))
  let v'2 ← alike'1 (items)
  let v'3 ← (usize (v'2 + (Int.ofNat (List.length table))))
  let v'5 ← alike'2 (texts)
  return (v'3, v'5)

def blanks_in.valid (input : (List Int) × (List (List Char))) : Bool := input.1.all (fun x0 => (u8 x0).isSome)

def blanks_in.inputs : List ((List Int) × (List (List Char))) := [([0], [[]]), ([1], [['a', '1']])]

def blanks_in_never_stops : Prop := ∀ input : (List Int) × (List (List Char)), blanks_in.valid input = true → (blanks_in input).isSome = true

end BlanksIn
