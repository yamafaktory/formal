namespace DrawnFrom

def Int.samples : List Int := [0, 1, -1, 2, 255, 3]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs drawn_from -/
def drawn_from (input : List Int) : Option Int := do
  let items : List Int := input
  let mut held : (List Int) := items
  let v'1 : (List Int) := held
  let v'2 : (List Int) := v'1
  let v'3 : (Option Int) := (List.head? v'2)
  held := (List.tail v'2)
  let first : Int := (Option.getD v'3 1)
  let v'7 : Int := (Int.tdiv first 2)
  let v'4 : (List Int) := held
  let v'5 : (List Int) := v'4
  let v'6 : (Option Int) := (List.head? v'5)
  held := (List.tail v'5)
  let v'8 ← (u8 (v'7 + (Option.getD v'6 2)))
  return v'8

def drawn_from.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def drawn_from.inputs : List (List Int) := [[0], [1]]

def drawn_from_never_stops : Prop := ∀ input : List Int, drawn_from.valid input = true → (drawn_from input).isSome = true

end DrawnFrom
