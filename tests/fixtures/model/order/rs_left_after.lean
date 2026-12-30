namespace LeftAfter

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.count {α : Type} (xs : List α) : Int := Int.ofNat xs.length

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

/-- code: code.rs left_after -/
def left_after (input : (List Int) × Int) : Option (Int × Int) := do
  let items : List Int := input.1
  let count : Int := input.2
  let mut rest : (List Int) := items
  let mut seen : Int := 0
  for v'1 in rest do
    rest := (List.tail rest)
    let item : Int := v'1
    if (item == count) then
      break
    seen := (u8.wrap (seen + 1))
    pure ()
  return (seen, (Lang.count rest))

def left_after.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def left_after.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def left_after_never_stops : Prop := ∀ input : (List Int) × Int, left_after.valid input = true → (left_after input).isSome = true

end LeftAfter
