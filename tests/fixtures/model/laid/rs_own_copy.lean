namespace OwnCopy

def Int.samples : List Int := [0, 1, -1, 2, 255, 5, 4, 6, 3, 9, 8, 10]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def run'_with'1 (input : Int × Int) : Option Int := do
  let k : Int := input.1
  let held'1'0 : Int := input.2
  let v'9 := fun (v'7 : Int) => do
    let v'8 ← (u8 ((Int.tdiv v'7 2) + held'1'0))
    return v'8
  let v'10 ← (v'9 k)
  return v'10

/-- code: code.rs own_copy -/
def own_copy (input : Int) : Option (Int × Int) := do
  let mut n : Int := input
  let mut n'1 : Int := n
  let v'2 : Int := n'1
  n'1 := 5
  let v'5 := fun (v'3 : Int) => do
    let v'4 ← (u8 ((Int.tdiv v'3 2) + v'2))
    return v'4
  let v'6 ← (v'5 4)
  let v'11 ← run'_with'1 (9, v'2)
  let v'12 ← (u8 (v'11 + n'1))
  return (v'6, v'12)

def own_copy.valid (input : Int) : Bool := (u8 input).isSome

def own_copy.inputs : List Int := [0, 1]

def own_copy_never_stops : Prop := ∀ input : Int, own_copy.valid input = true → (own_copy input).isSome = true

end OwnCopy
