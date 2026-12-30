namespace HasTwice

def Int.samples : List Int := [0, 1, -1, 2, 255]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs has_twice -/
def has_twice (input : List Int) : Option (Bool × Int) := do
  let items : List Int := input
  let mut seen : (List Int) := []
  let mut v'1 : Bool := false
  for v'2 in items do
    let item : Int := v'2
    let old : Bool := (List.contains seen item)
    seen := (seen ++ [item])
    let v'3 : Bool := old
    if (!v'3) then
      continue
    v'1 := true
    break
    pure ()
  let twice : Bool := v'1
  return (twice, (Int.ofNat (List.length seen)))

def has_twice.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def has_twice.inputs : List (List Int) := [[0], [1]]

def has_twice_never_stops : Prop := ∀ input : List Int, has_twice.valid input = true → (has_twice input).isSome = true

end HasTwice
