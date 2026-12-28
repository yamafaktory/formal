namespace Places

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807]

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def place'1 (input : (List Int) × Int) : Option (Option Int) := do
  let items : List Int := input.1
  let wanted : Int := input.2
  for v'1 in (Lang.numbered items) do
    let «at» : Int := v'1.1
    let item : Int := v'1.2
    if (item == wanted) then
      return (some «at»)
    pure ()
  return none

def place'2 (input : (List Char) × Char) : Option (Option Int) := do
  let items : List Char := input.1
  let wanted : Char := input.2
  for v'3 in (Lang.numbered items) do
    let «at» : Int := v'3.1
    let item : Char := v'3.2
    if (item == wanted) then
      return (some «at»)
    pure ()
  return none

/-- code: code.rs places -/
def places (input : (List Int) × (List Char)) : Option ((Option Int) × (Option Int)) := do
  let xs : List Int := input.1
  let text : List Char := input.2
  let letters : (List Char) := text
  let v'2 ← place'1 (xs, 1)
  let v'4 ← place'2 (letters, 'a')
  return (v'2, v'4)

def places.valid (input : (List Int) × (List Char)) : Bool := input.1.all (fun x0 => (i64 x0).isSome)

def places.inputs : List ((List Int) × (List Char)) := [([0], []), ([1], ['a', '1'])]

def places_never_stops : Prop := ∀ input : (List Int) × (List Char), places.valid input = true → (places input).isSome = true

end Places
