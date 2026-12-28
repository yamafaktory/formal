namespace Quote

def Int.samples : List Int := [0, 1, -1, 2, 255, 34, 33, 35, 92, 91, 93]

def Lang.ascii (text : String) : List Int := text.toList.map fun c => Int.ofNat c.toNat

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def quoted (input : (List Int) × Int) : Option (List Int) := do
  let mut dst : List Int := input.1
  let c : Int := input.2
  if ((c == 34) || (c == 92)) then
    dst := (dst ++ [92])
    pure ()
  return (dst ++ [c])

/-- code: code.go Quote -/
def Quote (input : (List Int) × (List Int)) : Option (List Int) := do
  let mut dst : List Int := input.1
  let s : List Int := input.2
  dst := (dst ++ [34])
  for v'1 in s do
    let c : Int := v'1
    let v'2 ← quoted (dst, c)
    dst := v'2
    pure ()
  return (dst ++ (Lang.ascii "\" "))

def Quote.valid (input : (List Int) × (List Int)) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && input.2.all (fun x0 => (u8 x0).isSome)

def Quote.inputs : List ((List Int) × (List Int)) := [([0], []), ([1], [97, 49]), ([1], (Lang.ascii "\" ")), ([1], ((Lang.ascii "\" ") ++ [97, 49]))]

def Quote_never_stops : Prop := ∀ input : (List Int) × (List Int), Quote.valid input = true → (Quote input).isSome = true

end Quote
