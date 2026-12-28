namespace DoubledAll

def Int.samples : List Int := [0, 1, -1, 2, 255, 3]

def Lang.emptyFor {α : Type} (_ : Int) : List α := []

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs doubled_all -/
def doubled_all (input : List Int) : Option (List Int) := do
  let items : List Int := input
  let mut held : (List Int) := (Lang.emptyFor (Int.ofNat (List.length items)))
  for v'1 in items do
    let item : Int := v'1
    held := (held ++ [(Int.tdiv item 2)])
    pure ()
  return held

def doubled_all.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def doubled_all.inputs : List (List Int) := [[0], [1]]

def doubled_all_never_stops : Prop := ∀ input : List Int, doubled_all.valid input = true → (doubled_all input).isSome = true

end DoubledAll
