namespace Digits

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 3]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def Lang.loopFrom {β : Type} (f : β → Option (ForInStep β)) (b : β) : Option β := do
  match ← f b with
  | .done b => some b
  | .yield b => loopFrom f b
partial_fixpoint

inductive Lang.Forever where
  | forever
instance : ForIn Option Lang.Forever Unit where
  forIn _ b f := Lang.loopFrom (f ()) b

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

/-- code: code.rs digits -/
def digits (input : Int × Int) : Option (List Int) := do
  let mut n : Int := input.1
  let base : Int := input.2
  let mut n'1 : Int := n
  let mut found : (List Int) := []
  for _ in Lang.Forever.forever do
    if (decide (base < 2)) then
      return found
    let v'2 ← (Lang.nonzero base)
    let v'3 ← (u32 (Int.tdiv n'1 v'2))
    found := (found ++ [(Int.tmod n'1 v'2)])
    let v'4 ← (Lang.nonzero base)
    let v'5 ← (u32 (Int.tdiv n'1 v'4))
    n'1 := v'5
    if (n'1 == 0) then
      break
    pure ()
  let v'6 : (List Int) := found
  let v'7 : (List Int) := v'6
  found := (List.reverse v'7)
  return found

def digits.valid (input : Int × Int) : Bool := (u32 input.1).isSome && (u32 input.2).isSome

def digits.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def digits_never_stops : Prop := ∀ input : Int × Int, digits.valid input = true → (digits input).isSome = true

end Digits
