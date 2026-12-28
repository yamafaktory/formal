namespace ByConstant

def Int.samples : List Int := [0, 1, -1, 2, 255, 4, 3, 5]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.loopFrom {β : Type} (f : β → Option (ForInStep β)) (b : β) : Option β := do
  match ← f b with
  | .done b => some b
  | .yield b => loopFrom f b
partial_fixpoint

inductive Lang.Forever where
  | forever
instance : ForIn Option Lang.Forever Unit where
  forIn _ b f := Lang.loopFrom (f ()) b

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

def is_even (input : Int) : Option Bool := do
  let c : Int := input
  return ((Int.tmod c 2) == 0)

/-- code: code.rs by_constant -/
def by_constant (input : Int) : Option Bool := do
  let mut c : Int := input
  let mut held : (List Bool) := (List.replicate (Int.toNat 4) false)
  let mut c'1 : Int := 0
  for _ in Lang.Forever.forever do
    if (decide (c'1 < 4)) then
      let v'2 ← is_even (c'1)
      let v'3 : Int := (usize.wrap c'1)
      let v'4 ← (Lang.item held v'3)
      held := (List.set held (Int.toNat v'3) v'2)
      let v'5 ← (u8 (c'1 + 1))
      c'1 := v'5
      pure ()
    else
      break
    pure ()
  let v'6 ← (Lang.item held (usize.wrap (Int.tmod c 4)))
  return v'6

def by_constant.valid (input : Int) : Bool := (u8 input).isSome

def by_constant.inputs : List Int := [0, 1]

def by_constant_never_stops : Prop := ∀ input : Int, by_constant.valid input = true → (by_constant input).isSome = true

end ByConstant
