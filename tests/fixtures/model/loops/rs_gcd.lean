namespace Gcd

def Int.samples : List Int := [0, 1, -1, 2, 4294967295]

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

/-- code: code.rs gcd -/
def gcd (input : Int × Int) : Option Int := do
  let mut a : Int := input.1
  let mut b : Int := input.2
  let v'1 : (Int × Int) := (a, b)
  let mut a'2 : Int := v'1.1
  let mut b'3 : Int := v'1.2
  for _ in Lang.Forever.forever do
    if (b'3 != 0) then
      let v'4 ← (Lang.nonzero b'3)
      let v'5 ← (u32 (Int.tdiv a'2 v'4))
      let rest : Int := (Int.tmod a'2 v'4)
      a'2 := b'3
      b'3 := rest
      pure ()
    else
      break
    pure ()
  return a'2

def gcd.valid (input : Int × Int) : Bool := (u32 input.1).isSome && (u32 input.2).isSome

def gcd.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def gcd_never_stops : Prop := ∀ input : Int × Int, gcd.valid input = true → (gcd input).isSome = true

end Gcd
