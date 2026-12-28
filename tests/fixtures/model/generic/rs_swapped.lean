namespace Swapped

def Int.samples : List Int := [0, 1, -1, 2, 255]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Pair (T : Type) where
  a : T
  b : T
  deriving DecidableEq, Repr, Inhabited

def Pair.fits {T : Type} (fitsT : T → Bool) (p : Pair T) : Bool := (fitsT p.a) && (fitsT p.b)

def Pair_swap'1 (input : Pair Int) : Option (Pair Int) := do
  let self : Pair Int := input
  return ({ a := self.b, b := self.a } : (Pair Int))

def Pair_new'2 (input : Char × Char) : Option (Pair Char) := do
  let a : Char := input.1
  let b : Char := input.2
  return ({ a := a, b := b } : (Pair Char))

def Pair_swap'3 (input : Pair Char) : Option (Pair Char) := do
  let self : Pair Char := input
  return ({ a := self.b, b := self.a } : (Pair Char))

/-- code: code.rs swapped -/
def swapped (input : (Pair Int) × Char) : Option (Int × Char) := do
  let mut pair : Pair Int := input.1
  let c : Char := input.2
  let v'1 ← Pair_swap'1 (pair)
  let v'2 ← Pair_new'2 (c, 'x')
  let v'3 ← Pair_swap'3 (v'2)
  return (v'1.a, v'3.a)

def swapped.valid (input : (Pair Int) × Char) : Bool := (Pair.fits (fun x0 => (u8 x0).isSome) input.1)

def swapped.inputs : List ((Pair Int) × Char) := [((Pair.mk (0) (0)), 'a'), ((Pair.mk (1) (1)), '1'), ((Pair.mk (2) (2)), '1'), ((Pair.mk (3) (3)), '1'), ((Pair.mk (4) (4)), '1')]

def swapped_never_stops : Prop := ∀ input : (Pair Int) × Char, swapped.valid input = true → (swapped input).isSome = true

end Swapped
