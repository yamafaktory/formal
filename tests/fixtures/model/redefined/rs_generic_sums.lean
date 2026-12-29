namespace GenericSums

def Int.samples : List Int := [0, 1, -1, 2, 255, 4, 3, 5, 8, 7, 9]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Pair (T : Type) where
  x : T
  y : T
  deriving DecidableEq, Repr, Inhabited

def Pair.fits {T : Type} (fitsT : T → Bool) (p : Pair T) : Bool := (fitsT p.x) && (fitsT p.y)

def Pair_add'1 (input : (Pair Int) × (Pair Int)) : Option (Pair Int) := do
  let self : Pair Int := input.1
  let o : Pair Int := input.2
  let v'1 ← (u8 (self.x + o.x))
  let v'2 ← (u8 (self.y + o.x))
  return ({ x := v'1, y := v'2 } : (Pair Int))

def plus'2 (input : (Pair Int) × (Pair Int)) : Option (Pair Int) := do
  let a : Pair Int := input.1
  let b : Pair Int := input.2
  let v'5 ← Pair_add'1 (a, b)
  return v'5

def Pair_index'3 (input : (Pair Int) × Int) : Option Int := do
  let self : Pair Int := input.1
  let i : Int := input.2
  let v'7 : Int ← if (i == 0) then
    pure self.y
  else
    pure self.x
  return v'7

def plus'4 (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let v'10 ← (u8 (a + b))
  return v'10

/-- code: code.rs generic_sums -/
def generic_sums (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let pair : (Pair Int) := ({ x := (Int.tdiv a 4), y := (Int.tdiv b 4) } : (Pair Int))
  let v'4 : (Pair Int) := pair
  let v'3 ← Pair_add'1 (pair, pair)
  let v'6 ← plus'2 (v'4, v'3)
  let sum : (Pair Int) := v'6
  let v'8 ← Pair_index'3 (sum, 0)
  let v'9 ← Pair_index'3 (pair, 1)
  let v'11 ← plus'4 (v'8, (Int.tdiv v'9 8))
  return v'11

def generic_sums.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def generic_sums.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def generic_sums_never_stops : Prop := ∀ input : Int × Int, generic_sums.valid input = true → (generic_sums input).isSome = true

end GenericSums
