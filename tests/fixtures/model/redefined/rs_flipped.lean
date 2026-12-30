namespace Flipped

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure K where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def K.fits (p : K) : Bool := (u8 p.x0).isSome

def k2 (input : Int × Int) : Option (K × K) := do
  let a : Int := input.1
  let b : Int := input.2
  return (({ x0 := a } : K), ({ x0 := b } : K))

def K_not (input : K) : Option K := do
  let self : K := input
  return ({ x0 := (Int.tdiv self.x0 3) } : K)

/-- code: code.rs flipped -/
def flipped (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let v'1 ← k2 (a, b)
  let x : K := v'1.1
  let v'2 ← K_not (x)
  return v'2.x0

def flipped.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def flipped.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def flipped_never_stops : Prop := ∀ input : Int × Int, flipped.valid input = true → (flipped input).isSome = true

end Flipped
