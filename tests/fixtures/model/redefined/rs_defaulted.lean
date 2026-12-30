namespace Defaulted

def Int.samples : List Int := [0, 1, -1, 2, 255, 17, 16, 18]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure K where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def K.fits (p : K) : Bool := (u8 p.x0).isSome

def K_default (input : Unit) : Option K := do
  return ({ x0 := 17 } : K)

/-- code: code.rs defaulted -/
def defaulted (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let v'1 ← K_default ()
  let k : K := v'1
  let v'2 ← K_default ()
  let v'3 ← (u8 (v'2.x0 + k.x0))
  return v'3

def defaulted.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def defaulted.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def defaulted_never_stops : Prop := ∀ input : Int × Int, defaulted.valid input = true → (defaulted input).isSome = true

end Defaulted
