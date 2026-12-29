namespace TakenOut

def Int.samples : List Int := [0, 1, -1, 2, 255, 17, 16, 18]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure K where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def K.fits (p : K) : Bool := (u8 p.x0).isSome

def K_default (input : Unit) : Option K := do
  return ({ x0 := 17 } : K)

/-- code: code.rs taken_out -/
def taken_out (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let mut k : K := ({ x0 := a } : K)
  let v'1 ← K_default ()
  let v'2 : K := k
  k := v'1
  let o : K := v'2
  return k.x0

def taken_out.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def taken_out.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def taken_out_never_stops : Prop := ∀ input : Int × Int, taken_out.valid input = true → (taken_out input).isSome = true

end TakenOut
