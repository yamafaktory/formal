namespace AgainstAByte

def Int.samples : List Int := [0, 1, -1, 2, 255, 5, 4, 6]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure K where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def K.fits (p : K) : Bool := (u8 p.x0).isSome

inductive E2 where
  | B (x0 : Int)
  deriving DecidableEq, Repr, Inhabited

def E2.fits : E2 → Bool
  | .B y0 => (u8 y0).isSome

inductive E1 where
  | A (x0 : Int)
  deriving DecidableEq, Repr, Inhabited

def E1.fits : E1 → Bool
  | .A y0 => (u8 y0).isSome

def K_eq (input : K × Int) : Option Bool := do
  let self : K := input.1
  let o : Int := input.2
  return (o == 5)

/-- code: code.rs against_a_byte -/
def against_a_byte (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let v'1 ← K_eq (({ x0 := a } : K), b)
  return (if v'1 then 1 else 0)

def against_a_byte.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def against_a_byte.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def against_a_byte_never_stops : Prop := ∀ input : Int × Int, against_a_byte.valid input = true → (against_a_byte input).isSome = true

end AgainstAByte
