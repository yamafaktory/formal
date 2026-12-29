namespace ThreeProducts

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4, 7, 6, 8, 5, 251, 250, 252]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def u32.wrap (n : Int) : Int := (n - 0) % 2 ^ 32 + 0

structure Meters where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def Meters.fits (p : Meters) : Bool := (u32 p.x0).isSome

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

def Meters_mul'u32 (input : Meters × Int) : Option Meters := do
  let self : Meters := input.1
  let o : Int := input.2
  let v'1 ← (u32 (self.x0 * o))
  return ({ x0 := v'1 } : Meters)

def u32_mul (input : Int × Meters) : Option Meters := do
  let self : Int := input.1
  let o : Meters := input.2
  let v'3 ← (u32 (self * o.x0))
  let v'4 ← (u32 (v'3 + 1))
  return ({ x0 := v'4 } : Meters)

def Meters_mul (input : Meters × Meters) : Option Meters := do
  let self : Meters := input.1
  let second' : Meters := input.2
  return ({ x0 := 7 } : Meters)

/-- code: code.rs three_products -/
def three_products (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let m : Meters := ({ x0 := (u32.wrap a) } : Meters)
  let v'2 ← Meters_mul'u32 (m, 3)
  let v'5 ← u32_mul (3, m)
  let v'6 ← (u32 (v'5.x0 * 2))
  let v'7 ← (u32 (v'2.x0 + v'6))
  let v'8 ← Meters_mul (m, m)
  let v'9 ← (u32 (v'7 + v'8.x0))
  let v'10 ← (u32 ((u32.wrap b) * 5))
  let v'11 ← (u32 (v'9 + v'10))
  let held : Int := v'11
  return (u8.wrap (Int.tmod held 251))

def three_products.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def three_products.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def three_products_never_stops : Prop := ∀ input : Int × Int, three_products.valid input = true → (three_products input).isSome = true

end ThreeProducts
