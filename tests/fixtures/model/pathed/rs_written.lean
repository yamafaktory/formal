namespace Written

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 3, 4, 9, 8, 10, 100, 99, 101, 7, 6]

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def u32.wrap (n : Int) : Int := (n - 0) % 2 ^ 32 + 0

structure Mark where
  deriving DecidableEq, Repr, Inhabited

def u8_unit (input : Unit) : Option Int := do
  return 1

def u8_weight (input : Int) : Option Int := do
  let self : Int := input
  let v'2 ← (u32 ((u32.wrap self) + 3))
  return v'2

def Unit_known'2 (input : Unit) : Option Int := do
  return 9

def unit_weight'1 (input : Int) : Option Int := do
  let _by : Int := input
  let v'1 ← u8_unit ()
  let v'3 ← u8_weight (v'1)
  let v'4 ← Unit_known'2 ()
  let v'5 ← (u32 (v'3 + v'4))
  return v'5

def u16_unit (input : Unit) : Option Int := do
  return 2

def u16_weight (input : Int) : Option Int := do
  let self : Int := input
  let v'9 ← (u32 ((u32.wrap self) * 2))
  return v'9

def u16_known (input : Unit) : Option Int := do
  return 7

def unit_weight'3 (input : Int) : Option Int := do
  let _by : Int := input
  let v'8 ← u16_unit ()
  let v'10 ← u16_weight (v'8)
  let v'11 ← u16_known ()
  let v'12 ← (u32 (v'10 + v'11))
  return v'12

/-- code: code.rs written -/
def written (input : Int) : Option Int := do
  let n : Int := input
  let v'6 ← unit_weight'1 (n)
  let v'7 ← (u32 (v'6 * 100))
  let v'13 ← unit_weight'3 (n)
  let v'14 ← (u32 (v'7 + v'13))
  return v'14

def written.valid (input : Int) : Bool := (u32 input).isSome

def written.inputs : List Int := [0, 1]

def written_never_stops : Prop := ∀ input : Int, written.valid input = true → (written input).isSome = true

end Written
