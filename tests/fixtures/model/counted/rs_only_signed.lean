namespace OnlySigned

def Int.samples : List Int := [0, 1, -1, 2, -128, 127, 255, 77, 76, 78]

def Lang.absDiff (a b : Int) : Int := Int.ofNat (a - b).natAbs

def Lang.turned (low : Int) (bits : Nat) (n : Int) : Int := (n - low) % 2 ^ bits + low

def Lang.kept (low high n : Int) : Int := max low (min high n)

def Lang.heldIn (low high n : Int) : Option Int := if low ≤ n ∧ n ≤ high then some n else none

def Lang.addedKept (low high a b : Int) : Int := kept low high (a + b)

def Lang.addedHeld (low high a b : Int) : Option Int := heldIn low high (a + b)

def Lang.takenHeld (low high a b : Int) : Option Int := heldIn low high (a - b)

def Lang.addedTurned (low : Int) (bits : Nat) (a b : Int) : Int := turned low bits (a + b)

def Lang.isNegative (n : Int) : Bool := decide (n < 0)

def Lang.isPositive (n : Int) : Bool := decide (n > 0)

def Lang.sizeOf (n : Int) : Int := Int.ofNat n.natAbs

def Lang.sizeHeld (high n : Int) : Option Int := if sizeOf n ≤ high then some (sizeOf n) else none

def Lang.sizeTurned (low : Int) (bits : Nat) (n : Int) : Int := turned low bits (sizeOf n)

def Lang.sizeKept (high n : Int) : Int := min high (sizeOf n)

def Lang.minusKept (high n : Int) : Int := min high (-n)

def Lang.signedOf (bits : Nat) (n : Int) : Int := turned (-2 ^ (bits - 1)) bits n

def Lang.unsignedOf (bits : Nat) (n : Int) : Int := n % 2 ^ bits

def Lang.middle (a b : Int) : Int := Int.tdiv (a + b) 2

def i8 (n : Int) : Option Int := if (-128) ≤ n ∧ n ≤ 127 then some n else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs only_signed -/
def only_signed (input : Int × Int × Int) : Option ((List Int) × (List (Option Int)) × (List Int) × (List Bool)) := do
  let a : Int := input.1
  let b : Int := input.2.1
  let n : Int := input.2.2
  return ([(Int.sign a), (Lang.sizeTurned (-128) 8 a), (Lang.sizeKept 127 a), (Lang.minusKept 127 a), (Lang.middle a b), (Lang.signedOf 8 n)], [(Lang.sizeHeld 127 a), (Lang.addedHeld (-128) 127 a n), (Lang.takenHeld (-128) 127 a n)], [(Lang.sizeOf a), (Lang.absDiff a b), (Lang.unsignedOf 8 a), (Lang.addedKept 0 255 n a), (Lang.addedTurned 0 8 n a), (Option.getD (Lang.addedHeld 0 255 n a) 77)], [(Lang.isNegative a), (Lang.isPositive a)])

def only_signed.valid (input : Int × Int × Int) : Bool := (i8 input.1).isSome && (i8 input.2.1).isSome && (u8 input.2.2).isSome

def only_signed.inputs : List (Int × Int × Int) := [(0, 0, 0), (1, 1, 1)]

def only_signed_never_stops : Prop := ∀ input : Int × Int × Int, only_signed.valid input = true → (only_signed input).isSome = true

end OnlySigned
