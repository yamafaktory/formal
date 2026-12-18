namespace GcdSecond

def euclid (a b : Nat) : Nat := if h : b = 0 then a else euclid b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- code: vendor/num-integer/src/lib.rs gcd -/
def gcd (input : Int × Int) : Int :=
  let g : Int := euclid input.1.natAbs input.2.natAbs
  if g < 9223372036854775808 then g else g - 18446744073709551616

def gcd.valid (input : Int × Int) : Bool :=
  -9223372036854775808 ≤ input.1 && input.1 < 9223372036854775808 &&
    -9223372036854775808 ≤ input.2 && input.2 < 9223372036854775808

def gcd.inputs : List (Int × Int) := [(0, -5)]

def five : Prop := gcd (0, -5) = 5

end GcdSecond
