namespace DivFloorSecond

/-- code: vendor/num-integer/src/lib.rs div_floor -/
def div_floor (input : Int × Int) : Int := Int.fdiv input.1 input.2

def div_floor.valid (input : Int × Int) : Bool :=
  input.2 != 0 && -9223372036854775808 ≤ input.1 && input.1 < 9223372036854775808 &&
    -9223372036854775808 ≤ input.2 && input.2 < 9223372036854775808 &&
    !(input.1 == -9223372036854775808 && input.2 == -1)

def div_floor.inputs : List (Int × Int) := [(-1, 2)]

def minus_one : Prop := div_floor (-1, 2) = -1

end DivFloorSecond
