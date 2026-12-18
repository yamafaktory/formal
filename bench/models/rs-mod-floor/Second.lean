namespace ModFloorSecond

/-- code: vendor/num-integer/src/lib.rs mod_floor -/
def mod_floor (input : Int × Int) : Int := Int.fmod input.1 input.2

def mod_floor.valid (input : Int × Int) : Bool :=
  input.2 != 0 && -9223372036854775808 ≤ input.1 && input.1 < 9223372036854775808 &&
    -9223372036854775808 ≤ input.2 && input.2 < 9223372036854775808 &&
    !(input.1 == -9223372036854775808 && input.2 == -1)

def mod_floor.inputs : List (Int × Int) := [(-1, 2)]

def one : Prop := mod_floor (-1, 2) = 1

end ModFloorSecond
