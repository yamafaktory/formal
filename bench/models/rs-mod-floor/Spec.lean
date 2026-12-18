namespace ModFloor

def inI64 (a : Int) : Bool := -9223372036854775808 ≤ a && a < 9223372036854775808

/-- code: vendor/num-integer/src/lib.rs mod_floor -/
def mod_floor (input : Int × Int) : Int :=
  let r := input.1.tmod input.2
  if (r > 0 && input.2 < 0) || (r < 0 && input.2 > 0) then r + input.2 else r

def mod_floor.valid (input : Int × Int) : Bool :=
  inI64 input.1 && inI64 input.2 && input.2 != 0 &&
    !(input.1 == -9223372036854775808 && input.2 == -1)

def mod_floor.inputs : List (Int × Int) := [(8, 3), (-8, 3)]

def seven : Prop := mod_floor (-7, 2) = 1

end ModFloor
