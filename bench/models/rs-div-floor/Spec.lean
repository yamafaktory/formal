namespace DivFloor

def inI64 (a : Int) : Bool := -9223372036854775808 ≤ a && a < 9223372036854775808

/-- code: vendor/num-integer/src/lib.rs div_floor -/
def div_floor (input : Int × Int) : Int :=
  let d := input.1.tdiv input.2
  let r := input.1.tmod input.2
  if (r > 0 && input.2 < 0) || (r < 0 && input.2 > 0) then d - 1 else d

def div_floor.valid (input : Int × Int) : Bool :=
  inI64 input.1 && inI64 input.2 && input.2 != 0 &&
    !(input.1 == -9223372036854775808 && input.2 == -1)

def div_floor.inputs : List (Int × Int) := [(8, 3), (-8, 3)]

def seven : Prop := div_floor (-7, 2) = -4

end DivFloor
