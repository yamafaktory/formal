namespace RangeSecond

def walk (start stop step : Int) : Nat → List Int
  | 0 => []
  | fuel + 1 =>
    if (step > 0 && start < stop) || (step < 0 && start > stop) then
      start :: walk (start + step) stop step fuel
    else []

/-- code: vendor/es-toolkit/range.ts range -/
def range (input : Int × Int × Int) : List Int :=
  let (start, stop, step) := input
  walk start stop step ((stop - start).natAbs + 1)

def range.valid (input : Int × Int × Int) : Bool := input.2.2 != 0

def range.inputs : List (Int × Int × Int) := [(1, 4, 1)]

def down : Prop := range (3, 0, -1) = [3, 2, 1]

end RangeSecond
