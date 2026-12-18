namespace Range

/-- code: vendor/es-toolkit/range.ts range -/
def range (input : Int × Int × Int) : List Int :=
  let (start, stop, step) := input
  let length := max (-((start - stop).fdiv step)) 0
  (List.range length.toNat).map fun i => start + Int.ofNat i * step

def range.valid (input : Int × Int × Int) : Bool := input.2.2 != 0

def range.inputs : List (Int × Int × Int) := [(0, 5, 2), (5, 0, -1)]

def three : Prop := range (0, 3, 1) = [0, 1, 2]

end Range
