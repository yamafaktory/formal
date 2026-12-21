namespace DivNearest

/-- code: vendor/cpython/_pydecimal.py _div_nearest -/
def div_nearest (input : Nat × Nat) : Nat :=
  let q := input.1 / input.2
  let r := input.1 - q * input.2
  if 2 * r + q % 2 > input.2 then q + 1 else q

def div_nearest.valid (input : Nat × Nat) : Bool :=
  0 < input.1 && 0 < input.2 && input.1 < 10 ^ 30 && input.2 < 10 ^ 30

def div_nearest.inputs : List (Nat × Nat) := [(3, 2), (7, 3)]

def half_to_even : Prop := div_nearest (5, 2) = 2

end DivNearest
