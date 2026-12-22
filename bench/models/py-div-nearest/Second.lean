namespace DivRounded

def up (a b : Nat) : Bool := 2 * (a % b) > b || (2 * (a % b) == b && a / b % 2 == 1)

/-- code: vendor/cpython/_pydecimal.py _div_nearest -/
def div_nearest (input : Nat × Nat) : Nat :=
  input.1 / input.2 + (if up input.1 input.2 then 1 else 0)

def div_nearest.valid (input : Nat × Nat) : Bool :=
  0 < input.1 && 0 < input.2 && input.1 < 10 ^ 30 && input.2 < 10 ^ 30

def div_nearest.inputs : List (Nat × Nat) := [(9, 6)]

def exact : Prop := div_nearest (8, 2) = 4

end DivRounded
