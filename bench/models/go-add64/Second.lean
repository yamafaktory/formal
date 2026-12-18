namespace Add64Second

def wrapped (total : Nat) : Bool := total ≥ 18446744073709551616

/-- code: vendor/go/bits.go Add64 -/
def add64 (input : Nat × Nat × Nat) : Nat × Nat :=
  let total := input.1 + input.2.1 + input.2.2
  if wrapped total then (total - 18446744073709551616, 1) else (total, 0)

def add64.valid (input : Nat × Nat × Nat) : Bool :=
  input.1 < 18446744073709551616 && input.2.1 < 18446744073709551616 && input.2.2 ≤ 1

def add64.inputs : List (Nat × Nat × Nat) := [(0, 0, 0)]

def zero : Prop := add64 (0, 0, 0) = (0, 0)

end Add64Second
