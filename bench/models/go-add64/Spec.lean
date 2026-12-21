namespace Add64

/-- code: vendor/go/bits.go Add64 -/
def add64 (input : Nat × Nat × Nat) : Nat × Nat :=
  let (x, y, carry) := input
  let total := x + y + carry
  (total % 18446744073709551616, total / 18446744073709551616)

def add64.valid (input : Nat × Nat × Nat) : Bool :=
  input.1 < 18446744073709551616 && input.2.1 < 18446744073709551616 && input.2.2 ≤ 1

def add64.inputs : List (Nat × Nat × Nat) := [(1, 2, 0), (5, 5, 1)]

def small : Prop := add64 (1, 2, 1) = (4, 0)

end Add64
