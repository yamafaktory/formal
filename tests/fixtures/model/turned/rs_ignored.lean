namespace Ignored

def Int.samples : List Int := [0, 1, -1, 2, 255, 4, 3, 5]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def run'_on'1 (input : Int) : Option (Int × Int) := do
  let mut n : Int := input
  let first : Int := 4
  let v'2 ← (u8 (first + n))
  return (v'2, n)

/-- code: code.rs ignored -/
def ignored (input : Int) : Option Int := do
  let mut n : Int := input
  let mut n'1 : Int := n
  let v'3 ← run'_on'1 (n'1)
  n'1 := v'3.2
  return v'3.1

def ignored.valid (input : Int) : Bool := (u8 input).isSome

def ignored.inputs : List Int := [0, 1]

def ignored_never_stops : Prop := ∀ input : Int, ignored.valid input = true → (ignored input).isSome = true

end Ignored
