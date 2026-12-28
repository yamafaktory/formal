namespace Checksum

def Int.samples : List Int := [0, 1, -1, 2, 255, 31, 30, 32]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

/-- code: code.rs checksum -/
def checksum (input : List Int) : Option Int := do
  let data : List Int := input
  let mut sum : Int := 0
  for v'1 in data do
    let byte : Int := v'1
    sum := (u8.wrap ((u8.wrap (sum * 31)) + byte))
    pure ()
  return sum

def checksum.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def checksum.inputs : List (List Int) := [[0], [1]]

def checksum_never_stops : Prop := ∀ input : List Int, checksum.valid input = true → (checksum input).isSome = true

end Checksum
