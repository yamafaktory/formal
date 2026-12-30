namespace Digit

def Int.samples : List Int := [0, 1, -1, 2, 255, 48, 47, 49, 57, 56, 58]

def isize.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

/-- An error of the code, without its text. -/
inductive Fault where
  | raised
  deriving DecidableEq, Repr, Inhabited

/-- code: code.go Digit -/
def Digit (input : Int) : Option (Int × (Option Fault)) := do
  let c : Int := input
  if ((decide (c < 48)) || (decide (c > 57))) then
    return (0, (some Fault.raised))
  return ((isize.wrap (u8.wrap (c - 48))), none)

def Digit.valid (input : Int) : Bool := (u8 input).isSome

def Digit.inputs : List Int := [0, 1]

def Digit_never_stops : Prop := ∀ input : Int, Digit.valid input = true → (Digit input).isSome = true

end Digit
