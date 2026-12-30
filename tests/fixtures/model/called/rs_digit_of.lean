namespace DigitOf

def Int.samples : List Int := [0, 1, -1, 2, 4294967295]

def Lang.digitOf (n base : Int) : Option (Option Char) :=
  if base > 36 then none
  else some (if n < base then some (Char.ofNat (if n < 10 then n.toNat + 48 else n.toNat + 87))
    else none)

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def digit_of.run (input : Int × Int) : Option (Option Char) := do
  let n : Int := input.1
  let base : Int := input.2
  let v'1 ← (Lang.digitOf n base)
  return v'1

/-- code: code.rs digit_of -/
def digit_of (input : Int × Int) : List (Option Char) := (digit_of.run input).toList

def digit_of.valid (input : Int × Int) : Bool := (u32 input.1).isSome && (u32 input.2).isSome

def digit_of.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def digit_of_never_stops : Prop := ∀ input : Int × Int, digit_of.valid input = true → (digit_of.run input).isSome = true

end DigitOf
