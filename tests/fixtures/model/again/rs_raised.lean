namespace Raised

def Int.samples : List Int := [0, 1, -1, 2, -2147483648, 2147483647, 4294967295]

def Lang.power (a b : Int) : Option Int :=
  if b < 0 then none
  else if a = 0 ∨ a = 1 then some (if b = 0 then 1 else a)
  else if a = -1 then some (if b % 2 = 0 then 1 else -1)
  else if b > 128 then none
  else some (a ^ b.toNat)

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

/-- code: code.rs raised -/
def raised (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let v'1 ← (Lang.power a b)
  let v'2 ← (i32 v'1)
  let v'3 ← (i32 (v'2 - 1))
  return v'3

def raised.valid (input : Int × Int) : Bool := (i32 input.1).isSome && (u32 input.2).isSome

def raised.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def raised_never_stops : Prop := ∀ input : Int × Int, raised.valid input = true → (raised input).isSome = true

end Raised
