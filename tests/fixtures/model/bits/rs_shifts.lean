namespace Shifts

def Int.samples : List Int := [0, 1, -1, 2, -2147483648, 2147483647, -9223372036854775808, 9223372036854775807]

def Lang.within (bits n : Int) : Option Int := if 0 ≤ n ∧ n < bits then some n else none

def Lang.oneBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

def i32.wrap (n : Int) : Int := (n - (-2147483648)) % 2 ^ 32 + (-2147483648)

def i32.bits : Int := 32

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs shifts -/
def shifts (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let «by» : Int := input.2
  let v'1 ← (Lang.within i32.bits «by»)
  let v'3 : Int := (i32.wrap (a * 2 ^ (Int.toNat v'1)))
  let v'2 ← (Lang.within i32.bits «by»)
  return (Lang.oneBits v'3 (a >>> (Int.toNat v'2)))

def shifts.valid (input : Int × Int) : Bool := (i32 input.1).isSome && (i64 input.2).isSome

def shifts.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def shifts_never_stops : Prop := ∀ input : Int × Int, shifts.valid input = true → (shifts input).isSome = true

end Shifts
