namespace Shifts

def Int.samples : List Int := [0, 1, -1, 2, -2147483648, 2147483647, -128, 127]

def Lang.upTo (bits n : Int) : Option Int := if n < 0 then none else some (min bits n)

def Lang.oneBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

def i8 (n : Int) : Option Int := if (-128) ≤ n ∧ n ≤ 127 then some n else none

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

def i32.wrap (n : Int) : Int := (n - (-2147483648)) % 2 ^ 32 + (-2147483648)

def i32.bits : Int := 32

/-- code: code.go Shifts -/
def Shifts (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let «by» : Int := input.2
  let v'1 ← (Lang.upTo i32.bits «by»)
  let v'3 : Int := (i32.wrap (a * 2 ^ (Int.toNat v'1)))
  let v'2 ← (Lang.upTo i32.bits «by»)
  return (Lang.oneBits v'3 (a >>> (Int.toNat v'2)))

def Shifts.valid (input : Int × Int) : Bool := (i32 input.1).isSome && (i8 input.2).isSome

def Shifts.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def Shifts_never_stops : Prop := ∀ input : Int × Int, Shifts.valid input = true → (Shifts input).isSome = true

end Shifts
