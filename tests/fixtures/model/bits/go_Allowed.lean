namespace Allowed

def Int.samples : List Int := [0, 1, -1, 2, 255, -128, 127, 3, 70, 69, 71, 68, 67, 65, 64, 66, 4, 5]

def Lang.upTo (bits n : Int) : Option Int := if n < 0 then none else some (min bits n)

def Lang.bothBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a - (a &&& b))
  | .negSucc a, .ofNat b => .ofNat (b - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

def Lang.eitherBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ||| b)
  | .ofNat a, .negSucc b => .negSucc (b - (a &&& b))
  | .negSucc a, .ofNat b => .negSucc (a - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a &&& b)

def Lang.oneBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

def i8 (n : Int) : Option Int := if (-128) ≤ n ∧ n ≤ 127 then some n else none

def isize.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

def isize.bits : Int := 64

def isize.flip (n : Int) : Int := -n - 1

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

def u8.flip (n : Int) : Int := 255 - n

/-- code: code.go Allowed -/
def Allowed (input : Int × Int) : Option Int := do
  let mut mode : Int := input.1
  let level : Int := input.2
  if ((decide (level > (1 - 1))) && ((Lang.bothBits mode (1 * 2 ^ 2)) == 0)) then
    let v'2 : Int := (((Int.tdiv (1 * 2 ^ 70) 2) - (1 * 2 ^ 68)) >>> 65)
    let v'1 ← (Lang.upTo isize.bits mode)
    return (isize.wrap (v'2 + (isize.wrap (1 * 2 ^ (Int.toNat v'1)))))
  if ((level == (4 - 1)) || ((Lang.bothBits mode (-(Lang.eitherBits (Lang.eitherBits (1 * 2 ^ 0) (1 * 2 ^ 1)) (1 * 2 ^ 2)) - 1)) != 0)) then
    return (Lang.bothBits (isize.flip (isize.wrap mode)) 31)
  mode := (Lang.oneBits mode (1 * 2 ^ 1))
  mode := (u8.wrap (mode * 2 ^ 3))
  mode := (Lang.bothBits mode (-((1 * 2 ^ 0) * 2 ^ 4) - 1))
  return (isize.wrap ((isize.wrap (Lang.eitherBits (u8.flip mode) 1)) + (isize.wrap (2 - 1))))

def Allowed.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (i8 input.2).isSome

def Allowed.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def Allowed_never_stops : Prop := ∀ input : Int × Int, Allowed.valid input = true → (Allowed input).isSome = true

end Allowed
