namespace Masks

def Int.samples : List Int := [0, 1, -1, 2, -128, 127, 255, 60, 59, 61, 8, 7, 9, 5, 4, 6]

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

def i8.flip (n : Int) : Int := -n - 1

def i32.wrap (n : Int) : Int := (n - (-2147483648)) % 2 ^ 32 + (-2147483648)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

def u8.flip (n : Int) : Int := 255 - n

/-- code: code.rs masks -/
def masks (input : Int × Int × Bool) : Option Bool := do
  let a : Int := input.1
  let b : Int := input.2.1
  let on : Bool := input.2.2
  let low : Int := (Lang.bothBits (u8.flip (u8.wrap a)) 60)
  let sign : Int := (Lang.oneBits (Lang.eitherBits (i8.flip a) (-8)) (Lang.bothBits a 5))
  return ((on && (low != b)) || ((decide (sign < 0)) != ((Lang.bothBits (i32.wrap b) (i32.wrap (1 * 2 ^ 5))) != 0)))

def masks.valid (input : Int × Int × Bool) : Bool := (i8 input.1).isSome && (u8 input.2.1).isSome

def masks.inputs : List (Int × Int × Bool) := [(0, 0, false), (1, 1, true)]

def masks_never_stops : Prop := ∀ input : Int × Int × Bool, masks.valid input = true → (masks input).isSome = true

end Masks
