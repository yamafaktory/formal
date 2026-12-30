namespace Mix

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 3, 4, 13, 12, 14, 19, 18, 20, 7, 6, 8, 255, 254, 256, 16, 15, 17]

def Lang.within (bits n : Int) : Option Int := if 0 ≤ n ∧ n < bits then some n else none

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

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def u32.wrap (n : Int) : Int := (n - 0) % 2 ^ 32 + 0

def u32.bits : Int := 32

def u32.flip (n : Int) : Int := 4294967295 - n

/-- code: code.rs mix -/
def mix (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let mut h : Int := (Lang.oneBits a (b >>> 3))
  let v'1 ← (Lang.within u32.bits 13)
  let v'3 : Int := (u32.wrap (h * 2 ^ (Int.toNat v'1)))
  let v'2 ← (Lang.within u32.bits 19)
  h := (Lang.eitherBits v'3 (h >>> (Int.toNat v'2)))
  h := (Lang.bothBits h (u32.flip 7))
  h := (Lang.eitherBits h (Lang.bothBits b 255))
  let v'4 ← (Lang.within u32.bits 16)
  h := (Lang.oneBits h (h >>> (Int.toNat v'4)))
  return h

def mix.valid (input : Int × Int) : Bool := (u32 input.1).isSome && (u32 input.2).isSome

def mix.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def mix_never_stops : Prop := ∀ input : Int × Int, mix.valid input = true → (mix input).isSome = true

end Mix
