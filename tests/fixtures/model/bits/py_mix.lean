namespace Mix

def Int.samples : List Int := [0, 1, -1, 2, 3, 4, 5, 6, 255, 254, 256, 7]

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

/-- code: code.py mix -/
def mix (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let mut h : Int := (Lang.oneBits a (b >>> 3))
  h := (Lang.eitherBits (h * 2 ^ 5) (Lang.bothBits (-h - 1) 255))
  h := (Lang.bothBits h (-(Lang.eitherBits b 6) - 1))
  h := (h >>> 1)
  return h

def mix.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def mix_never_stops : Prop := ∀ input : Int × Int, (mix input).isSome = true

end Mix
