namespace KeptFutures

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 254, 256]

def Lang.oneBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def halved (input : Int) : Option Int := do
  let n : Int := input
  return (Int.tdiv n 2)

/-- code: code.rs kept_futures -/
def kept_futures (input : Int) : Option (Int × Int) := do
  let n : Int := input
  let v'1 ← halved (n)
  let first : Int := v'1
  let v'2 ← halved ((Lang.oneBits n 255))
  let second : Int := v'2
  let late : Int := second
  return (late, first)

def kept_futures.valid (input : Int) : Bool := (u8 input).isSome

def kept_futures.inputs : List Int := [0, 1]

def kept_futures_never_stops : Prop := ∀ input : Int, kept_futures.valid input = true → (kept_futures input).isSome = true

end KeptFutures
