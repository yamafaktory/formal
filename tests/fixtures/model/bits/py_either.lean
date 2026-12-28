namespace Either

def Int.samples : List Int := [0, 1, -1, 2]

def Lang.bothBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a - (a &&& b))
  | .negSucc a, .ofNat b => .ofNat (b - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

/-- code: code.py either -/
def either (input : Bool × Bool × Int) : Option Bool := do
  let a : Bool := input.1
  let b : Bool := input.2.1
  let n : Int := input.2.2
  return ((a != b) || (((Lang.bothBits n 1) == 1) && a))

def either.inputs : List (Bool × Bool × Int) := [(false, false, 0), (true, true, 1)]

def either_never_stops : Prop := ∀ input : Bool × Bool × Int, (either input).isSome = true

end Either
