namespace Spread

def Int.samples : List Int := [0, 1, -1, 2, 65535]

def Lang.oneBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

def Lang.absDiff (a b : Int) : Int := Int.ofNat (a - b).natAbs

def Lang.oneCount (n : Int) : Int :=
  Int.ofNat ((Nat.toDigits 2 n.toNat).countP (· == '1'))

def u16 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 65535 then some n else none

/-- code: code.rs spread -/
def spread (input : Int × Int) : Option (Int × Int) := do
  let a : Int := input.1
  let b : Int := input.2
  return ((Lang.absDiff a b), (Lang.oneCount (Lang.oneBits a b)))

def spread.valid (input : Int × Int) : Bool := (u16 input.1).isSome && (u16 input.2).isSome

def spread.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def spread_never_stops : Prop := ∀ input : Int × Int, spread.valid input = true → (spread input).isSome = true

end Spread
