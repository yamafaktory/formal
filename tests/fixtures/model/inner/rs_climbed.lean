namespace Climbed

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 3, 4]

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

structure Pair where
  low : Int
  high : Int
  deriving DecidableEq, Repr, Inhabited

def Pair.fits (p : Pair) : Bool := (i64 p.low).isSome && (i64 p.high).isSome

def shifted (input : Int) : Option Pair := do
  let n : Int := input
  let v'1 ← (i64 (n - 3))
  let v'2 ← (i64 (n + 3))
  return ({ low := v'1, high := v'2 } : Pair)

/-- code: code.rs climbed -/
def climbed (input : Int) : Option Int := do
  let n : Int := input
  let v'3 ← shifted (n)
  let held : Pair := v'3
  let v'4 ← (i64 (held.high * 2))
  let v'5 ← (i64 (v'4 - held.low))
  return v'5

def climbed.valid (input : Int) : Bool := (i64 input).isSome

def climbed.inputs : List Int := [0, 1]

def climbed_never_stops : Prop := ∀ input : Int, climbed.valid input = true → (climbed input).isSome = true

end Climbed
