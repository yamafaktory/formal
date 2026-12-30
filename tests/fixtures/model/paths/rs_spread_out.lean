namespace SpreadOut

def Int.samples : List Int := [0, 1, -1, 2, 255, 3]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Range where
  low : Int
  high : Int
  deriving DecidableEq, Repr, Inhabited

def Range.fits (p : Range) : Bool := (u8 p.low).isSome && (u8 p.high).isSome

/-- code: code.rs spread_out -/
def spread_out (input : Int) : Option Int := do
  let n : Int := input
  let held : Range := ({ low := (Int.tdiv n 2), high := n } : Range)
  let low : Int := held.low
  let high : Int := held.high
  let v'1 ← (u8 (high - low))
  return v'1

def spread_out.valid (input : Int) : Bool := (u8 input).isSome

def spread_out.inputs : List Int := [0, 1]

def spread_out_never_stops : Prop := ∀ input : Int, spread_out.valid input = true → (spread_out input).isSome = true

end SpreadOut
