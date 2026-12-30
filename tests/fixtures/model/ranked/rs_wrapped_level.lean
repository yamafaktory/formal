namespace WrappedLevel

def Int.samples : List Int := [0, 1, -1, 2, 255, 100, 99, 101, 3, 4, 127, 126, 128]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u16.wrap (n : Int) : Int := (n - 0) % 2 ^ 16 + 0

inductive Level where
  | Low
  | Mid
  | High
  deriving DecidableEq, Repr, Inhabited

def Level.isLow : Level → Bool
  | .Low => true
  | _ => false

def Level.isMid : Level → Bool
  | .Mid => true
  | _ => false

/-- code: code.rs wrapped_level -/
def wrapped_level (input : Int) : Option Int := do
  let n : Int := input
  let v'1 : Level ← if (decide (n > 100)) then
    pure Level.Low
  else
    pure Level.Mid
  let level : Level := v'1
  let v'2 : Level := level
  return (u16.wrap (if (Level.isLow v'2) then (-3) else if (Level.isMid v'2) then (-2) else (127)))

def wrapped_level.valid (input : Int) : Bool := (u8 input).isSome

def wrapped_level.inputs : List Int := [0, 1]

def wrapped_level_never_stops : Prop := ∀ input : Int, wrapped_level.valid input = true → (wrapped_level input).isSome = true

end WrappedLevel
