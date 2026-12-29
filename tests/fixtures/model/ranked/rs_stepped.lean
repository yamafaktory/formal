namespace Stepped

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 40, 39, 41, 9, 8, 10, 6, 5, 7, 4, 20, 19, 21]

def Lang.loopFrom {β : Type} (f : β → Option (ForInStep β)) (b : β) : Option β := do
  match ← f b with
  | .done b => some b
  | .yield b => loopFrom f b
partial_fixpoint

inductive Lang.Forever where
  | forever
instance : ForIn Option Lang.Forever Unit where
  forIn _ b f := Lang.loopFrom (f ()) b

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u16 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 65535 then some n else none

inductive Step where
  | Even (x0 : Int)
  | Odd
  deriving DecidableEq, Repr, Inhabited

def Step.isEven : Step → Bool
  | .Even _ => true
  | _ => false

def Step.getEven : Step → Int
  | .Even x0 => (x0)
  | _ => default

def Step.fits : Step → Bool
  | .Even y0 => (u8 y0).isSome
  | .Odd  => true

/-- code: code.rs stepped -/
def stepped (input : Int) : Option Int := do
  let n : Int := input
  let v'1 : Step ← if ((Int.tmod n 2) == 0) then
    pure (Step.Even n)
  else
    pure Step.Odd
  let mut step : Step := v'1
  let mut sum : Int := 0
  for _ in Lang.Forever.forever do
    if (decide (sum < 40)) then
      let v'2 ← (u16 (sum + 9))
      sum := v'2
      let v'3 : Step := step
      let v'4 ← if ((Step.isEven v'3)) then
        let k : Int := (Step.getEven v'3)
        pure (decide (k > 6))
      else
        pure false
      let v'7 : Step ← if v'4 then
        let k : Int := (Step.getEven v'3)
        let v'5 ← (u8 (k - 5))
        pure (Step.Even v'5)
      else
        let v'6 : Step ← if ((Step.isEven v'3)) then
          return sum
        else
          pure (Step.Even 20)
        pure v'6
      step := v'7
      pure ()
    else
      break
    pure ()
  let v'8 ← (u16 (sum + 1))
  return v'8

def stepped.valid (input : Int) : Bool := (u8 input).isSome

def stepped.inputs : List Int := [0, 1]

def stepped_never_stops : Prop := ∀ input : Int, stepped.valid input = true → (stepped input).isSome = true

end Stepped
