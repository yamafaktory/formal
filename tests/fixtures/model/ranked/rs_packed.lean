namespace Packed

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4, 5, 9, 8, 10, 7, 127, 126, 128, 254, 256]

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

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u16.wrap (n : Int) : Int := (n - 0) % 2 ^ 16 + 0

def u16.bits : Int := 16

inductive Act where
  | None
  | Run
  | Stop
  | Wait
  deriving DecidableEq, Repr, Inhabited

def Act.isNone : Act → Bool
  | .None => true
  | _ => false

def Act.isRun : Act → Bool
  | .Run => true
  | _ => false

def Act.isStop : Act → Bool
  | .Stop => true
  | _ => false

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

def chosen (input : Int) : Option Act := do
  let n : Int := input
  let v'1 : Int := (Int.tmod n 4)
  let v'4 : Act ← if (v'1 == 0) then
    pure Act.None
  else
    let v'3 : Act ← if (v'1 == 1) then
      pure Act.Run
    else
      let v'2 : Act ← if (v'1 == 2) then
        pure Act.Stop
      else
        pure Act.Wait
      pure v'2
    pure v'3
  return v'4

def packed_with (input : Act × Level) : Option Int := do
  let act : Act := input.1
  let level : Level := input.2
  let v'6 : Act := act
  let v'7 ← (Lang.within u16.bits 8)
  let v'9 : Int := (u16.wrap ((u16.wrap (if (Act.isNone v'6) then (0) else if (Act.isRun v'6) then (1) else if (Act.isStop v'6) then (9) else (10))) * 2 ^ (Int.toNat v'7)))
  let v'8 : Level := level
  return (Lang.eitherBits v'9 (Lang.bothBits (u16.wrap (if (Level.isLow v'8) then (-3) else if (Level.isMid v'8) then (-2) else (127))) 255))

/-- code: code.rs packed -/
def packed (input : Int) : Option Int := do
  let n : Int := input
  let v'15 : Int ← if ((decide (n ≥ 0)) && (decide (n ≤ 3))) then
    let v'5 ← chosen (n)
    let v'10 ← packed_with (v'5, Level.Low)
    pure v'10
  else
    let v'14 : Int ← if ((decide (n ≥ 4)) && (decide (n ≤ 9))) then
      let v'11 ← packed_with (Act.None, Level.Mid)
      pure v'11
    else
      let v'12 ← chosen (n)
      let v'13 ← packed_with (v'12, Level.High)
      pure v'13
    pure v'14
  return v'15

def packed.valid (input : Int) : Bool := (u8 input).isSome

def packed.inputs : List Int := [0, 1]

def packed_never_stops : Prop := ∀ input : Int, packed.valid input = true → (packed input).isSome = true

end Packed
