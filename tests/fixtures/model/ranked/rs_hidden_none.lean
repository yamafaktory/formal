namespace HiddenNone

def Int.samples : List Int := [0, 1, -1, 2, 255, 4, 3, 5, 9, 8, 10]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u16.wrap (n : Int) : Int := (n - 0) % 2 ^ 16 + 0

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

/-- code: code.rs hidden_none -/
def hidden_none (input : Int) : Option Int := do
  let n : Int := input
  let v'5 ← chosen (n)
  let v'8 : Int ← if ((Act.isNone v'5)) then
    pure 1
  else
    let v'7 : Int ← if ((Act.isRun v'5)) then
      pure 2
    else
      let other : Act := v'5
      let v'6 : Act := other
      pure (u16.wrap (if (Act.isNone v'6) then (0) else if (Act.isRun v'6) then (1) else if (Act.isStop v'6) then (9) else (10)))
    pure v'7
  return v'8

def hidden_none.valid (input : Int) : Bool := (u8 input).isSome

def hidden_none.inputs : List Int := [0, 1]

def hidden_none_never_stops : Prop := ∀ input : Int, hidden_none.valid input = true → (hidden_none input).isSome = true

end HiddenNone
