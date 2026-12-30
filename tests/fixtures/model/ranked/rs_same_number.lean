namespace SameNumber

def Int.samples : List Int := [0, 1, -1, 2, 255, 4, 3, 5, 9, 8, 10]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

def u16 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 65535 then some n else none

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

/-- code: code.rs same_number -/
def same_number (input : Int) : Option Int := do
  let n : Int := input
  let v'5 ← chosen (n)
  let act : Act := v'5
  let held : Act := act
  let v'7 : Int := n
  let v'6 : Act := Act.Wait
  let v'9 : Int := (if (v'7 == (u8.wrap (if (Act.isNone v'6) then (0) else if (Act.isRun v'6) then (1) else if (Act.isStop v'6) then (9) else (10)))) then 1 else 0)
  let v'8 : Act := held
  let v'10 ← (u16 (v'9 + (u16.wrap (if (Act.isNone v'8) then (0) else if (Act.isRun v'8) then (1) else if (Act.isStop v'8) then (9) else (10)))))
  return v'10

def same_number.valid (input : Int) : Bool := (u8 input).isSome

def same_number.inputs : List Int := [0, 1]

def same_number_never_stops : Prop := ∀ input : Int, same_number.valid input = true → (same_number input).isSome = true

end SameNumber
