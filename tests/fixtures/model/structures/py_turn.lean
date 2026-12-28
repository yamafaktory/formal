namespace Turn

def Int.samples : List Int := [0, 1, -1, 2, 3]

inductive Color where
  | RED
  | GREEN
  | BLUE
  deriving DecidableEq, Repr, Inhabited

def Color.isRED : Color → Bool
  | .RED => true
  | _ => false

def Color.isGREEN : Color → Bool
  | .GREEN => true
  | _ => false

/-- code: code.py turn -/
def turn (input : Color × Int) : Option Color := do
  let c : Color := input.1
  let n : Int := input.2
  if ((Color.isRED c)) then
    return Color.GREEN
  else
    let v'1 ← if ((Color.isGREEN c)) then
      pure (decide (n > 2))
    else
      pure false
    if v'1 then
      return Color.BLUE
    pure ()
  let v'2 : Color ← if (n == 0) then
    pure Color.RED
  else
    pure c
  return v'2

def turn.inputs : List (Color × Int) := [((Color.RED), 0), ((Color.GREEN), 1)]

def turn_never_stops : Prop := ∀ input : Color × Int, (turn input).isSome = true

end Turn
