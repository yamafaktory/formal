namespace LiftedUp

def Int.samples : List Int := [0, 1, -1, 2, 255, 10, 9, 11, 3, 4, 5, 100, 99, 101]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.good {α ε : Type} : Result α ε → Option α
  | .ok x => some x
  | .error _ => none

def Lang.bad {α ε : Type} : Result α ε → Option ε
  | .ok _ => none
  | .error x => some x

def Lang.isBad {α ε : Type} (r : Result α ε) : Bool := (bad r).isSome

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

inductive Low where
  | Bad (x0 : Int)
  | Short
  deriving DecidableEq, Repr, Inhabited

def Low.fits : Low → Bool
  | .Bad y0 => (u8 y0).isSome
  | .Short  => true

inductive High where
  | Low (x0 : Low)
  | Full
  deriving DecidableEq, Repr, Inhabited

def High'fits : High → Bool
  | .Low y0 => (Low.fits y0)
  | .Full  => true

def floor_of (input : Int) : Option (Lang.Result Int Low) := do
  let n : Int := input
  let v'2 : (Lang.Result Int Low) ← if ((decide (n ≥ 10))) then
    pure (Lang.Result.error (Low.Bad n))
  else
    let v'1 : (Lang.Result Int Low) ← if (n == 3) then
      pure (Lang.Result.error Low.Short)
    else
      pure (Lang.Result.ok n)
    pure v'1
  return v'2

def High_from'Low (input : Low) : Option High := do
  let low : Low := input
  return (High.Low low)

def High_from'u8 (input : Int) : Option High := do
  let n : Int := input
  let v'10 : High ← if (n == 0) then
    pure High.Full
  else
    let v'7 ← (u8 (n - 1))
    let v'8 ← (Lang.nonzero v'7)
    let v'9 ← (u8 (Int.tdiv 100 v'8))
    pure (High.Low (Low.Bad v'9))
  return v'10

/-- code: code.rs lifted_up -/
def lifted_up (input : Int) : Option (Lang.Result Int High) := do
  let n : Int := input
  let v'3 ← floor_of (n)
  let v'4 : (Lang.Result Int Low) := v'3
  if (Lang.isBad v'4) then
    let v'5 ← High_from'Low ((Option.getD (Lang.bad v'4) default))
    return (Lang.Result.error v'5)
  let held : Int := (Option.getD (Lang.good v'4) default)
  if (held == 4) then
    let v'6 ← High_from'Low (Low.Short)
    return (Lang.Result.error v'6)
  if (decide (held < 3)) then
    let v'11 ← High_from'u8 (held)
    return (Lang.Result.error v'11)
  return (Lang.Result.ok held)

def lifted_up.valid (input : Int) : Bool := (u8 input).isSome

def lifted_up.inputs : List Int := [0, 1]

def lifted_up_never_stops : Prop := ∀ input : Int, lifted_up.valid input = true → (lifted_up input).isSome = true

end LiftedUp
