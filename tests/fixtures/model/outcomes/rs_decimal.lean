namespace Decimal

def Int.samples : List Int := [0, 1, -1, 2, 255, 10, 9, 11, 48, 47, 49]

def Lang.digit (n : Int) : Bool := 48 ≤ n && n ≤ 57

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

def u16 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 65535 then some n else none

def u16.wrap (n : Int) : Int := (n - 0) % 2 ^ 16 + 0

inductive Wrong where
  | Empty
  | Digit (x0 : Int)
  deriving DecidableEq, Repr, Inhabited

def Wrong.fits : Wrong → Bool
  | .Empty  => true
  | .Digit y0 => (u8 y0).isSome

def digit (input : Int) : Option (Lang.Result Int Wrong) := do
  let byte : Int := input
  let v'4 : (Lang.Result Int Wrong) ← if (Lang.digit byte) then
    let v'3 ← (u8 (byte - 48))
    pure (Lang.Result.ok v'3)
  else
    pure (Lang.Result.error (Wrong.Digit byte))
  return v'4

/-- code: code.rs decimal -/
def decimal (input : List Int) : Option (Lang.Result Int Wrong) := do
  let bytes : List Int := input
  if (List.isEmpty bytes) then
    return (Lang.Result.error Wrong.Empty)
  let mut total : Int := 0
  for v'1 in bytes do
    let byte : Int := v'1
    let v'2 ← (u16 (total * 10))
    let v'5 ← digit (byte)
    let v'6 : (Lang.Result Int Wrong) := v'5
    if (Lang.isBad v'6) then
      return (Lang.Result.error (Option.getD (Lang.bad v'6) default))
    let v'7 ← (u16 (v'2 + (u16.wrap (Option.getD (Lang.good v'6) default))))
    total := v'7
    pure ()
  return (Lang.Result.ok total)

def decimal.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def decimal.inputs : List (List Int) := [[0], [1]]

def decimal_never_stops : Prop := ∀ input : List Int, decimal.valid input = true → (decimal input).isSome = true

end Decimal
