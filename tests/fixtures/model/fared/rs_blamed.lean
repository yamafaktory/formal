namespace Blamed

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 9, 8, 10]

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

def Lang.mappedBad {α δ ε : Type} (r : Result α ε) (f : ε → δ) : Result α δ :=
  match r with
  | .ok x => .ok x
  | .error e => .error (f e)

def Lang.mappedBadOrStop {α δ ε : Type} (r : Result α ε) (f : ε → Option δ) :
    Option (Result α δ) :=
  match r with
  | .ok x => some (.ok x)
  | .error e => (f e).map .error

def Lang.chainedBad {α δ ε : Type} (r : Result α ε) (f : ε → Result α δ) : Result α δ :=
  match r with
  | .ok x => .ok x
  | .error e => f e

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- An error of the code, without its text. -/
inductive Fault where
  | Bad (x0 : Int)
  | Far
  deriving DecidableEq, Repr, Inhabited

def Fault.fits : Fault → Bool
  | .Bad y0 => (u8 y0).isSome
  | .Far  => true

def even_half (input : Int) : Option (Lang.Result Int Int) := do
  let n : Int := input
  let v'1 : (Lang.Result Int Int) ← if ((Int.tmod n 2) == 0) then
    pure (Lang.Result.ok (Int.tdiv n 2))
  else
    pure (Lang.Result.error n)
  return v'1

/-- code: code.rs blamed -/
def blamed (input : Int) : Option (Lang.Result Int Fault) := do
  let n : Int := input
  let v'2 ← even_half (n)
  let v'5 := fun (v'3 : Int) => do
    let v'4 ← (u8 (v'3 + 1))
    return (Fault.Bad v'4)
  let v'6 ← (Lang.mappedBadOrStop v'2 v'5)
  let v'7 : (Lang.Result Int Fault) := v'6
  if (Lang.isBad v'7) then
    return (Lang.Result.error (Option.getD (Lang.bad v'7) default))
  let held : Int := (Option.getD (Lang.good v'7) default)
  let v'8 ← even_half (held)
  let v'13 : (Lang.Result Int Fault) := (Lang.mappedBad v'8 (fun (v'9 : Int) => (Fault.Bad v'9)))
  let v'12 := fun (v'10 : Fault) => Id.run do
    let v'11 : (Lang.Result Int Fault) ← if (decide (n > 9)) then
      pure (Lang.Result.error Fault.Far)
    else
      pure (Lang.Result.error v'10)
    return v'11
  return (Lang.chainedBad v'13 v'12)

def blamed.valid (input : Int) : Bool := (u8 input).isSome

def blamed.inputs : List Int := [0, 1]

def blamed_never_stops : Prop := ∀ input : Int, blamed.valid input = true → (blamed input).isSome = true

end Blamed
