namespace Count

def Int.samples : List Int := [0, 1, -1, 2, 255, 48, 47, 49]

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

def Lang.orBad {α ε : Type} (x : Option α) (e : ε) : Result α ε :=
  match x with
  | some x => .ok x
  | none => .error e

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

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

/-- code: code.rs count -/
def count (input : (List Int) × Int) : Option ((Lang.Result Unit Wrong) × (List Int) × Int) := do
  let mut bytes : List Int := input.1
  let mut seen : Int := input.2
  let v'1 : (Lang.Result Int Wrong) := (Lang.orBad (List.getLast? bytes) Wrong.Empty)
  if (Lang.isBad v'1) then
    return ((Lang.Result.error (Option.getD (Lang.bad v'1) default)), bytes, seen)
  let last : Int := (Option.getD (Lang.good v'1) default)
  let v'2 ← (u8 (seen + 1))
  seen := v'2
  let v'5 ← digit (last)
  let v'6 : (Lang.Result Int Wrong) := v'5
  if (Lang.isBad v'6) then
    return ((Lang.Result.error (Option.getD (Lang.bad v'6) default)), bytes, seen)
  let value : Int := (Option.getD (Lang.good v'6) default)
  bytes := (bytes ++ [value])
  return ((Lang.Result.ok ()), bytes, seen)

def count.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def count.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def count_never_stops : Prop := ∀ input : (List Int) × Int, count.valid input = true → (count input).isSome = true

end Count
