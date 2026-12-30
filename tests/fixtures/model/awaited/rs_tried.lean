namespace Tried

def Int.samples : List Int := [0, 1, -1, 2, 255, 9, 8, 10, 11, 5, 4, 6, 100, 99, 101]

def Lang.oneBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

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

def Lang.dividedHeld (low a b : Int) : Option Int :=
  if b = 0 ∨ low < 0 ∧ a = low ∧ b = -1 then none else some (Int.tdiv a b)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def checked_down (input : Int) : Option (Lang.Result Int Int) := do
  let n : Int := input
  if (decide (n > 9)) then
    return (Lang.Result.error n)
  return (Lang.orBad (Lang.dividedHeld 0 10 n) 0)

/-- code: code.rs tried -/
def tried (input : Int) : Option (Lang.Result Int Int) := do
  let n : Int := input
  let v'4 := fun (_ : Unit) => do
    let v'1 ← checked_down (n)
    let v'2 : (Lang.Result Int Int) := v'1
    if (Lang.isBad v'2) then
      return (Lang.Result.error (Option.getD (Lang.bad v'2) default))
    let x : Int := (Option.getD (Lang.good v'2) default)
    if (x == 5) then
      return (Lang.Result.ok 100)
    let v'3 ← (u8 (x + 1))
    return (Lang.Result.ok v'3)
  let v'5 ← (v'4 ())
  let held : (Lang.Result Int Int) := v'5
  let v'6 : (Lang.Result Int Int) := held
  if (Lang.isBad v'6) then
    return (Lang.Result.error (Option.getD (Lang.bad v'6) default))
  let v'7 ← checked_down ((min (Option.getD (Lang.good v'6) default) 9))
  let v'8 : (Lang.Result Int Int) := v'7
  if (Lang.isBad v'8) then
    return (Lang.Result.error (Option.getD (Lang.bad v'8) default))
  let again : Int := (Option.getD (Lang.good v'8) default)
  return (Lang.Result.ok (Lang.oneBits again n))

def tried.valid (input : Int) : Bool := (u8 input).isSome

def tried.inputs : List Int := [0, 1]

def tried_never_stops : Prop := ∀ input : Int, tried.valid input = true → (tried input).isSome = true

end Tried
