namespace AskedFor

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4]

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

def Lang.isGood {α ε : Type} (r : Result α ε) : Bool := (good r).isSome

def Lang.isBad {α ε : Type} (r : Result α ε) : Bool := (bad r).isSome

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

inductive E2 where
  | B (x0 : Int)
  deriving DecidableEq, Repr, Inhabited

def E2.getB : E2 → Int
  | .B x0 => (x0)

def E2.fits : E2 → Bool
  | .B y0 => (u8 y0).isSome

inductive E1 where
  | A (x0 : Int)
  deriving DecidableEq, Repr, Inhabited

def E1.getA : E1 → Int
  | .A x0 => (x0)

def E1.fits : E1 → Bool
  | .A y0 => (u8 y0).isSome

structure K where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def K.fits (p : K) : Bool := (u8 p.x0).isSome

def e1 (input : Int) : Option (Lang.Result Int E1) := do
  let n : Int := input
  let v'1 : (Lang.Result Int E1) ← if (decide (n > 3)) then
    pure (Lang.Result.error (E1.A n))
  else
    pure (Lang.Result.ok n)
  return v'1

def E2_from (input : E1) : Option E2 := do
  let e : E1 := input
  let n : Int := (E1.getA e)
  return (E2.B (Int.tdiv n 2))

def g (input : Int) : Option (Lang.Result Int E2) := do
  let n : Int := input
  let v'2 ← e1 (n)
  let v'3 : (Lang.Result Int E1) := v'2
  if (Lang.isBad v'3) then
    let v'4 ← E2_from ((Option.getD (Lang.bad v'3) default))
    return (Lang.Result.error v'4)
  let x : Int := (Option.getD (Lang.good v'3) default)
  return (Lang.Result.ok x)

/-- code: code.rs asked_for -/
def asked_for (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let v'5 ← g (a)
  let v'6 : Int ← if (Lang.isGood v'5) then
    let n : Int := (Option.getD (Lang.good v'5) default)
    pure n
  else
    let n : Int := (E2.getB (Option.getD (Lang.bad v'5) default))
    pure n
  return v'6

def asked_for.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def asked_for.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def asked_for_never_stops : Prop := ∀ input : Int × Int, asked_for.valid input = true → (asked_for input).isSome = true

end AskedFor
