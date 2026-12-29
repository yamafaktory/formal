namespace Quarter

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 100, 99, 101]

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

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

structure Errno where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def Errno.fits (p : Errno) : Bool := (u8 p.x0).isSome

def half (input : Int) : Option (Lang.Result Int Errno) := do
  let n : Int := input
  let v'2 : (Lang.Result Int Errno) ← if ((Int.tmod n 2) == 1) then
    pure (Lang.Result.error ({ x0 := n } : Errno))
  else
    pure (Lang.Result.ok (Int.tdiv n 2))
  return v'2

/-- code: code.rs quarter -/
def quarter (input : Int) : Option Int := do
  let n : Int := input
  let v'6 := fun (v'1 : Int) => do
    let v'3 ← half (v'1)
    let v'4 : (Lang.Result Int Errno) := v'3
    if (Lang.isBad v'4) then
      return (Lang.Result.error (Option.getD (Lang.bad v'4) default))
    let v'5 ← half ((Option.getD (Lang.good v'4) default))
    return v'5
  let v'7 ← (v'6 n)
  let v'8 : Int ← if (Lang.isGood v'7) then
    let held : Int := (Option.getD (Lang.good v'7) default)
    pure held
  else
    let why : Int := (Option.getD (Lang.bad v'7) default).x0
    pure (u8.wrap (why + 100))
  return v'8

def quarter.valid (input : Int) : Bool := (u8 input).isSome

def quarter.inputs : List Int := [0, 1]

def quarter_never_stops : Prop := ∀ input : Int, quarter.valid input = true → (quarter input).isSome = true

end Quarter
