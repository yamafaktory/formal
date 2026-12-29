namespace Done

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 9, 8, 10, 3]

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

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def checked (input : Int) : Option (Lang.Result Unit Int) := do
  let n : Int := input
  let v'3 : (Lang.Result Unit Int) ← if (decide (n > 9)) then
    let v'2 ← (u32 (n - 9))
    pure (Lang.Result.error v'2)
  else
    pure (Lang.Result.ok ())
  return v'3

/-- code: code.rs done -/
def done (input : Int) : Option Int := do
  let n : Int := input
  let v'1 : Unit := ()
  let v'4 ← checked (n)
  let v'5 : Int ← if (Lang.isGood v'4) then
    pure 1
  else
    let more : Int := (Option.getD (Lang.bad v'4) default)
    pure more
  let first : Int := v'5
  let v'6 ← checked ((Int.tdiv n 2))
  let v'7 : (Option Unit) := (Lang.good v'6)
  let v'8 : Int ← if (Option.isSome v'7) then
    pure (Int.tdiv first 2)
  else
    pure first
  return v'8

def done.valid (input : Int) : Bool := (u32 input).isSome

def done.inputs : List Int := [0, 1]

def done_never_stops : Prop := ∀ input : Int, done.valid input = true → (done input).isSome = true

end Done
