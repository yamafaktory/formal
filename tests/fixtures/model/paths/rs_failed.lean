namespace Failed

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 7, 6, 8, 9, 10]

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.bad {α ε : Type} : Result α ε → Option ε
  | .ok _ => none
  | .error x => some x

def Lang.isBad {α ε : Type} (r : Result α ε) : Bool := (bad r).isSome

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Errno where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def Errno.fits (p : Errno) : Bool := (u8 p.x0).isSome

def half (input : Int) : Option (Lang.Result Int Errno) := do
  let n : Int := input
  let v'1 : (Lang.Result Int Errno) ← if ((Int.tmod n 2) == 1) then
    pure (Lang.Result.error ({ x0 := n } : Errno))
  else
    pure (Lang.Result.ok (Int.tdiv n 2))
  return v'1

/-- code: code.rs failed -/
def failed (input : Int) : Option Bool := do
  let n : Int := input
  let v'2 ← half (n)
  let v'3 : Bool ← if ((Lang.isBad v'2) && (((Option.getD (Lang.bad v'2) default).x0 == 7))) then
    pure true
  else
    pure false
  let v'5 ← if (!v'3) then
    let v'4 ← half (n)
    pure (v'4 == (Lang.Result.error ({ x0 := 9 } : Errno)))
  else
    pure true
  return v'5

def failed.valid (input : Int) : Bool := (u8 input).isSome

def failed.inputs : List Int := [0, 1]

def failed_never_stops : Prop := ∀ input : Int, failed.valid input = true → (failed input).isSome = true

end Failed
