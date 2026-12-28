namespace FitsIn

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807]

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

def Lang.fitting (low high n : Int) : Lang.Result Int Unit :=
  if low ≤ n ∧ n ≤ high then .ok n else .error ()

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs fits_in -/
def fits_in (input : Int) : Option ((Option Int) × Bool × Int) := do
  let n : Int := input
  let small : (Option Int) := (Lang.good (Lang.fitting 0 255 n))
  let tested : Bool := (Lang.isBad (Lang.fitting 0 18446744073709551615 n))
  let v'3 : (Option Int) := small
  let v'2 : Bool := tested
  let v'1 ← Lang.good (Lang.fitting (-2147483648) 2147483647 n)
  return (v'3, v'2, v'1)

def fits_in.valid (input : Int) : Bool := (i64 input).isSome

def fits_in.inputs : List Int := [0, 1]

def fits_in_never_stops : Prop := ∀ input : Int, fits_in.valid input = true → (fits_in input).isSome = true

end FitsIn
