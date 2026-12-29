namespace DefaultWeights

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 9, 8, 10, 3, 5, 4, 6, 7]

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.good {α ε : Type} : Result α ε → Option α
  | .ok x => some x
  | .error _ => none

def Lang.goodOr {α ε : Type} (r : Result α ε) (x : α) : α := (good r).getD x

def Lang.fitting (low high n : Int) : Lang.Result Int Unit :=
  if low ≤ n ∧ n ≤ high then .ok n else .error ()

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

structure Mark where
  deriving DecidableEq, Repr, Inhabited

def Unit_known'2 (input : Unit) : Option Int := do
  return 9

def Unit_doubled'1 (input : Int) : Option Int := do
  let self : Int := input
  let v'1 ← Unit_known'2 ()
  let v'2 ← (u32 (v'1 * 2))
  return v'2

def u16_known (input : Unit) : Option Int := do
  return 7

def Unit_doubled'3 (input : Int) : Option Int := do
  let self : Int := input
  let v'4 ← u16_known ()
  let v'5 ← (u32 (v'4 * 2))
  return v'5

def Unit_known'4 (input : Unit) : Option Int := do
  return 9

/-- code: code.rs default_weights -/
def default_weights (input : Int) : Option Int := do
  let n : Int := input
  let short : Int := (Lang.goodOr (Lang.fitting 0 255 n) 0)
  let v'3 ← Unit_doubled'1 (short)
  let v'6 ← Unit_doubled'3 (5)
  let v'7 ← (u32 (v'3 + v'6))
  let v'8 ← Unit_known'4 ()
  let v'9 ← (u32 (v'7 + v'8))
  return v'9

def default_weights.valid (input : Int) : Bool := (u32 input).isSome

def default_weights.inputs : List Int := [0, 1]

def default_weights_never_stops : Prop := ∀ input : Int, default_weights.valid input = true → (default_weights input).isSome = true

end DefaultWeights
