namespace ThroughATrait

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 3, 4, 7, 6, 8, 10, 9, 11]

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

def u32.wrap (n : Int) : Int := (n - 0) % 2 ^ 32 + 0

structure Mark where
  deriving DecidableEq, Repr, Inhabited

def u8_unit (input : Unit) : Option Int := do
  return 1

def u8_weight (input : Int) : Option Int := do
  let self : Int := input
  let v'2 ← (u32 ((u32.wrap self) + 3))
  return v'2

def u16_weight (input : Int) : Option Int := do
  let self : Int := input
  let v'4 ← (u32 ((u32.wrap self) * 2))
  return v'4

def u16_known (input : Unit) : Option Int := do
  return 7

/-- code: code.rs through_a_trait -/
def through_a_trait (input : Int) : Option Int := do
  let n : Int := input
  let short : Int := (Lang.goodOr (Lang.fitting 0 65535 n) 65535)
  let v'1 ← u8_unit ()
  let v'3 ← u8_weight (v'1)
  let named : Int := v'3
  let v'5 ← u16_weight (short)
  let v'6 ← u16_known ()
  let v'7 ← (u32 (v'5 + v'6))
  let v'8 ← (u32 (v'7 * 10))
  let v'9 ← (u32 (v'8 + named))
  return v'9

def through_a_trait.valid (input : Int) : Bool := (u32 input).isSome

def through_a_trait.inputs : List Int := [0, 1]

def through_a_trait_never_stops : Prop := ∀ input : Int, through_a_trait.valid input = true → (through_a_trait input).isSome = true

end ThroughATrait
