namespace MethodFirst

def Int.samples : List Int := [0, 1, -1, 2, 255, 10, 9, 11, 3, 4]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

inductive Low where
  | Bad (x0 : Int)
  | Short
  deriving DecidableEq, Repr, Inhabited

def Low.fits : Low → Bool
  | .Bad y0 => (u8 y0).isSome
  | .Short  => true

structure Step where
  «by» : Int
  deriving DecidableEq, Repr, Inhabited

def Step.fits (p : Step) : Bool := (u8 p.«by»).isSome

def floor_of (input : Int) : Option (Lang.Result Int Low) := do
  let n : Int := input
  let v'4 : (Lang.Result Int Low) ← if ((decide (n ≥ 10))) then
    pure (Lang.Result.error (Low.Bad n))
  else
    let v'3 : (Lang.Result Int Low) ← if (n == 3) then
      pure (Lang.Result.error Low.Short)
    else
      pure (Lang.Result.ok n)
    pure v'3
  return v'4

def Step_floor_of (input : Step × Int) : Option (Lang.Result Int Low) := do
  let self : Step := input.1
  let n : Int := input.2
  let v'1 ← (Lang.nonzero self.«by»)
  let v'2 ← (u8 (Int.tdiv n v'1))
  let v'5 ← floor_of (v'2)
  return v'5

/-- code: code.rs method_first -/
def method_first (input : Int × Int) : Option (Lang.Result Int Low) := do
  let n : Int := input.1
  let «by» : Int := input.2
  let v'6 ← Step_floor_of (({ «by» := «by» } : Step), n)
  return v'6

def method_first.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def method_first.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def method_first_never_stops : Prop := ∀ input : Int × Int, method_first.valid input = true → (method_first input).isSome = true

end MethodFirst
