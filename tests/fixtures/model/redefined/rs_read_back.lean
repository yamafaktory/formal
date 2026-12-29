namespace ReadBack

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4]

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.good {α ε : Type} : Result α ε → Option α
  | .ok x => some x
  | .error _ => none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure K where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def K.fits (p : K) : Bool := (u8 p.x0).isSome

def K_from_str (input : List Char) : Option (Lang.Result K Unit) := do
  let s : List Char := input
  return (Lang.Result.ok ({ x0 := 3 } : K))

/-- code: code.rs read_back -/
def read_back (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let v'1 ← K_from_str (("9".toList))
  let v'2 ← Lang.good v'1
  return v'2.x0

def read_back.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def read_back.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def read_back_never_stops : Prop := ∀ input : Int × Int, read_back.valid input = true → (read_back input).isSome = true

end ReadBack
