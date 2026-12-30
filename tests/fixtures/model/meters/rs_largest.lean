namespace Largest

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 3, 4]

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

structure Low where
  n : Int
  deriving DecidableEq, Repr, Inhabited

def Low.fits (p : Low) : Bool := (u32 p.n).isSome

structure High where
  x0 : Int
  x1 : Bool
  deriving DecidableEq, Repr, Inhabited

def High.fits (p : High) : Bool := (u32 p.x0).isSome

def Low_read (input : Low) : Option Int := do
  let self : Low := input
  return (Int.tdiv self.n 3)

/-- code: code.rs largest, with M = Low -/
def largest (input : Low × Int) : Option Int := do
  let meter : Low := input.1
  let more : Int := input.2
  let v'1 ← Low_read (meter)
  return (max v'1 more)

def largest.valid (input : Low × Int) : Bool := (Low.fits input.1) && (u32 input.2).isSome

def largest.inputs : List (Low × Int) := [((Low.mk (0)), 0), ((Low.mk (1)), 1)]

def largest_never_stops : Prop := ∀ input : Low × Int, largest.valid input = true → (largest input).isSome = true

end Largest
